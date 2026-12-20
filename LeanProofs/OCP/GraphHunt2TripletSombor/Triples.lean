import LeanProofs.OCP.GraphHunt2TripletSombor.Pairs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset

/-! Copied from open-conjectures-public problems/graph-hunt-2/triplet-sombor/lean/Triplet/Triples.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! The original index, summed over unordered connected triples, and
the center count for graphs without triangles. -/
namespace LeanProofs.OCP.GraphHunt2TripletSombor
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {s : Finset V} {x y : V}

def NoTriangle (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → False

def Center (G : SimpleGraph V) (s : Finset V) (x : V) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, y ≠ x → G.Adj x y

theorem NoTriangle.unique (h : NoTriangle G) (hc : s.card=3)
    (hx : Center G s x) (hy : Center G s y) : x=y := by
  by_contra ne
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({x,y} : Finset V)) (t := s) (by rw [hc,card_pair ne]; decide)
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact h (hx.2 _ hy.1 (Ne.symm ne)) (hx.2 _ hz hn.1) (hy.2 _ hz hn.2)

variable [Fintype V]

-- For three vertices, connectedness is exactly the existence of
-- a vertex adjacent to the other two.
def triples (G : SimpleGraph V) : Finset (Finset V) :=
  (powersetCard 3 univ).filter (fun s => ∃ x, Center G s x)

def weight (G : SimpleGraph V) (s : Finset V) : ℝ :=
  Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2)

def TSO (G : SimpleGraph V) : ℝ := ∑ s ∈ triples G, weight G s

theorem mem_triples : s ∈ triples G ↔ s.card=3 ∧ ∃ x, Center G s x := by
  simp [triples, mem_powersetCard]

theorem NoTriangle.disjoint (h : NoTriangle G) (a : G.Adj x y) :
    Disjoint (G.neighborFinset x) (G.neighborFinset y) :=
  disjoint_left.mpr fun _ i j => h a ((G.mem_neighborFinset x _).mp i)
    ((G.mem_neighborFinset y _).mp j)

theorem NoTriangle.degrees (h : NoTriangle G) (a : G.Adj x y) :
    G.degree x + G.degree y ≤ Fintype.card V := by
  have b := card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)
  rwa [card_union_of_disjoint (h.disjoint a),G.card_neighborFinset_eq_degree,
    G.card_neighborFinset_eq_degree] at b

theorem neighbor_pos (a : G.Adj x y) : 1 ≤ G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨y,(G.mem_neighborFinset x _).mpr a⟩

def petals (G : SimpleGraph V) (x : V) := powersetCard 2 (G.neighborFinset x)

theorem outside (i : s ∈ petals G x) : x ∉ s :=
  fun hx => (G.notMem_neighborFinset_self x) ((mem_powersetCard.mp i).1 hx)

theorem centers (G : SimpleGraph V) (x : V) :
    (triples G).filter (fun s => Center G s x) =
    (petals G x).image (insert x) := by
  ext s
  rw [mem_filter,mem_triples,mem_image]
  constructor
  · rintro ⟨⟨hc,_⟩,h⟩
    refine ⟨s.erase x, mem_powersetCard.mpr ⟨?_,?_⟩, insert_erase h.1⟩
    · intro y hy
      obtain ⟨n,m⟩ := mem_erase.mp hy
      exact (G.mem_neighborFinset x y).mpr (h.2 _ m n)
    · rw [card_erase_of_mem h.1,hc]
  · rintro ⟨t,i,rfl⟩
    have h : Center G (insert x t) x := by
      refine ⟨mem_insert_self _ _, fun y hy ne => ?_⟩
      exact (G.mem_neighborFinset x y).mp
        ((mem_powersetCard.mp i).1 ((mem_insert.mp hy).resolve_left ne))
    rw [card_insert_of_notMem (outside i),(mem_powersetCard.mp i).2]
    exact ⟨⟨rfl,x,h⟩,h⟩

theorem NoTriangle.wedges (h : NoTriangle G) :
    TSO G = ∑ x, ∑ s ∈ petals G x, weight G (insert x s) := by
  calc
    TSO G = ∑ s ∈ triples G, ∑ x : V, if Center G s x then weight G s else 0 := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨hc,x,hx⟩ := mem_triples.mp hs
      rw [sum_eq_single_of_mem x (mem_univ _), if_pos hx]
      exact fun y _ n => if_neg (fun hy => n (h.unique hc hy hx))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, centers]
      refine sum_image ?_
      intro s hs t ht eq
      have u := congrArg (fun r : Finset V => r.erase x) eq
      simpa only [erase_insert (outside hs),erase_insert (outside ht)] using u


def budget (G : SimpleGraph V) :=
  ∑ x, (G.degree x:ℝ)*W (Fintype.card V) (G.degree x)

private theorem choose2 (d : ℕ) :
    2*(d.choose 2:ℝ) = (d:ℝ)*(d-1:ℝ) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    linarith

private theorem capacity (G : SimpleGraph V) :
    budget G = 2*∑ x : V, ∑ _s ∈ petals G x,
      rad (G.degree x) ((Fintype.card V:ℝ)-G.degree x) := by
  unfold budget
  rw [mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,petals,card_powersetCard,
    G.card_neighborFinset_eq_degree,choose2,W]
  ring

private theorem at_center (i : s ∈ petals G x) :
    weight G (insert x s) =
      Real.sqrt ((G.degree x:ℝ)^2 + ∑ y ∈ s, (G.degree y:ℝ)^2) := by
  rw [weight,sum_insert (outside i)]

private theorem two (i : s ∈ petals G x) (b : ℝ) :
    (∑ _y ∈ s, b^2) = 2*b^2 := by
  rw [sum_const,(mem_powersetCard.mp i).2,nsmul_eq_mul,Nat.cast_ofNat]

theorem NoTriangle.upper (h : NoTriangle G) : 2*TSO G ≤ budget G := by
  rw [h.wedges,capacity]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun x _ => sum_le_sum fun s i => ?_
  rw [at_center i,rad,← two i]
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  apply sum_le_sum
  intro y hy
  have a := (G.mem_neighborFinset x y).mp ((mem_powersetCard.mp i).1 hy)
  have b : (G.degree x:ℝ)+G.degree y ≤ Fintype.card V := by exact_mod_cast h.degrees a
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem NoTriangle.saturated (h : NoTriangle G)
    (full : ∀ ⦃x y⦄, G.Adj x y → G.degree x+G.degree y=Fintype.card V) :
    2*TSO G = budget G := by
  rw [h.wedges,capacity]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun s i => ?_
  rw [at_center i,rad,← two i]
  congr 2
  apply sum_congr rfl
  intro y hy
  have a := (G.mem_neighborFinset x y).mp ((mem_powersetCard.mp i).1 hy)
  have b : (G.degree x:ℝ)+G.degree y = Fintype.card V := by exact_mod_cast full a
  rw [← b,add_sub_cancel_left]

end
end LeanProofs.OCP.GraphHunt2TripletSombor
