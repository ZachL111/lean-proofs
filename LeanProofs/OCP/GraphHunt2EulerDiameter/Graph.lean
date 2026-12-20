import LeanProofs.OCP.GraphHunt2EulerDiameter.Transfer
import LeanProofs.OCP.GraphHunt2EulerDiameter.Value
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Graph.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! The graph index and its expression by layer sizes. Finite sums run over
ordered pairs of vertices and are halved to count each edge once. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*}

def chain (f : V → ℤ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ near (f x) (f y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,(near_comm _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype V] {l : ℝ} {d : ℤ} {G H : SimpleGraph V} {f : V → ℤ}

def degreeR (G : SimpleGraph V) (x : V) : ℝ :=
  ((univ.filter (G.Adj x)).card : ℝ)

def edge (l : ℝ) (G : SimpleGraph V) (x y : V) :=
  if G.Adj x y then W l (degreeR G x) (degreeR G y) else 0

def index (l : ℝ) (G : SimpleGraph V) :=
  (∑ x, ∑ y, edge l G x y) / 2

def sizes (f : V → ℤ) (k : ℤ) : ℝ :=
  ((univ.filter (fun x => f x = k)).card : ℝ)

structure Layout (d : ℤ) (f : V → ℤ) : Prop where
  bounded : ∀ x, f x ∈ Icc 0 d
  full : ∀ k ∈ Icc 0 d, ∃ x, f x = k
  first : sizes f 0 = 1
  last : sizes f d = 1

theorem deg_nn (G : SimpleGraph V) (x : V) : 0 ≤ degreeR G x := by
  unfold degreeR; positivity

theorem deg_pos {x y : V} (h : G.Adj x y) : 0 < degreeR G x := by
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

theorem deg_mono (sub : G ≤ H) (x : V) : degreeR G x ≤ degreeR H x := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hy).2⟩

theorem edge_mono (hl : Range l) (sub : G ≤ H) (x y : V) :
    edge l G x y ≤ edge l H x y := by
  unfold edge
  by_cases h : G.Adj x y
  · rw [if_pos h,if_pos (sub h)]
    exact mono hl (deg_nn G x) (deg_nn G y) (deg_mono sub x) (deg_mono sub y)
  · rw [if_neg h]
    split
    · exact nn ..
    · exact le_rfl

theorem index_mono (hl : Range l) (sub : G ≤ H) : index l G ≤ index l H := by
  unfold index
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ =>
    sum_le_sum fun y _ => edge_mono hl sub x y) (by norm_num)

theorem index_strict (hl : Range l) (sub : G ≤ H) (ne : G ≠ H) :
    index l G < index l H := by
  have missing : ∃ x y, H.Adj x y ∧ ¬G.Adj x y := by
    by_contra no
    apply ne
    exact le_antisymm sub fun x y h => by
      by_contra fail
      exact no ⟨x,y,h,fail⟩
  obtain ⟨u,v,a,b⟩ := missing
  unfold index
  apply div_lt_div_of_pos_right _ (by norm_num)
  refine Finset.sum_lt_sum (fun x _ => sum_le_sum fun y _ => edge_mono hl sub x y) ?_
  refine ⟨u,mem_univ _,Finset.sum_lt_sum (fun y _ => edge_mono hl sub u y) ?_⟩
  refine ⟨v,mem_univ _,?_⟩
  unfold edge
  rw [if_neg b,if_pos a]
  exact positive hl (deg_pos a) (deg_nn H v)

theorem sizes_sum (f : V → ℤ) (k : ℤ) : sizes f k = ∑ x, pt k (f x) := by
  simp [sizes,pt]

theorem Layout.admissible (h : Layout d f) : Admissible d (sizes f) where
  nonneg k := by unfold sizes; positivity
  filled k hk := by
    obtain ⟨x,hx⟩ := h.full k hk
    have pos : 1 ≤ #(univ.filter (fun z => f z = k)) :=
      Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    unfold sizes
    exact_mod_cast pos
  first := h.first
  last := h.last
  gap k hk := by
    obtain ⟨x,hx⟩ := h.full k hk
    have pos : 1 ≤ #(univ.filter (fun z => f z = k)) :=
      Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have claim : #(univ.filter (fun z => f z = k)) = 1 ∨
        2 ≤ #(univ.filter (fun z => f z = k)) := by omega
    unfold sizes
    exact_mod_cast claim

theorem Layout.grouped (h : Layout d f) (g : ℤ → ℝ) :
    ∑ x, g (f x) = ∑ k ∈ Icc 0 d, sizes f k * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g:=f) (t:=Icc 0 d) (fun x _ => h.bounded x)]
  apply sum_congr rfl
  intro k _
  unfold sizes
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2

theorem chain_degree (f : V → ℤ) (x : V) :
    degreeR (chain f) x = deg (sizes f) (f x) := by
  have h : degreeR (chain f) x = ∑ y, (if (chain f).Adj x y then (1:ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp [degreeR]
  rw [h,deg,sizes_sum,sizes_sum,sizes_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib,show (1:ℝ) = ∑ y, (if y=x then (1:ℝ) else 0) by simp,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [chain, near, pt]
  by_cases e : x = y
  · subst y; simp; omega
  · have ne : y ≠ x := Ne.symm e
    simp [e,ne]
    by_cases h1 : f y = f x - 1
    · rw [if_pos (by omega),if_pos h1,if_neg (by omega),if_neg (by omega)]
      norm_num
    by_cases h2 : f y = f x
    · rw [if_pos (by omega),if_neg h1,if_pos h2,if_neg (by omega)]
      norm_num
    by_cases h3 : f y = f x+1
    · rw [if_pos (by omega),if_neg h1,if_neg h2,if_pos h3]
      norm_num
    · rw [if_neg (by omega),if_neg h1,if_neg h2,if_neg h3]
      norm_num

theorem chain_edge (l : ℝ) (f : V → ℤ) (x y : V) :
    edge l (chain f) x y = band (f x) (f y) * weight l (sizes f) (f x) (f y) -
      (if y=x then weight l (sizes f) (f x) (f x) else 0) := by
  rw [edge,chain_degree,chain_degree]
  unfold weight band
  by_cases e : x=y
  · subst y
    simp [chain,near]
  · simp [chain,e,Ne.symm e]

theorem Layout.row (h : Layout d f) (l : ℝ) (x : V) :
    ∑ y, edge l (chain f) x y =
    ∑ m ∈ Icc 0 d, band (f x) m * ((sizes f m - pt (f x) m) * weight l (sizes f) (f x) m) := by
  simp only [chain_edge,Finset.sum_sub_distrib]
  rw [h.grouped (fun m => band (f x) m * weight l (sizes f) (f x) m)]
  have e : (∑ m ∈ Icc 0 d, pt (f x) m * (band (f x) m * weight l (sizes f) (f x) m)) =
      weight l (sizes f) (f x) (f x) := by
    rw [Finset.sum_eq_single_of_mem (f x) (h.bounded x)]
    · simp [pt,band,near]
    · intro k _ ne
      simp [pt,ne]
  have e' : ∑ y, (if y=x then weight l (sizes f) (f x) (f x) else 0) =
      ∑ m ∈ Icc 0 d, pt (f x) m * (band (f x) m * weight l (sizes f) (f x) m) := by
    rw [e]; simp
  rw [e',← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem Layout.exact (h : Layout d f) (l : ℝ) :
    index l (chain f) = score l d (sizes f) / 2 := by
  unfold index score
  simp only [h.row l]
  rw [h.grouped (fun k => ∑ m ∈ Icc 0 d,
    band k m * ((sizes f m - pt k m) * weight l (sizes f) k m))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold term
  ring

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
