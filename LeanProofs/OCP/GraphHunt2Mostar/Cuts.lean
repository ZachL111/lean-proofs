import LeanProofs.OCP.GraphHunt2Mostar.Projection
import Mathlib.Data.Int.Interval
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Copied from open-conjectures-public problems/graph-hunt-2/mostar/lean/Mostar/Cuts.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-!
A cut crossed by exactly one edge forces a metric gate. Counting the
threshold cuts of the difference of two distance functions then supplies
both estimates used in the projection proof.
-/

namespace LeanProofs.OCP.GraphHunt2Mostar

open SimpleGraph Finset

variable {V E : Type*} {G : SimpleGraph V}

structure Arcs (G : SimpleGraph V) (E : Type*) where
  tail : E → V
  head : E → V
  adjacent : ∀ i, G.Adj (tail i) (head i)
  covers : ∀ u v, G.Adj u v → ∃ i, (tail i = u ∧ head i = v) ∨ (tail i = v ∧ head i = u)

theorem crosses (c : G.Connected) (S : Set V) {x y : V}
    (w : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u v, G.Adj u v ∧ u ∈ S ∧ v ∉ S ∧
      G.dist x u + 1 + G.dist y v ≤ w.length := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons x z y adj w ih =>
    rw [Walk.length_cons]
    by_cases hz : z ∈ S
    · obtain ⟨u,v,a,hu,hv,h⟩ := ih hz hy
      refine ⟨u,v,a,hu,hv,?_⟩
      have t := tri c x z u
      have he : G.dist x z = 1 := dist_eq_one_iff_adj.mpr adj
      omega
    · refine ⟨x,z,adj,hx,hz,?_⟩
      rw [dist_self, dist_comm (u:=y) (v:=z)]
      have := dist_le w
      omega

noncomputable def level (G : SimpleGraph V) (x y z : V) : ℕ :=
  G.dist x z + G.dist x y - G.dist y z

def shore (G : SimpleGraph V) (x y : V) (j : ℕ) := {z | level G x y z ≤ j}

namespace Arcs

variable [Fintype E] (A : Arcs G E)

noncomputable def interval (x y : V) (i : E) : Finset ℕ :=
  let p := level G x y (A.tail i)
  let q := level G x y (A.head i)
  Ico (min p q) (max p q)

noncomputable def cut (x y : V) (j : ℕ) : Finset E :=
  univ.filter fun i => j ∈ A.interval x y i

omit [Fintype E] in
theorem hit {x y u v : V} {j : ℕ} (hu : u ∈ shore G x y j)
    (hv : v ∉ shore G x y j) (a : G.Adj u v) :
    ∃ i, j ∈ A.interval x y i ∧ s(A.tail i,A.head i) = s(u,v) := by
  change level G x y u ≤ j at hu
  change ¬level G x y v ≤ j at hv
  obtain ⟨i,orient⟩ := A.covers u v a
  refine ⟨i,?_,Sym2.eq_iff.mpr orient⟩
  rcases orient with ⟨h,k⟩ | ⟨h,k⟩ <;>
    simp only [interval,h,k,mem_Ico] <;> omega

theorem cutFacts (c : G.Connected) (x y : V) (j : ℕ) (hj : j < 2 * G.dist x y) :
    1 ≤ #(A.cut x y j) ∧
    (#(A.cut x y j) ≤ 1 → ∃ u v, Gate G (shore G x y j) u v) := by
  have hx : x ∈ shore G x y j := by
    change level G x y x ≤ j
    simp [level, dist_comm (u:=y) (v:=x)]
  have hy : y ∉ shore G x y j := by
    change ¬ level G x y y ≤ j
    simp only [level,dist_self,Nat.sub_zero]
    omega
  obtain ⟨w,_⟩ := c.exists_walk_length_eq_dist x y
  obtain ⟨u,v,a,hu,hv,_⟩ := crosses c _ w hx hy
  obtain ⟨i,hi,ei⟩ := A.hit hu hv a
  have mi : i ∈ A.cut x y j := mem_filter.mpr ⟨mem_univ _,hi⟩
  refine ⟨Finset.card_pos.mpr ⟨i,mi⟩,?_⟩
  intro only
  refine ⟨u,v,hu,hv,?_⟩
  intro p q hp hq
  obtain ⟨z,ez⟩ := c.exists_walk_length_eq_dist p q
  obtain ⟨r,s',a',hr,hs',e⟩ := crosses c _ z hp hq
  obtain ⟨k,hk,ek⟩ := A.hit hr hs' a'
  have mk : k ∈ A.cut x y j := mem_filter.mpr ⟨mem_univ _,hk⟩
  have : i=k := Finset.card_le_one_iff.mp only mi mk
  subst k
  rcases Sym2.eq_iff.mp (ei.symm.trans ek) with ⟨rfl,rfl⟩ | ⟨h,_⟩
  · have h' := four c p u v q
    have hd : G.dist u v = 1 := dist_eq_one_iff_adj.mpr a
    omega
  · exact (hs' (h ▸ hu)).elim

noncomputable def cost (x : V) (i : E) := 1 + G.dist x (A.head i) - G.dist x (A.tail i)

noncomputable def budget (x : V) := ∑ i, A.cost x i

omit [Fintype E] in
theorem interval_cost (c : G.Connected) (x y : V) (i : E) :
    #(A.interval x y i) ≤ A.cost x i + A.cost y i := by
  have t (v : V) : G.dist y v ≤ G.dist x v + G.dist x y := by
    have := tri c y x v
    rw [dist_comm (u:=y) (v:=x)] at this
    omega
  have h₁ := t (A.tail i)
  have h₂ := t (A.head i)
  have a : G.dist (A.head i) (A.tail i) = 1 := dist_eq_one_iff_adj.mpr (A.adjacent i).symm
  have l := tri c x (A.head i) (A.tail i)
  have r := tri c y (A.head i) (A.tail i)
  simp only [interval, level, Nat.card_Ico, cost]
  omega

theorem sum_cuts (c : G.Connected) (x y : V) (J : Finset ℕ) :
    ∑ j ∈ J, #(A.cut x y j) ≤ A.budget x + A.budget y := by
  simp only [cut, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm, budget, budget, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  apply le_trans _ (A.interval_cost c x y i)
  exact Finset.card_le_card fun _ hm => (Finset.mem_filter.mp hm).2

omit [Fintype E] in
private theorem levels (c : G.Connected) (x y p q : V)
    (path : G.dist x y = G.dist x p + G.dist p q + G.dist y q) :
    level G x y q - level G x y p = 2 * G.dist p q ∧
    level G x y q ≤ 2 * G.dist x y := by
  have t₁ := tri c x p q
  have t₂ := tri c y q p
  have t₃ := tri c x p y
  have t₄ := tri c x q y
  rw [dist_comm (u:=q) (v:=p)] at t₂
  rw [dist_comm (u:=p) (v:=y)] at t₃
  rw [dist_comm (u:=q) (v:=y)] at t₄
  unfold level
  omega

theorem strong (c : G.Connected) (x y p q : V)
    (path : G.dist x y = G.dist x p + G.dist p q + G.dist y q)
    (block : Together G p q) :
    2 * G.dist x y + 2 * G.dist p q ≤ A.budget x + A.budget y := by
  let J := Finset.Ico 0 (2 * G.dist x y)
  let K := Finset.Ico (level G x y p) (level G x y q)
  obtain ⟨len,upper⟩ := levels c x y p q path
  have sub : J.filter (fun j => j ∈ K) = K := by
    ext j
    simp only [J,K,mem_filter,mem_Ico]
    omega
  have total : ∑ j ∈ J, (1 + if j ∈ K then 1 else 0 : ℕ) =
      2 * G.dist x y + 2 * G.dist p q := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, sub,
      ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones]
    simp only [J,K,Nat.card_Ico,Nat.sub_zero,len]
  rw [← total]
  refine le_trans (Finset.sum_le_sum ?_) (A.sum_cuts c x y J)
  intro j hj
  obtain ⟨lo,split⟩ := A.cutFacts c x y j (mem_Ico.mp hj).2
  by_cases h : j ∈ K
  · rw [if_pos h]
    have h' := mem_Ico.mp h
    by_contra fail
    obtain ⟨u,v,g⟩ := split (by omega)
    have hq : level G x y q ≤ j := block _ u v g h'.1
    exact (Nat.not_lt_of_ge hq) h'.2
  · rw [if_neg h, Nat.add_zero]
    exact lo

theorem weak (c : G.Connected) (x y : V) :
    2 * G.dist x y ≤ A.budget x + A.budget y := by
  have h := A.strong c x y x x (by simp [dist_comm (u:=y) (v:=x)]) (fun _ _ _ _ h => h)
  simpa using h

theorem center [Fintype V] (c : G.Connected) :
    ∃ u v, (u = v ∨ G.Adj u v) ∧ ∀ x, G.dist x u + G.dist x v ≤ A.budget x :=
  covering c _ (A.weak c) (A.strong c)

end Arcs
end LeanProofs.OCP.GraphHunt2Mostar
