import LeanProofs.OCP.GraphHunt2Mostar.Cuts
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Copied from open-conjectures-public problems/graph-hunt-2/mostar/lean/Mostar/Weighted.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-!
Weighted Mostar bound. The sums use one term per unordered edge.
-/

namespace LeanProofs.OCP.GraphHunt2Mostar
open SimpleGraph Finset

noncomputable section
variable {V : Type*} {G : SimpleGraph V}

def Represents (A : Arcs G G.edgeSet) := ∀ i, s(A.tail i,A.head i) = i.val

theorem orient (G : SimpleGraph V) {α : Type*} [LinearOrder α] (rank : V → V → α) :
    ∃ A : Arcs G G.edgeSet, Represents A ∧
      ∀ i, rank (A.tail i) (A.head i) ≤ rank (A.head i) (A.tail i) := by
  classical
  have ex : ∀ i : Sym2 V, ∃ u v, s(u,v) = i ∧ rank u v ≤ rank v u := by
    refine Sym2.ind (fun x y => ?_)
    rcases le_total (rank x y) (rank y x) with h|h
    · exact ⟨x,y,rfl,h⟩
    · exact ⟨y,x,Sym2.eq_swap,h⟩
  choose u v h using ex
  let A : Arcs G G.edgeSet := {
    tail := fun i => u i.val
    head := fun i => v i.val
    adjacent := by
      intro i
      rw [← G.mem_edgeSet, (h i.val).1]
      exact i.prop
    covers := by
      intro x y a
      exact ⟨⟨s(x,y), G.mem_edgeSet.mpr a⟩, Sym2.eq_iff.mp (h s(x,y)).1⟩ }
  exact ⟨A,fun i => (h i.val).1,fun i => (h i.val).2⟩

variable [Fintype V]

def mass (G : SimpleGraph V) (w : V → ℝ) (u v : V) : ℝ :=
  ∑ x : V with G.dist x u < G.dist x v, w x

def charge (G : SimpleGraph V) (w : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => |mass G w u v - mass G w v u|, fun _ _ => abs_sub_comm _ _⟩

def transmission (G : SimpleGraph V) (w : V → ℝ) (v : V) : ℝ :=
  ∑ x : V, w x * G.dist x v

def minimum (c : G.Connected) (w : V → ℝ) : ℝ :=
  univ.inf' (univ_nonempty_iff.mpr c.nonempty) (transmission G w)

theorem minimum_le (c : G.Connected) (w : V → ℝ) (v : V) :
    minimum c w ≤ transmission G w v :=
  Finset.inf'_le _ (mem_univ v)

theorem edge_sum (A : Arcs G G.edgeSet) (w : V → ℝ) (i : G.edgeSet) :
    ∑ x : V, w x * A.cost x i =
      (∑ x : V, w x) + mass G w (A.tail i) (A.head i) - mass G w (A.head i) (A.tail i) := by
  simp only [mass, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have adj := (A.adjacent i).diff_dist_adj (u:=x)
  rcases lt_trichotomy (G.dist x (A.tail i)) (G.dist x (A.head i)) with h|h|h
  · have ht : A.cost x i = 2 := by unfold Arcs.cost; omega
    rw [ht, if_pos h, if_neg h.not_gt]
    push_cast
    ring
  · have ht : A.cost x i = 1 := by unfold Arcs.cost; omega
    simp [ht, h]
  · have ht : A.cost x i = 0 := by unfold Arcs.cost; omega
    simp [ht, h, h.not_gt]

variable [Fintype G.edgeSet]

def mostar (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → ℝ) : ℝ :=
  ∑ i : G.edgeSet, charge G w i.val

def deficit (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → ℝ) : ℝ :=
  (Fintype.card G.edgeSet : ℝ) * (∑ x : V, w x) - mostar G w

def totalCost (A : Arcs G G.edgeSet) (w : V → ℝ) : ℝ :=
  ∑ x : V, w x * A.budget x

theorem totalCost_edges (A : Arcs G G.edgeSet) (w : V → ℝ) :
    totalCost A w =
      ∑ i : G.edgeSet, ((∑ x : V, w x) + mass G w (A.tail i) (A.head i) -
        mass G w (A.head i) (A.tail i)) := by
  simp only [totalCost, Arcs.budget, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => edge_sum A w i

theorem deficit_edges (A : Arcs G G.edgeSet) (ha : Represents A) (w : V → ℝ) :
    deficit G w = ∑ i : G.edgeSet, ((∑ x : V, w x) -
      |mass G w (A.tail i) (A.head i) - mass G w (A.head i) (A.tail i)|) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]
  unfold deficit mostar
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← ha i, charge, Sym2.lift_mk]

theorem deficit_le (A : Arcs G G.edgeSet) (ha : Represents A) (w : V → ℝ) :
    deficit G w ≤ totalCost A w := by
  rw [deficit_edges A ha, totalCost_edges]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith [neg_le_abs (mass G w (A.tail i) (A.head i) - mass G w (A.head i) (A.tail i))]

theorem optimum (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → ℝ) :
    ∃ A : Arcs G G.edgeSet, Represents A ∧ deficit G w = totalCost A w := by
  obtain ⟨A,ha,h⟩ := orient G (mass G w)
  refine ⟨A,ha,?_⟩
  rw [deficit_edges A ha, totalCost_edges]
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_of_nonpos (sub_nonpos.mpr (h i))]
  ring

theorem paired (A : Arcs G G.edgeSet) (w : V → ℝ) (u v : V)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ x, G.dist x u + G.dist x v ≤ A.budget x) :
    transmission G w u + transmission G w v ≤ totalCost A w := by
  rw [transmission,transmission,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_add, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h x)) (hw x)

theorem bound (c : G.Connected) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    2 * minimum c w ≤ deficit G w := by
  obtain ⟨A,_,e⟩ := optimum G w
  obtain ⟨u,v,_,h⟩ := A.center c
  rw [e]
  exact le_trans (by linarith [minimum_le c w u, minimum_le c w v]) (paired A w u v hw h)

/-- Weighted form of the conjecture. Zero vertex weights are allowed. -/
theorem mostar_le (c : G.Connected) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    mostar G w ≤ (Fintype.card G.edgeSet : ℝ) * (∑ x : V, w x) - 2 * minimum c w := by
  have h := bound c w hw
  unfold deficit at h
  linarith

/-- Unit-weight version. The order and size are ordinary finite cardinalities. -/
theorem conjecture14_le (c : G.Connected) :
    mostar G (fun _ => 1) ≤ (Fintype.card V : ℝ) * Fintype.card G.edgeSet -
      2 * minimum c (fun _ => 1) := by
  simpa [mul_comm] using mostar_le c (fun _ => 1) (by simp)

end
end LeanProofs.OCP.GraphHunt2Mostar
