import LeanProofs.OCP.GraphHunt2Mostar.Weighted
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Copied from open-conjectures-public problems/graph-hunt-2/mostar/lean/Mostar/Tree.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Trees attain the bound. Orient every edge toward a minimum-transmission root.
Moving across a bridge changes only that edge's contribution to the budget. -/

namespace LeanProofs.OCP.GraphHunt2Mostar
open SimpleGraph Finset
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

def bank (G : SimpleGraph V) (x y : V) : Set V :=
  {z | (G.deleteEdges {s(x,y)}).Reachable x z}

theorem bank_same {x y u v : V} (a : G.Adj u v) (ne : s(u,v) ≠ s(x,y)) :
    u ∈ bank G x y ↔ v ∈ bank G x y := by
  have h : (G.deleteEdges {s(x,y)}).Adj u v := deleteEdges_adj.mpr ⟨a,ne⟩
  exact ⟨fun p => p.trans h.reachable, fun p => p.trans h.symm.reachable⟩

theorem bank_gate (c : G.Connected) {x y : V} (a : G.Adj x y) (b : G.IsBridge s(x,y)) :
    Gate G (bank G x y) x y := by
  have hx : x ∈ bank G x y := Reachable.refl x
  have hy : y ∉ bank G x y := isBridge_iff.mp b
  refine ⟨hx,hy,?_⟩
  intro p q hp hq
  obtain ⟨w,hw⟩ := c.exists_walk_length_eq_dist p q
  obtain ⟨u,v,adj,hu,hv,len⟩ := crosses c _ w hp hq
  have he : s(u,v) = s(x,y) := by
    by_contra ne
    exact hv ((bank_same adj ne).mp hu)
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨he,_⟩
  · have lo := four c p u v q
    have h1 := dist_eq_one_iff_adj.mpr a
    omega
  · exact (hy (he ▸ hu)).elim

namespace Arcs

variable (A : Arcs G G.edgeSet)

theorem unchanged (c : G.Connected) {x y : V} (a : G.Adj x y)
    (b : G.IsBridge s(x,y)) (i : G.edgeSet) (ne : s(A.tail i,A.head i) ≠ s(x,y)) :
    A.cost x i = A.cost y i := by
  have g := bank_gate c a b
  have same := bank_same (A.adjacent i) ne
  have left : ∀ t ∈ bank G x y, G.dist y t = G.dist x t + 1 := by
    intro t ht
    have e := g.2.2 t y ht g.2.1
    rw [dist_self,dist_comm (u:=t) (v:=y),dist_comm (u:=t) (v:=x)] at e
    omega
  have right : ∀ t ∉ bank G x y, G.dist x t = G.dist y t + 1 := by
    intro t ht
    have e := g.2.2 x t g.1 ht
    rw [dist_self,dist_comm (u:=t) (v:=y)] at e
    omega
  unfold cost
  by_cases h : A.tail i ∈ bank G x y
  · rw [left _ h, left _ (same.mp h)]
    omega
  · rw [right _ h, right _ (mt same.mpr h)]
    omega

variable [Fintype G.edgeSet]

theorem move (ha : Represents A) (t : G.IsTree) {x y : V} (a : G.Adj x y) :
    A.budget x ≤ A.budget y + 2 := by
  classical
  let f : G.edgeSet := ⟨s(x,y),G.mem_edgeSet.mpr a⟩
  have b := isAcyclic_iff_forall_adj_isBridge.mp t.isAcyclic a
  have eq : ∑ i : G.edgeSet, (if i = f then 2 else 0 : ℕ) = 2 := by simp
  unfold budget
  rw [← eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = f
  · rw [if_pos hi]
    have h := (A.adjacent i).diff_dist_adj (u:=x)
    unfold cost
    omega
  · have ne : s(A.tail i,A.head i) ≠ s(x,y) := by
      rw [ha i]
      exact fun he => hi (Subtype.ext he)
    rw [A.unchanged t.connected a b i ne]
    omega

theorem along (ha : Represents A) (t : G.IsTree) {x y : V} (w : G.Walk x y) :
    A.budget x ≤ A.budget y + 2 * w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [Walk.length_cons]
    have := A.move ha t a
    omega

end Arcs

variable [Fintype V] [Fintype G.edgeSet]

theorem tree_bound (t : G.IsTree) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    deficit G w ≤ 2 * minimum t.connected w := by
  obtain ⟨r,_,er⟩ := Finset.exists_mem_eq_inf' (univ_nonempty_iff.mpr t.connected.nonempty)
    (transmission G w)
  obtain ⟨A,ha,h⟩ := orient G (fun _ v => G.dist r v)
  have zero : A.budget r = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hh : G.dist r (A.head i) ≤ G.dist r (A.tail i) := h i
    have he := t.dist_ne_of_adj r (A.adjacent i)
    unfold Arcs.cost
    omega
  apply le_trans (deficit_le A ha w)
  rw [minimum,er,transmission,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  obtain ⟨p,hp⟩ := t.connected.exists_walk_length_eq_dist x r
  have hp' := A.along ha t p
  rw [zero,Nat.zero_add,hp] at hp'
  calc
    w x * (A.budget x : ℝ) ≤ w x * (↑(2 * G.dist x r) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp') (hw x)
    _ = _ := by push_cast; ring

theorem tree_eq (t : G.IsTree) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    mostar G w = (Fintype.card G.edgeSet : ℝ) * (∑ x : V, w x) -
      2 * minimum t.connected w := by
  have lo := tree_bound t w hw
  unfold deficit at lo
  exact le_antisymm (mostar_le t.connected w hw) (by linarith)

end
end LeanProofs.OCP.GraphHunt2Mostar
