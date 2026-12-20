import LeanProofs.OCP.GraphHunt2EulerDiameter.Graph

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Edges.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Identify the ordered sum with the usual sum over unordered edges
in terms of Mathlib's degrees and edge finset. -/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

def unorderedWeight (l : ℝ) (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => W l (G.degree x) (G.degree y), fun _ _ => flip _ _ _⟩

def sombor (l : ℝ) (G : SimpleGraph V) :=
  ∑ e ∈ G.edgeFinset, unorderedWeight l G e

theorem degree_agrees (G : SimpleGraph V) (x : V) :
    degreeR G x = (G.degree x:ℝ) := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rfl

theorem index_agrees (l : ℝ) (G : SimpleGraph V) : index l G = sombor l G := by
  let A := univ.filter (fun p : V × V => G.Adj p.1 p.2)
  let π := fun p : V × V => s(p.1,p.2)
  let w := fun p : V × V => W l (degreeR G p.1) (degreeR G p.2)
  have h : ∀ i ∈ A, π i ∈ G.edgeFinset :=
    fun _ hi => mem_edgeFinset.mpr (G.mem_edgeSet.mpr (mem_filter.mp hi).2)
  have ordered : ∑ x, ∑ y, edge l G x y = ∑ p ∈ A, w p := by
    unfold A
    rw [sum_filter,Fintype.sum_prod_type]
    rfl
  unfold index sombor
  rw [ordered,← sum_fiberwise_of_maps_to h,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),sum_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨x,y⟩ hxy
  have a := G.mem_edgeSet.mp (mem_edgeFinset.mp hxy)
  have b : A.filter (fun p => π p = s(x,y)) = {(x,y),(y,x)} := by
    ext ⟨u,v⟩
    simp only [A,π,mem_filter,mem_univ,true_and,Sym2.eq_iff,
      mem_insert,mem_singleton,Prod.mk.injEq]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a
    · exact a.symm
  have ne : (x,y) ∉ ({(y,x)} : Finset (V × V)) := by simp [a.ne]
  rw [b,sum_insert ne,sum_singleton]
  simp only [w,degree_agrees,unorderedWeight,Sym2.lift_mk]
  rw [flip l (G.degree y) (G.degree x)]
  ring

end
end LeanProofs.OCP.GraphHunt2EulerDiameter
