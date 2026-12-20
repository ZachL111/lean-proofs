import LeanProofs.OCP.GraphSearch.Start

/-! Copied from open-conjectures-public problems/graph-search/lean/Ratio/Pair.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! The adjacent dominating pair. Two open neighborhoods suffice to
handle both parities without a separate degree boundary case. -/

namespace LeanProofs.OCP.GraphSearch
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

theorem open_pair (a : G.Adj x y) (c : Covers G {x,y} (Q G)) :
    ∀ v ∈ Q G, G.Adj x v ∨ G.Adj y v := by
  intro v hv
  rcases c hv with e|⟨u,hu,b⟩
  · rcases mem_insert.mp e with rfl|h
    · exact Or.inr a.symm
    · exact Or.inl (mem_singleton.mp h ▸ a)
  · rcases mem_insert.mp hu with rfl|h
    · exact Or.inl b
    · exact Or.inr (mem_singleton.mp h ▸ b)

theorem adjacent_bound [Nonempty V] (hx : x ∈ Q G) (hy : y ∈ Q G)
    (a : G.Adj x y) (c : Covers G {x,y} (Q G)) :
    i G ≤ alpha G + 1 ∨ i G < alpha G + (Fintype.card V - 2) / 2 := by
  by_contra bad
  push Not at bad
  let k := i G - alpha G
  have n : Fintype.card V ≤ 2*k+3 := by unfold k; omega
  have pos := alpha_pos G
  have ik : k + 1 ≤ i G := by unfold k; omega
  have pair := open_pair a c
  have low : k < Δ G := by
    have sub : Q G \ N G x ⊆ N G y := by
      intro v hv
      obtain ⟨p,q⟩ := mem_sdiff.mp hv
      exact mem_N.mpr ((pair v p).resolve_left (fun e => q (mem_N.mpr e)))
    have b := card_le_card sub
    rw [card_N] at b
    have r := residual_bound G x
    have m := mem_Q.mp hy
    unfold k
    omega
  have small : #(N G x ∪ N G y) < #(@univ V _) := by
    have b := card_union_le (N G x) (N G y)
    rw [card_N,card_N] at b
    have d := degree_bound G
    have u := mem_Q.mp hx
    have v := mem_Q.mp hy
    rw [card_univ]
    omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card small
  have zx : ¬G.Adj z x := fun b => hz (mem_union.mpr (.inl (mem_N.mpr b.symm)))
  have zy : ¬G.Adj z y := fun b => hz (mem_union.mpr (.inr (mem_N.mpr b.symm)))
  have zm : z ∈ M G := by
    by_contra no
    exact (pair z (mem_compl.mpr no)).elim (fun h => zx h.symm) (fun h => zy h.symm)
  have missed : ∃ u ∈ Q G, u ≠ x ∧ ¬G.Adj z u ∧ ¬G.Adj x u := by
    by_contra none
    have b := unblocked (free_two zx) (B:={x}) (by
      intro u hu
      by_cases e : u=x
      · exact Or.inl (mem_singleton.mpr e)
      by_cases f : G.Adj z u
      · exact Or.inr ⟨z,mem_insert_self _ _,f⟩
      by_cases g : G.Adj x u
      · exact Or.inr ⟨x,by simp,g⟩
      exact False.elim (none ⟨u,hu,e,f,g⟩))
    rw [card_singleton] at b
    omega
  obtain ⟨u,hu,ux,zu,xu⟩ := missed
  have yu := (pair u hu).resolve_left xu
  have excluded := exclude (free_two zy) (B:=insert u (insert x (N G z))) (by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact ⟨y,by simp,yu⟩
    rcases mem_insert.mp h with rfl|h'
    · exact ⟨y,by simp,a.symm⟩
    · exact ⟨z,mem_insert_self _ _,mem_N.mp h'⟩)
  rw [card_insert_of_notMem (by simp [ux,zu]),card_insert_of_notMem (by simp [zx]),
      card_N,mem_M.mp zm] at excluded
  omega

end
end LeanProofs.OCP.GraphSearch
