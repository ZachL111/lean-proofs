import LeanProofs.OCP.GraphSearch.Basic

/-! Copied from open-conjectures-public problems/graph-search/lean/Ratio/Start.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Bounds from extending a specified independent set. -/

namespace LeanProofs.OCP.GraphSearch
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {S B : Finset V}

theorem exclude (fr : Free G S) (blocked : ∀ x ∈ B, ∃ y ∈ S, G.Adj y x) :
    i G + #B ≤ Fintype.card V := by
  obtain ⟨T,st,h,c⟩ := extend fr
  have dis : Disjoint T B := by
    apply Finset.disjoint_left.mpr
    intro x hx xb
    obtain ⟨y,hy,a⟩ := blocked x xb
    exact h (st hy) hx a
  have b := card_le_univ (T ∪ B)
  rw [card_union_of_disjoint dis] at b
  exact (Nat.add_le_add_right (i_le h c) _).trans b

theorem degree_bound (G : SimpleGraph V) [Nonempty V] :
    i G + Δ G ≤ Fintype.card V := by
  obtain ⟨x,hx⟩ := max_vertex G
  have h := exclude (free_one G x) (B:=N G x)
    (fun _ h => ⟨x,mem_singleton_self _,mem_N.mp h⟩)
  rwa [card_N,mem_M.mp hx] at h

theorem unblocked (fr : Free G S)
    (h : ∀ x ∈ Q G, x ∈ B ∨ ∃ y ∈ S, G.Adj y x) :
    i G ≤ alpha G + #B := by
  obtain ⟨T,st,f,c⟩ := extend fr
  have sub : T \ M G ⊆ B := by
    intro x hx
    obtain ⟨ht,hm⟩ := mem_sdiff.mp hx
    rcases h x (mem_compl.mpr hm) with e|⟨y,hy,a⟩
    · exact e
    · exact False.elim (f (st hy) ht a)
  have a := alpha_ge (f.sub (inter_subset_left (s₂:=M G))) (inter_subset_right)
  have b := card_le_card sub
  have q := i_le f c
  have e := card_sdiff_add_card_inter T (M G)
  omega

theorem residual_bound (G : SimpleGraph V) (x : V) :
    i G ≤ alpha G + #(Q G \ N G x) := by
  apply unblocked (free_one G x)
  intro y hy
  by_cases h : y ∈ N G x
  · exact Or.inr ⟨x,mem_singleton_self _,mem_N.mp h⟩
  · exact Or.inl (mem_sdiff.mpr ⟨hy,h⟩)

theorem independent_dom (fr : Free G S) (c : Covers G S (Q G)) :
    i G ≤ alpha G + #S :=
  unblocked fr (fun _ hx => c hx)

/-- At maximum degree at most two, every minimum dominating set in
the residual graph is independent. No connectivity is needed. -/
theorem free_dom (low : Δ G ≤ 2) (s : S ⊆ Q G) (c : Covers G S (Q G))
    (e : #S = gamma G) : Free G S := by
  intro x hx y hy a
  have one : #(N G x) ≤ 1 := by
    rw [card_N]
    have := mem_Q.mp (s hx)
    omega
  have smaller : Covers G (S.erase x) (Q G) := by
    intro v hv
    by_cases eq : v = x
    · subst v
      exact Or.inr ⟨y,mem_erase.mpr ⟨a.ne.symm,hy⟩,a.symm⟩
    rcases c hv with z|⟨u,hu,b⟩
    · exact Or.inl (mem_erase.mpr ⟨eq,z⟩)
    by_cases hu' : u = x
    · subst u
      have same := card_le_one.mp one _ (mem_N.mpr b) _ (mem_N.mpr a)
      exact Or.inl (mem_erase.mpr ⟨eq,same.symm ▸ hy⟩)
    · exact Or.inr ⟨u,mem_erase.mpr ⟨hu',hu⟩,b⟩
  have q := gamma_le ((erase_subset x S).trans s) smaller
  have r := card_lt_card (erase_ssubset hx)
  omega

end
end LeanProofs.OCP.GraphSearch
