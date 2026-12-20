import LeanProofs.OCP.GraphSearch.Sharp
import LeanProofs.OCP.GraphSearch.Statements

/-! # Bridges for graph-search: Theorem 1 and Corollary 2 from the paper's Lean -/

namespace LeanProofs.OCP.GraphSearch

open SimpleGraph Finset Classical

variable {V : Type} [Fintype V]

theorem M_eq (G : SimpleGraph V) : Paper.M G = M G := by
  unfold Paper.M M deg Δ
  rfl

theorem alpha_eq (G : SimpleGraph V) : Paper.alphaM G = alpha G := by
  unfold Paper.alphaM alpha
  congr 1
  ext S
  simp [M_eq, free_iff]

theorem gamma_eq (G : SimpleGraph V) : Paper.gammaQ G = gamma G := by
  unfold Paper.gammaQ gamma
  rw [Nat.sInf_def]
  · congr 1
  · obtain ⟨k, h⟩ := dom_exists G
    exact ⟨k, by simpa [Paper.Q, Q, M_eq, Covers] using h⟩

theorem i_eq (G : SimpleGraph V) : Paper.iNum G = i G := by
  unfold Paper.iNum i
  apply le_antisymm
  · exact Nat.sInf_le (Nat.find_spec (min_exists G))
  · exact Nat.find_min' (min_exists G) (Nat.sInf_mem (s := {k | ∃ S : Finset V,
      Maximal (fun T : Set V => G.IsIndepSet T) (S : Set V) ∧ S.card = k}) (min_exists G))

theorem ratio_eq (G : SimpleGraph V) : Paper.ratio G = ratio G := by
  unfold Paper.ratio ratio denom
  rw [alpha_eq, gamma_eq, i_eq]

theorem theorem_1 : Paper.Theorem_1 := by
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨h1, G, c, e⟩ := sharpRatio (Fin n)
  simp only [Fintype.card_fin] at h1 e
  refine ⟨fun G => ?_, G, c, ?_⟩
  · rw [ratio_eq]; exact h1 G
  · rw [ratio_eq]; exact e

theorem corollary_2 : Paper.Corollary_2 := by
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := firstFailure (Fin n)
  simp only [Fintype.card_fin] at h
  rw [← h]
  simp only [alpha_eq, gamma_eq, i_eq]

theorem theorem_1_nonvacuous : ∃ n : ℕ, 1 ≤ n := ⟨1, le_rfl⟩

end LeanProofs.OCP.GraphSearch
