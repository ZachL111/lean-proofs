import LeanProofs.E142.RankSaving.Statements
import LeanProofs.Common.BohrBasic

/-!
# Non-vacuity witness for Lemma A2 of rank-saving

The definitions under the statements are those of `LeanProofs/Common/BohrAnalysis.lean` and
`LeanProofs/Common/APFree.lean`, whose sanity lemmas are in `BohrAnalysisSanity.lean` and `APFreeSanity.lean`.
Theorem A has no hypotheses (only `n ≥ 3`, met by `n = 3`).
-/

namespace LeanProofs.E142.RankSaving

open LeanProofs.FinAnalysis

/-- The hypotheses of Lemma A2 can be met: `G = ZMod 3`, the trivial character with radius `1` (so `B = G`),
`Y = {0}`, `δ = ν = 1`. -/
theorem lemma_A2_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Γ : Finset (AddChar G ℂ)) (r : ℝ) (Y : Finset G)
      (δ ν : ℝ), Odd (Fintype.card G) ∧ IsBohrPresentation Γ r ∧ IsRegular Γ r ∧ Y ⊆ bohr Γ r ∧ Y.Nonempty ∧
      0 < δ ∧ δ ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 := by
  refine ⟨ZMod 3, inferInstance, inferInstance, {0}, 1, {0}, 1, 1, ?_, isBohrPresentation_trivial,
    isRegular_trivial one_pos, ?_, Finset.singleton_nonempty 0, one_pos, le_rfl, one_pos, le_rfl⟩
  · rw [ZMod.card]; exact ⟨1, rfl⟩
  · rw [bohr_trivial (by norm_num)]; exact Finset.subset_univ _

/-- Theorem A's only condition `n ≥ 3` is met. -/
theorem theorem_A_condition : 3 ≤ 3 := le_rfl

end LeanProofs.E142.RankSaving
