import LeanProofs.OCP.ErdosStrausForms.Statements
import Mathlib.Tactic.NormNum

/-! Sanity lemmas for erdos-straus-forms: the identity form `[[1, 0], [0, 1]]` is a loop matrix for `D = 1`, the
step at `w = (1, 1)` returns `(2, 1)`, and `(2, 1)` is a valid pair for `D = 1`, `L = 2` (`1² ≡ -1 mod 2`).
`lemma_3_nonvacuous` exhibits `D = 1`, `L = 2` (the hypotheses `D ≥ 1`, `L ≥ 2`) with a valid pair. -/

namespace LeanProofs.OCP.ErdosStrausForms

theorem loopForm_one : IsLoopForm 1 1 0 1 := by
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num⟩

theorem inRect_example : InRect 2 1 1 1 1 := by
  refine ⟨by decide, by norm_num, by norm_num⟩

theorem returns_example : Returns 1 2 1 0 1 1 1 2 1 := by
  refine ⟨by decide, le_rfl, le_rfl, by decide, 0, 1, by norm_num, by decide⟩

theorem valid_example : Valid 1 2 2 1 := by
  refine ⟨le_rfl, le_rfl, by norm_num, by norm_num, by decide, by decide⟩

theorem not_valid_example : ¬ Valid 1 3 3 1 := by
  rintro ⟨-, -, -, -, -, h⟩; revert h; decide

theorem lemma_3_nonvacuous : (1 : ℤ) ≤ 1 ∧ (2 : ℤ) ≤ 2 ∧ Valid 1 2 2 1 := ⟨le_rfl, le_rfl, valid_example⟩

end LeanProofs.OCP.ErdosStrausForms
