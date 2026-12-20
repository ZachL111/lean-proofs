import LeanProofs.Common.IncrMain
import LeanProofs.E142.CoupledSkipping.Increment24
import LeanProofs.E142.CoupledSkipping.Lemma25

/-!
# Theorem 2.6 of `coupled-skipping` (high-power localized second-moment density increment)

Paper: erdos-142 commit 1d79401, `coupled-skipping/main.tex`, lines 632-716 (the text equals lines 710-794 of `replica-permutation/main.tex`).

`theorem_2_6 : Theorem_2_6` (the statement of `StatementsIncrement23.lean`, unchanged). It is
`LeanProofs.Incr.increment` (`LeanProofs/Common/IncrMain.lean`: the repeated cap reduction, on the scalar
machine `LeanProofs/Common/CapReduction*.lean`) applied to the final assertion of Lemma 2.4 (`lemma_2_4`) and
to Lemma 2.5 (`lemma_2_5`).
-/

namespace LeanProofs.E142.CoupledSkipping

/-- **Theorem 2.6 of coupled-skipping.** -/
theorem theorem_2_6 : Theorem_2_6 := LeanProofs.Incr.increment lemma_2_4.2 lemma_2_5

end LeanProofs.E142.CoupledSkipping
