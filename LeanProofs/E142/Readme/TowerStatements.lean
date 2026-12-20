import LeanProofs.Common.APFree
import LeanProofs.Common.R3Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Statements: front-matter records of the erdos-142 collection from the torus towers

Source: erdos-142 commit 1d79401, `README.md` ("Main bounds", "Three terms") and `COMPARISON.md` ("Three and
four terms"). Rows `e142/_readme/R1` to `R4`. Only definitions and closed `Prop` statements live here.
-/

namespace LeanProofs.E142.Readme

/-- Record `e142/_readme/R1` (README.md, "Main bounds", "Three terms"): "For every fixed `0 < ε < 1/3.7109`
and all sufficiently large `N`, the upper-bound and lower-bound manuscripts give
`N exp(-2.085825612785 √(log N)) ≤ r_3(N) ≤ N exp(-c_ε (log N)^{1/3.7109-ε})`" (natural logarithms).
The lower half (tower-interpolation) does not depend on `ε`; the upper half has its own constant `c_ε > 0`
for each `ε` (`LeanProofs.R3UpperBound`). "For all sufficiently large `N`" is an existential threshold; the
conjunction below is equivalent to one threshold for both halves at each `ε`. -/
def Record_R1 : Prop :=
  (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) * Real.exp (-(2.085825612785 : ℝ) * Real.sqrt (Real.log N)) ≤ (r 3 N : ℝ)) ∧
  ∀ ε : ℝ, 0 < ε → ε < 10000 / 37109 → R3UpperBound (10000 / 37109 - ε)

/-- Record `e142/_readme/R2` (COMPARISON.md, "Three and four terms"): the threshold
`√(8 log₂(1/0.580518528100))` of tower-interpolation lies strictly between `2.505331884336506` and
`2.505331884336507`. (The lower bound with this coefficient is the table record `e142/_table/k3`.) -/
def Record_R2 : Prop :=
  (2.505331884336506 : ℝ) < Real.sqrt (8 * Real.logb 2 (1 / 0.580518528100)) ∧
    Real.sqrt (8 * Real.logb 2 (1 / 0.580518528100)) < 2.505331884336507

/-- Record `e142/_readme/R3` (COMPARISON.md, "Three and four terms"): "The corresponding natural-log
threshold lies between `2.085825612784762` and `2.085825612784763`", the threshold being
`√(8 ln(1/0.580518528100))`. Read as strict inequalities (the stronger reading; R2's sentence says
"strictly"). -/
def Record_R3 : Prop :=
  (2.085825612784762 : ℝ) < Real.sqrt (8 * Real.log (1 / 0.580518528100)) ∧
    Real.sqrt (8 * Real.log (1 / 0.580518528100)) < 2.085825612784763

/-- Record `e142/_readme/R4` (COMPARISON.md, "Three and four terms"): "The earlier two-regime ... paper
proves the bound with any fixed binary coefficient strictly above `√(8 log₂(1/0.58051852769)) < 2.505331885964
< 2.505331886` (`C_nat < 2.085825615`)". Strongest reading: the numerical chain, the natural-log threshold
`√(8 ln(1/0.58051852769)) < 2.085825615`, and the bound itself: for every fixed `C` above the binary
threshold, `r_3(N) ≥ N 2^{-C √(log₂ N)}` for all large `N`. -/
def Record_R4 : Prop :=
  (Real.sqrt (8 * Real.logb 2 (1 / 0.58051852769)) < 2.505331885964 ∧
    (2.505331885964 : ℝ) < 2.505331886 ∧
    Real.sqrt (8 * Real.log (1 / 0.58051852769)) < 2.085825615) ∧
  ∀ C : ℝ, Real.sqrt (8 * Real.logb 2 (1 / 0.58051852769)) < C →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 N)) ≤ (r 3 N : ℝ)

end LeanProofs.E142.Readme
