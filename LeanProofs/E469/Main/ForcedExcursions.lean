-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ForcedExcursions.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PrimeEstimates

/-!
# Forced-excursion inequalities

This module proves the exact elementary recurrence bounds and the algebraic
Bellman allocation used in Section 5. Prime-sum estimates enter only through
the explicit `PrimeEstimatePackage` defined in `PrimeEstimates`.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The next forced ratio from equation (5.1). -/
def rhoNext (tau p : ℝ) : ℝ := p * (p - tau) / (tau * (p + 1))

/-- Equation (5.2): the exact recurrence is bounded below by `p / tau - 2`. -/
theorem rhoNext_lower {tau p : ℝ} (htau : 1 ≤ tau) (hp : 0 ≤ p) :
    p / tau - 2 ≤ rhoNext tau p := by
  have htau0 : 0 < tau := lt_of_lt_of_le zero_lt_one htau
  have hp1 : 0 < p + 1 := by linarith
  have hden : 0 < tau * (p + 1) := mul_pos htau0 hp1
  have hid :
      rhoNext tau p - (p / tau - 2) =
        (p * (tau - 1) + 2 * tau) / (tau * (p + 1)) := by
    simp only [rhoNext]
    field_simp [ne_of_gt htau0, ne_of_gt hp1]
    ring
  rw [← sub_nonneg, hid]
  exact div_nonneg (by positivity) (le_of_lt hden)

/-- The useful part of equation (5.3): a child that exits forced mode has
`p < 2 * tau + 1`. -/
theorem exit_range {tau p : ℝ} (htau : 0 < tau) (hp : 0 ≤ p)
    (hexit : rhoNext tau p < 1) : p < 2 * tau + 1 := by
  by_contra h
  have hp1 : 0 < p + 1 := by linarith
  have hden : 0 < tau * (p + 1) := mul_pos htau hp1
  have hlarge : 2 * tau + 1 ≤ p := le_of_not_gt h
  have hone : 1 ≤ rhoNext tau p := by
    rw [rhoNext, le_div_iff₀ hden]
    nlinarith
  linarith

/-- The forced potential's logarithmic factor. -/
def forcedZ (sigma frontier : ℝ) : ℝ :=
  1 + Real.log sigma / Real.log (2 * frontier)

/-- The forced potential from equation (5.7). -/
def forcedW (A a sigma tau frontier : ℝ) : ℝ :=
  A * Real.exp (-a * (frontier / tau)) * forcedZ sigma frontier

/-- If continuing and exiting children each consume at most one quarter of a
nonnegative parent potential, their combined cost satisfies the Bellman bound. -/
theorem forced_bellman_of_quarter_bounds {continuing exiting parent : ℝ}
    (hparent : 0 ≤ parent) (hcontinuing : continuing ≤ parent / 4)
    (hexiting : exiting ≤ parent / 4) :
    exiting + continuing ≤ parent := by
  linarith

/-- The threshold choice in (5.10) makes the continuing-child coefficient at
most one quarter. -/
theorem continuingCost_le_quarter (pkg : PrimeEstimatePackage)
    {a P continuing parent : ℝ}
    (hlog : 0 < Real.log (2 * P))
    (hthreshold : 8 * Real.exp (2 * a) * pkg.tailConstant a ≤
      Real.log (2 * P))
    (hparent : 0 ≤ parent)
    (hcontinuing : continuing ≤
      (2 * Real.exp (2 * a) * pkg.tailConstant a / Real.log (2 * P)) * parent) :
    continuing ≤ parent / 4 := by
  have hcoefficient :
      2 * Real.exp (2 * a) * pkg.tailConstant a / Real.log (2 * P) ≤
        (1 : ℝ) / 4 := by
    apply (div_le_iff₀ hlog).2
    nlinarith
  calc
    continuing ≤
        (2 * Real.exp (2 * a) * pkg.tailConstant a /
          Real.log (2 * P)) * parent := hcontinuing
    _ ≤ ((1 : ℝ) / 4) * parent :=
      mul_le_mul_of_nonneg_right hcoefficient hparent
    _ = parent / 4 := by ring

/-- The choice `A ≥ 8 cUpper M3 exp (3a)` makes the exiting-child cost at
most one quarter of any parent potential with the stated lower bound. -/
theorem exitingCost_le_quarter (pkg : PrimeEstimatePackage)
    {a A L Z exiting parent : ℝ}
    (hL : 1 ≤ L) (hZ : 0 ≤ Z)
    (hA : 8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a) ≤ A)
    (hparent : A * Real.exp (-3 * a) * Z ≤ parent)
    (hexiting : exiting ≤ 2 * (pkg.cUpper * pkg.M3) / L * Z) :
    exiting ≤ parent / 4 := by
  have hB : 0 ≤ pkg.cUpper * pkg.M3 :=
    mul_nonneg pkg.cUpper_nonneg pkg.M3_nonneg
  have hexp : Real.exp (3 * a) * Real.exp (-3 * a) = 1 := by
    calc
      Real.exp (3 * a) * Real.exp (-3 * a) =
          Real.exp (3 * a + -3 * a) := (Real.exp_add _ _).symm
      _ = 1 := by ring_nf; exact Real.exp_zero
  have hAexp :
      8 * (pkg.cUpper * pkg.M3) ≤ A * Real.exp (-3 * a) := by
    calc
      8 * (pkg.cUpper * pkg.M3) =
          (8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a)) *
            Real.exp (-3 * a) := by rw [mul_assoc, hexp, mul_one]
      _ ≤ A * Real.exp (-3 * a) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
  have hdiv : 2 * (pkg.cUpper * pkg.M3) / L ≤
      2 * (pkg.cUpper * pkg.M3) :=
    div_le_self (by positivity) hL
  have hquarter : 2 * (pkg.cUpper * pkg.M3) ≤
      A * Real.exp (-3 * a) / 4 := by
    linarith
  calc
    exiting ≤ 2 * (pkg.cUpper * pkg.M3) / L * Z := hexiting
    _ ≤ 2 * (pkg.cUpper * pkg.M3) * Z :=
      mul_le_mul_of_nonneg_right hdiv hZ
    _ ≤ (A * Real.exp (-3 * a) / 4) * Z :=
      mul_le_mul_of_nonneg_right hquarter hZ
    _ = (A * Real.exp (-3 * a) * Z) / 4 := by ring
    _ ≤ parent / 4 := div_le_div_of_nonneg_right hparent (by norm_num)

/-- Algebraic form of the comparison `F ≤ D` in equations (5.14) and (5.15).
The endpoint and slope hypotheses are exactly the two checks made by the
choices of `K` and `T`. -/
theorem excursionUpper_le_deficitLower
    {Q cLower L logTau logSigma B : ℝ}
    (hL : 0 < L) (hrange : logTau ≤ logSigma)
    (hslope : Q / L ≤ cLower)
    (hendpoint : Q * (1 + logTau / L) ≤ cLower * B) :
    Q * (1 + logSigma / L) / L ≤
      cLower * (logSigma - logTau + B) / L := by
  apply (div_le_div_iff_of_pos_right hL).2
  calc
    Q * (1 + logSigma / L) =
        Q * (1 + logTau / L) + (Q / L) * (logSigma - logTau) := by ring
    _ ≤ cLower * B + cLower * (logSigma - logTau) := by
      exact add_le_add hendpoint
        (mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hrange))
    _ = cLower * (logSigma - logTau + B) := by ring

end

end LeanProofs.E469.Main
