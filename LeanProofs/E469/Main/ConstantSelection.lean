-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ConstantSelection.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.BootstrapBoundary
import LeanProofs.E469.Main.ForcedFirstReturn
import LeanProofs.E469.Main.PrimeEstimateRealization

/-!
# Global constant selection

This module makes the manuscript's dependency-ordered choice of
`a, A, Q, K, T` explicit. It starts from a matched prime-estimate package and
constructs all scalar thresholds used by the candidate, forced, terminal, and
bootstrap boundaries.
-/

namespace LeanProofs.E469.Main

noncomputable section

open Filter

/-! ## A natural logarithmic threshold -/

/-- The logarithms `log (2T)` are unbounded along natural `T`, with `T` also
chosen at least two. -/
theorem exists_nat_two_le_and_real_le_log_two_mul (bound : Real) :
    ∃ T : Nat, 2 <= T ∧ bound <= Real.log (2 * (T : Real)) := by
  have harg : Tendsto (fun T : Nat => (2 : Real) * (T : Real)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hlog : Tendsto (fun T : Nat => Real.log (2 * (T : Real)))
      atTop atTop :=
    Real.tendsto_log_atTop.comp harg
  have heventually :=
    (Filter.eventually_ge_atTop (2 : Nat)).and
      (hlog.eventually_ge_atTop bound)
  obtain ⟨T, hT, hbound⟩ := heventually.exists
  exact ⟨T, hT, hbound⟩

/-! ## The complete scalar record -/

/-- Constants and every scalar threshold selected in Sections 4 through 6. -/
structure ConstantSelection (matched : MatchedPrimeEstimatePackage) where
  a : Real
  A : Real
  Q : Real
  K : Real
  T : Nat
  a_eq_one : a = 1
  a_pos : 0 < a
  A_nonneg : 0 <= A
  A_exit_threshold :
    8 * (matched.estimate.cUpper * matched.estimate.M3) *
      Real.exp (3 * a) <= A
  Q_eq : Q =
    2 * matched.estimate.cUpper * matched.estimate.M3 +
      2 * A * Real.exp (2 * a) * matched.estimate.tailConstant a *
        Real.exp (-a)
  Q_nonneg : 0 <= Q
  K_gt_H : matched.estimate.H < K
  K_gap :
    2 * Q / matched.estimate.cLower + 1 <=
      K - matched.estimate.H
  T_two_le : 2 <= T
  log_one : 1 <= Real.log (2 * (T : Real))
  log_continuing :
    8 * Real.exp (2 * a) * matched.estimate.tailConstant a <=
      Real.log (2 * (T : Real))
  log_candidate_exit :
    K + matched.estimate.H + 1 <= Real.log (2 * (T : Real))
  log_excursion_slope :
    2 * Q / matched.estimate.cLower <= Real.log (2 * (T : Real))

/-! ## Existence by explicit formulas -/

/-- A matched prime-estimate package admits a simultaneous choice of all
manuscript constants and thresholds. -/
theorem constantSelection_exists (matched : MatchedPrimeEstimatePackage) :
    Nonempty (ConstantSelection matched) := by
  let pkg := matched.estimate
  let a : Real := 1
  let A : Real := 8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a)
  let Q : Real :=
    2 * pkg.cUpper * pkg.M3 +
      2 * A * Real.exp (2 * a) * pkg.tailConstant a * Real.exp (-a)
  let K : Real := pkg.H + 2 * Q / pkg.cLower + 2
  let threshold : Real :=
    max 1
      (max (8 * Real.exp (2 * a) * pkg.tailConstant a)
        (max (K + pkg.H + 1) (2 * Q / pkg.cLower)))
  obtain ⟨T, hT, hthreshold⟩ :=
    exists_nat_two_le_and_real_le_log_two_mul threshold
  have hA : 0 <= A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg (by norm_num)
        (mul_nonneg pkg.cUpper_nonneg pkg.M3_nonneg))
      (Real.exp_nonneg _)
  have hQ : 0 <= Q := by
    dsimp [Q]
    have hbase : 0 <= 2 * pkg.cUpper * pkg.M3 :=
      mul_nonneg
        (mul_nonneg (by norm_num) pkg.cUpper_nonneg)
        pkg.M3_nonneg
    have hsecond :
        0 <= 2 * A * Real.exp (2 * a) * pkg.tailConstant a *
          Real.exp (-a) := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num) hA)
            (Real.exp_nonneg _))
          (pkg.tailConstant_nonneg a))
        (Real.exp_nonneg _)
    exact add_nonneg hbase hsecond
  have hQdiv : 0 <= 2 * Q / pkg.cLower := by
    exact div_nonneg (mul_nonneg (by norm_num) hQ) pkg.cLower_pos.le
  have hOne : (1 : Real) <= Real.log (2 * (T : Real)) :=
    (le_max_left _ _).trans hthreshold
  have hContinue :
      8 * Real.exp (2 * a) * pkg.tailConstant a <=
        Real.log (2 * (T : Real)) :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans hthreshold)
  have hCandidate :
      K + pkg.H + 1 <= Real.log (2 * (T : Real)) :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans hthreshold))
  have hSlope :
      2 * Q / pkg.cLower <= Real.log (2 * (T : Real)) :=
    (le_max_right (K + pkg.H + 1) _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans hthreshold))
  refine ⟨{
    a := a
    A := A
    Q := Q
    K := K
    T := T
    a_eq_one := rfl
    a_pos := by norm_num [a]
    A_nonneg := hA
    A_exit_threshold := by rfl
    Q_eq := rfl
    Q_nonneg := hQ
    K_gt_H := by
      dsimp [K]
      linarith
    K_gap := by
      dsimp [K]
      linarith
    T_two_le := hT
    log_one := hOne
    log_continuing := hContinue
    log_candidate_exit := hCandidate
    log_excursion_slope := hSlope
  }⟩

end

end LeanProofs.E469.Main
