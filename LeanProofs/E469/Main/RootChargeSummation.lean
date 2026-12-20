-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/RootChargeSummation.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PNDOverlap
import LeanProofs.E469.Main.PowerfulSummation
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Summing the decorated root charge

This module formalizes the finite inner sum and the double-series reduction
from Section 9. The three indicators in `rootChargeChoice` make the zero cases
explicit. For valid parameters, the value is exactly
`(1 + log (sigma (w * a * c))) / (w * a * c)`.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

local instance rootChargeSummationDecidablePND : DecidablePred PND :=
  Classical.decPred PND
local instance rootChargeSummationDecidablePowerful : DecidablePred Powerful :=
  Classical.decPred Powerful

/-! ## The elementary divisor-sum logarithm bound -/

/-- The crude divisor-sum estimate needed by the root charge. -/
theorem log_sigma_le_two_log {m : Nat} (hm : 0 < m) :
    Real.log (sigma m : Real) <= 2 * Real.log (m : Real) := by
  have hsigmaPosNat : 0 < sigma m := by
    simpa [sigma] using ArithmeticFunction.sigma_pos 1 m hm.ne'
  have hsigmaLeNat : sigma m <= m ^ 2 := by
    simpa [sigma] using ArithmeticFunction.sigma_le_pow_succ 1 m
  have hsigmaPos : (0 : Real) < sigma m := by exact_mod_cast hsigmaPosNat
  have hsigmaLe : (sigma m : Real) <= (m : Real) ^ 2 := by
    exact_mod_cast hsigmaLeNat
  calc
    Real.log (sigma m : Real) <= Real.log ((m : Real) ^ 2) :=
      Real.log_le_log hsigmaPos hsigmaLe
    _ = 2 * Real.log (m : Real) := by rw [Real.log_pow]; norm_num

/-! ## Exact finite root charges -/

/-- The unfiltered analytic charge for one overlap value `c`. -/
def rawRootCharge (w a c : Nat) : Real :=
  (1 + Real.log (sigma (w * a * c) : Real)) *
    ((w : Real)⁻¹) * ((a : Real)⁻¹) * ((c : Real)⁻¹)

/-- The inverse-factor form of the raw charge is exactly the displayed
quotient from the manuscript. -/
theorem rawRootCharge_eq_div (w a c : Nat) :
    rawRootCharge w a c =
      (1 + Real.log (sigma (w * a * c) : Real)) /
        ((w * a * c : Nat) : Real) := by
  simp only [rawRootCharge, Nat.cast_mul, div_eq_mul_inv]
  ring

/-- The root charge attached to one subset of the prime factors of `w`.
The indicators for `w`, `a`, and nonzero `a` are deliberately separate. -/
def rootChargeChoice (w a : Nat) (choice : Finset Nat) : Real :=
  if PND w then
    if Powerful a then
      if a ≠ 0 then rawRootCharge w a (overlapChoiceValue choice) else 0
    else 0
  else 0

/-- The finite inner charge obtained by summing over all squarefree overlap
choices from the prime factors of `w`. -/
def rootChargeInner (w a : Nat) : Real :=
  w.primeFactors.powerset.sum fun choice => rootChargeChoice w a choice

/-- The Section 9 charge as a function on the outer parameter pair. -/
def rootCharge (parameter : Nat × Nat) : Real :=
  rootChargeInner parameter.1 parameter.2

/-- Raw root charges are nonnegative. -/
theorem rawRootCharge_nonneg (w a c : Nat) : 0 <= rawRootCharge w a c := by
  have hlog : 0 <= Real.log (sigma (w * a * c) : Real) :=
    Real.log_natCast_nonneg _
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Filtered overlap charges are nonnegative. -/
theorem rootChargeChoice_nonneg (w a : Nat) (choice : Finset Nat) :
    0 <= rootChargeChoice w a choice := by
  simp only [rootChargeChoice]
  split_ifs
  · exact rawRootCharge_nonneg _ _ _
  all_goals norm_num

/-- Each finite inner root charge is nonnegative. -/
theorem rootChargeInner_nonneg (w a : Nat) : 0 <= rootChargeInner w a := by
  exact Finset.sum_nonneg fun choice _ => rootChargeChoice_nonneg w a choice

/-- The outer root-charge function is nonnegative. -/
theorem rootCharge_nonneg (parameter : Nat × Nat) : 0 <= rootCharge parameter :=
  rootChargeInner_nonneg parameter.1 parameter.2

/-! ## A separable envelope for the finite inner sum -/

/-- The separable upper envelope for one overlap choice. -/
def rootChargeEnvelope (w a : Nat) (choice : Finset Nat) : Real :=
  ((w : Real)⁻¹) * ((a : Real)⁻¹) *
    ((1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real)) *
        ((overlapChoiceValue choice : Nat) : Real)⁻¹ +
      2 * Real.log ((overlapChoiceValue choice : Nat) : Real) *
        ((overlapChoiceValue choice : Nat) : Real)⁻¹)

/-- The divisor-sum logarithm and multiplicativity of the ordinary logarithm
put each valid raw charge below the separable envelope. -/
theorem rawRootCharge_le_envelope {w a : Nat} {choice : Finset Nat}
    (hw : PND w) (ha0 : a ≠ 0)
    (hchoice : choice ⊆ w.primeFactors) :
    rawRootCharge w a (overlapChoiceValue choice) <=
      rootChargeEnvelope w a choice := by
  let c := overlapChoiceValue choice
  have hwpos : 0 < w := hw.1.1
  have hapos : 0 < a := Nat.pos_of_ne_zero ha0
  have hcdvd : c ∣ w := overlapChoiceValue_dvd hchoice
  have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcdvd hwpos
  have hmpos : 0 < w * a * c := Nat.mul_pos (Nat.mul_pos hwpos hapos) hcpos
  have hwne : (w : Real) ≠ 0 := by exact_mod_cast hwpos.ne'
  have hane : (a : Real) ≠ 0 := by exact_mod_cast ha0
  have hcne : (c : Real) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hlogProduct :
      Real.log ((w * a * c : Nat) : Real) =
        Real.log (w : Real) + Real.log (a : Real) + Real.log (c : Real) := by
    simp only [Nat.cast_mul]
    rw [Real.log_mul (mul_ne_zero hwne hane) hcne, Real.log_mul hwne hane]
  have hlogSigma := log_sigma_le_two_log hmpos
  have hnum :
      1 + Real.log (sigma (w * a * c) : Real) <=
        1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real) +
          2 * Real.log (c : Real) := by
    calc
      1 + Real.log (sigma (w * a * c) : Real) <=
          1 + 2 * Real.log ((w * a * c : Nat) : Real) :=
        by simpa [add_comm] using add_le_add_left hlogSigma 1
      _ = 1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real) +
          2 * Real.log (c : Real) := by rw [hlogProduct]; ring
  have hweight :
      0 <= ((w : Real)⁻¹) * ((a : Real)⁻¹) * ((c : Real)⁻¹) := by
    positivity
  calc
    rawRootCharge w a c =
        (1 + Real.log (sigma (w * a * c) : Real)) *
          (((w : Real)⁻¹) * ((a : Real)⁻¹) * ((c : Real)⁻¹)) := by
      rw [rawRootCharge]
      ring
    _ <= (1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real) +
          2 * Real.log (c : Real)) *
        (((w : Real)⁻¹) * ((a : Real)⁻¹) * ((c : Real)⁻¹)) :=
      mul_le_mul_of_nonneg_right hnum hweight
    _ = rootChargeEnvelope w a choice := by
      simp only [rootChargeEnvelope, c]
      ring

/-- The finite sum of the separable envelope is exactly a linear combination
of the reciprocal and logarithmic overlap sums. -/
theorem rootChargeEnvelope_sum_eq (w a : Nat) :
    (∑ choice ∈ w.primeFactors.powerset,
        rootChargeEnvelope w a choice) =
      ((w : Real)⁻¹) * ((a : Real)⁻¹) *
        ((1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real)) *
            overlapReciprocalSum w +
          2 * overlapLogSum w) := by
  calc
    (∑ choice ∈ w.primeFactors.powerset,
        rootChargeEnvelope w a choice) =
        ((w : Real)⁻¹) * ((a : Real)⁻¹) *
          (∑ choice ∈ w.primeFactors.powerset,
            ((1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real)) *
                ((overlapChoiceValue choice : Nat) : Real)⁻¹ +
              2 * Real.log ((overlapChoiceValue choice : Nat) : Real) *
                ((overlapChoiceValue choice : Nat) : Real)⁻¹)) := by
      rw [Finset.mul_sum]
      rfl
    _ = ((w : Real)⁻¹) * ((a : Real)⁻¹) *
        (((1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real)) *
            (∑ choice ∈ w.primeFactors.powerset,
              ((overlapChoiceValue choice : Nat) : Real)⁻¹)) +
          2 * (∑ choice ∈ w.primeFactors.powerset,
            Real.log ((overlapChoiceValue choice : Nat) : Real) *
              ((overlapChoiceValue choice : Nat) : Real)⁻¹)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
    _ = ((w : Real)⁻¹) * ((a : Real)⁻¹) *
        ((1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real)) *
            overlapReciprocalSum w +
          2 * overlapLogSum w) := by
      rfl

/-- For valid outer parameters, the exact finite charge is bounded by the
sum of the separable envelopes. -/
theorem rootChargeInner_le_envelope {w a : Nat} (hw : PND w)
    (ha : Powerful a) (ha0 : a ≠ 0) :
    rootChargeInner w a <=
      ∑ choice ∈ w.primeFactors.powerset, rootChargeEnvelope w a choice := by
  rw [rootChargeInner]
  apply Finset.sum_le_sum
  intro choice hchoice
  rw [rootChargeChoice, if_pos hw, if_pos ha, if_pos ha0]
  exact rawRootCharge_le_envelope hw ha0 (Finset.mem_powerset.mp hchoice)

/-- The finite c-sum costs at most a fixed constant times the separated PND
and powerful logarithmic weights. -/
theorem rootChargeEnvelope_sum_le_twelve {w a : Nat} (hw : PND w)
    (ha : Powerful a) (ha0 : a ≠ 0) :
    (∑ choice ∈ w.primeFactors.powerset, rootChargeEnvelope w a choice) <=
      12 * weightedPND w * powerfulLogMoment 1 a := by
  have hwpos : 0 < w := hw.1.1
  have hlogW : 0 <= Real.log (w : Real) := Real.log_natCast_nonneg w
  have hlogA : 0 <= Real.log (a : Real) := Real.log_natCast_nonneg a
  have hcoefficient :
      0 <= 1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real) := by
    linarith
  have hoverlap : overlapReciprocalSum w <= 3 :=
    overlapReciprocalSum_le_three hw
  have hoverlapLog : overlapLogSum w <= 3 * Real.log (w : Real) :=
    overlapLogSum_le_three_log w hwpos hoverlap
  have houter : 0 <= ((w : Real)⁻¹) * ((a : Real)⁻¹) := by positivity
  rw [rootChargeEnvelope_sum_eq]
  calc
    ((w : Real)⁻¹) * ((a : Real)⁻¹) *
        ((1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real)) *
            overlapReciprocalSum w + 2 * overlapLogSum w) <=
      ((w : Real)⁻¹) * ((a : Real)⁻¹) *
        ((1 + 2 * Real.log (w : Real) + 2 * Real.log (a : Real)) * 3 +
          2 * (3 * Real.log (w : Real))) := by
      apply mul_le_mul_of_nonneg_left _ houter
      exact add_le_add
        (mul_le_mul_of_nonneg_left hoverlap hcoefficient)
        (mul_le_mul_of_nonneg_left hoverlapLog (by norm_num))
    _ <= ((w : Real)⁻¹) * ((a : Real)⁻¹) *
        (12 * (1 + Real.log (w : Real)) *
          (1 + Real.log (a : Real))) := by
      apply mul_le_mul_of_nonneg_left _ houter
      nlinarith [mul_nonneg hlogW hlogA]
    _ = 12 * weightedPND w * powerfulLogMoment 1 a := by
      simp only [weightedPND, if_pos hw, powerfulLogMoment, if_pos ha, pow_one,
        div_eq_mul_inv]
      ring

/-- Uniform pointwise domination of the exact finite root charge. -/
theorem rootChargeInner_le_twelve (w a : Nat) :
    rootChargeInner w a <=
      12 * weightedPND w * powerfulLogMoment 1 a := by
  by_cases hw : PND w
  · by_cases ha : Powerful a
    · by_cases ha0 : a ≠ 0
      · exact (rootChargeInner_le_envelope hw ha ha0).trans
          (rootChargeEnvelope_sum_le_twelve hw ha ha0)
      · have haeq : a = 0 := not_ne_iff.mp ha0
        subst a
        simp [rootChargeInner, rootChargeChoice, hw, powerfulLogMoment]
    · simp [rootChargeInner, rootChargeChoice, hw, ha, powerfulLogMoment]
  · simp [rootChargeInner, rootChargeChoice, hw, weightedPND]

/-- Pointwise domination on the outer product parameter space. -/
theorem rootCharge_le_twelve (parameter : Nat × Nat) :
    rootCharge parameter <=
      12 * weightedPND parameter.1 * powerfulLogMoment 1 parameter.2 :=
  rootChargeInner_le_twelve parameter.1 parameter.2

/-! ## The double-series conclusion -/

/-- Summability of the weighted PND series makes the full Section 9 root
charge summable on `Nat × Nat`. -/
theorem rootCharge_summable (hweighted : Summable weightedPND) :
    Summable rootCharge := by
  have hproduct : Summable
      (fun parameter : Nat × Nat =>
        weightedPND parameter.1 * powerfulLogMoment 1 parameter.2) :=
    hweighted.mul_of_nonneg powerfulLogMoment_one_summable
      weightedPND_nonneg (powerfulLogMoment_nonneg 1)
  have hmajorant : Summable
      (fun parameter : Nat × Nat =>
        12 * weightedPND parameter.1 * powerfulLogMoment 1 parameter.2) := by
    exact (hproduct.mul_left 12).congr fun parameter => by ring
  exact hmajorant.of_nonneg_of_le rootCharge_nonneg rootCharge_le_twelve

end

end LeanProofs.E469.Main
