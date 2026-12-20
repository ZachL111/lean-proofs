-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ShortPrimeMass.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PrimeEstimateRealization
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An explicit short-interval prime reciprocal bound

This module discharges the `short_prime_mass` field of
`ConcretePrimeAnalyticInputs`. The proof uses the explicit Chebyshev upper
bound for the prime-counting function and elementary logarithm estimates.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators Nat.Prime

/-- A universal constant for the prime reciprocal mass on `(x, 3x]`. -/
def shortPrimeMassConstant : Real := 24

/-- The explicit short-prime constant is nonnegative. -/
theorem shortPrimeMassConstant_nonneg : 0 <= shortPrimeMassConstant := by
  norm_num [shortPrimeMassConstant]

/-- The logarithm in the short-prime estimate is positive for `x >= 2`. -/
private theorem shortPrimeLog_pos (x : Nat) (hx : 2 <= x) :
    0 < Real.log (2 * (x : Real)) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < 2 * x by omega)

/-- The logarithm at `2x` is at most twice the logarithm at `sqrt (3x)`. -/
private theorem shortPrimeLog_le_two_logSqrt (x : Nat) (hx : 2 <= x) :
    Real.log (2 * (x : Real)) <=
      2 * Real.log (Real.sqrt (3 * (x : Real))) := by
  have hxR : 0 <= (x : Real) := by positivity
  have htwo_pos : 0 < 2 * (x : Real) := by positivity
  have hthree_pos : 0 < 3 * (x : Real) := by positivity
  have hlog : Real.log (2 * (x : Real)) <=
      Real.log (3 * (x : Real)) := by
    exact Real.log_le_log htwo_pos (by nlinarith)
  rw [Real.log_sqrt hthree_pos.le]
  linarith

/-- The square-root error in Chebyshev's estimate has the required
`1 / log (2x)` scale. -/
private theorem sqrt_error_scaled (x : Nat) (hx : 2 <= x) :
    Real.sqrt (3 * (x : Real)) * (x : Real)⁻¹ *
        Real.log (2 * (x : Real)) <= 6 := by
  have hxR_pos : 0 < (x : Real) := by positivity
  have hsqrt_nonneg : 0 <= Real.sqrt (3 * (x : Real)) := Real.sqrt_nonneg _
  have hlog_rpow :
      Real.log (2 * (x : Real)) <= 2 * Real.sqrt (2 * (x : Real)) := by
    have hnonneg : 0 <= 2 * (x : Real) := by positivity
    simpa [Real.sqrt_eq_rpow, mul_comm] using
      (Real.log_le_rpow_div hnonneg (show (0 : Real) < 1 / 2 by norm_num))
  have hsqrt_mono :
      Real.sqrt (2 * (x : Real)) <= Real.sqrt (3 * (x : Real)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hlog_sqrt :
      Real.log (2 * (x : Real)) <=
        2 * Real.sqrt (3 * (x : Real)) :=
    hlog_rpow.trans (mul_le_mul_of_nonneg_left hsqrt_mono (by norm_num))
  calc
    Real.sqrt (3 * (x : Real)) * (x : Real)⁻¹ *
          Real.log (2 * (x : Real))
        <= Real.sqrt (3 * (x : Real)) * (x : Real)⁻¹ *
          (2 * Real.sqrt (3 * (x : Real))) := by
            exact mul_le_mul_of_nonneg_left hlog_sqrt
              (mul_nonneg hsqrt_nonneg (inv_nonneg.mpr hxR_pos.le))
    _ = 6 := by
      field_simp
      nlinarith [Real.mul_self_sqrt
        (show 0 <= 3 * (x : Real) by positivity)]

/-- Chebyshev's explicit upper bound, after division by `x`, is bounded by
`24 / log (2x)`. -/
private theorem primeCounting_scaled (x : Nat) (hx : 2 <= x) :
    ((Nat.primeCounting (3 * x) : Real) * (x : Real)⁻¹) <=
      shortPrimeMassConstant / Real.log (2 * (x : Real)) := by
  let X : Real := x
  let L : Real := Real.log (2 * X)
  let T : Real := Real.log (Real.sqrt (3 * X))
  have hX_pos : 0 < X := by
    dsimp [X]
    positivity
  have hL_pos : 0 < L := by
    simpa [X, L] using shortPrimeLog_pos x hx
  have hT_pos : 0 < T := by
    dsimp [X, T]
    apply Real.log_pos
    rw [show (1 : Real) = Real.sqrt 1 by norm_num]
    apply Real.sqrt_lt_sqrt (by norm_num)
    exact_mod_cast (show 1 < 3 * x by omega)
  have hL_twoT : L <= 2 * T := by
    simpa [X, L, T] using shortPrimeLog_le_two_logSqrt x hx
  have hlog4_nonneg : 0 <= Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog4_le : Real.log 4 <= 3 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 4)).trans_eq
      (by norm_num)
  have hratio : L / T <= 2 := by
    exact (div_le_iff₀ hT_pos).2 (by simpa [mul_comm] using hL_twoT)
  have hfirst :
      (Real.log 4 * (3 * X) / T) * X⁻¹ * L <= 18 := by
    have heq :
        (Real.log 4 * (3 * X) / T) * X⁻¹ * L =
          3 * Real.log 4 * (L / T) := by
      field_simp [hT_pos.ne', hX_pos.ne']
    rw [heq]
    have hratio_nonneg : 0 <= L / T := div_nonneg hL_pos.le hT_pos.le
    calc
      3 * Real.log 4 * (L / T) <= 3 * 3 * (L / T) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog4_le (by norm_num)) hratio_nonneg
      _ <= 3 * 3 * 2 := by
        exact mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = 18 := by norm_num
  have hsqrt : Real.sqrt (3 * X) * X⁻¹ * L <= 6 := by
    simpa [X, L] using sqrt_error_scaled x hx
  have hscaled :
      (Real.log 4 * (3 * X) / T + Real.sqrt (3 * X)) * X⁻¹ * L <= 24 := by
    calc
      (Real.log 4 * (3 * X) / T + Real.sqrt (3 * X)) * X⁻¹ * L =
          (Real.log 4 * (3 * X) / T) * X⁻¹ * L +
            Real.sqrt (3 * X) * X⁻¹ * L := by ring
      _ <= 18 + 6 := add_le_add hfirst hsqrt
      _ = 24 := by norm_num
  have hcheb :
      (Nat.primeCounting (3 * x) : Real) <=
        Real.log 4 * (3 * X) / T + Real.sqrt (3 * X) := by
    have hy : (1 : Real) < ((3 * x : Nat) : Real) := by
      exact_mod_cast (show 1 < 3 * x by omega)
    have hcheb_nat :=
      Chebyshev.pi_le_log4_mul_div (x := ((3 * x : Nat) : Real)) hy
    rw [Nat.floor_natCast] at hcheb_nat
    simpa [X, T, Nat.cast_mul] using hcheb_nat
  have hdivided :
      (Nat.primeCounting (3 * x) : Real) * X⁻¹ <=
        (Real.log 4 * (3 * X) / T + Real.sqrt (3 * X)) * X⁻¹ := by
    exact mul_le_mul_of_nonneg_right hcheb (inv_nonneg.mpr hX_pos.le)
  rw [shortPrimeMassConstant]
  apply hdivided.trans
  exact (le_div_iff₀ hL_pos).2 (by simpa [mul_assoc] using hscaled)

/-- Explicit realization of the finite short-prime reciprocal estimate used
by `ConcretePrimeAnalyticInputs`. -/
theorem short_prime_mass_le_constant (x : Nat) (hx : 2 <= x) :
    (∑ p ∈ (Nat.primesBelow (3 * x + 1)).filter (x < ·),
      ((p : Real)⁻¹)) <=
        shortPrimeMassConstant / Real.log (2 * (x : Real)) := by
  let s := (Nat.primesBelow (3 * x + 1)).filter (x < ·)
  have hxR_pos : 0 < (x : Real) := by positivity
  have hterm : forall p, p ∈ s -> ((p : Real)⁻¹) <= (x : Real)⁻¹ := by
    intro p hp
    have hxp : x < p := by
      change p ∈ (Nat.primesBelow (3 * x + 1)).filter (x < ·) at hp
      exact (Finset.mem_filter.mp hp).2
    have hpR_pos : (0 : Real) < p := by
      exact_mod_cast (show 0 < p by omega)
    exact (inv_le_inv₀ hpR_pos hxR_pos).2
      (by exact_mod_cast hxp.le)
  have hsum_card :
      (∑ p ∈ s, ((p : Real)⁻¹)) <= (s.card : Real) * (x : Real)⁻¹ := by
    calc
      (∑ p ∈ s, ((p : Real)⁻¹)) <= ∑ _p ∈ s, (x : Real)⁻¹ := by
        exact Finset.sum_le_sum fun p hp => hterm p hp
      _ = (s.card : Real) * (x : Real)⁻¹ := by simp
  have hcard : s.card <= Nat.primeCounting (3 * x) := by
    calc
      s.card <= (Nat.primesBelow (3 * x + 1)).card := by
        exact Finset.card_filter_le _ _
      _ = Nat.primeCounting (3 * x) := by
        simp [Nat.primeCounting, Nat.primesBelow_card_eq_primeCounting']
  have hsum_count :
      (∑ p ∈ s, ((p : Real)⁻¹)) <=
        (Nat.primeCounting (3 * x) : Real) * (x : Real)⁻¹ := by
    apply hsum_card.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (inv_nonneg.mpr hxR_pos.le)
  simpa only [s] using hsum_count.trans (primeCounting_scaled x hx)

/-- The short-prime field can be filled with the explicit constant `24`. -/
theorem short_prime_mass_input : forall x : Nat, 2 <= x ->
    (∑ p ∈ (Nat.primesBelow (3 * x + 1)).filter (x < ·),
      ((p : Real)⁻¹)) <=
        (24 : Real) / Real.log (2 * (x : Real)) := by
  intro x hx
  simpa [shortPrimeMassConstant] using short_prime_mass_le_constant x hx

/-! ## Reduced concrete analytic interface -/

/-- The genuinely remaining analytic inputs after the short-prime estimate is
proved. This record contains only the product, logarithmic-sum, and damped-tail
data that still have to be constructed. -/
structure ShortPrimeReducedAnalyticInputs where
  cLower : Real
  cUpper : Real
  H : Real
  tailConstant : Real -> Real
  cLower_pos : 0 < cLower
  cUpper_nonneg : 0 <= cUpper
  H_nonneg : 0 <= H
  tailConstant_nonneg : forall a, 0 <= tailConstant a
  C_lower : forall x, 3 / 2 <= x ->
    cLower / Real.log (2 * x) <= realFrontierPrimeC x
  C_upper : forall x, 3 / 2 <= x ->
    realFrontierPrimeC x <= cUpper / Real.log (2 * x)
  S_error : forall x, 3 / 2 <= x ->
    |Real.log x - realFrontierPrimeS x| <= H
  prime_tail_bound : forall a x u : Real,
    0 < a -> 0 < x -> 1 <= u -> 2 <= u * x ->
      (∑' p : Nat, if Nat.Prime p ∧ u * x < p then
        Real.exp (-a * p / x) / p else 0) <=
        tailConstant a * Real.exp (-a * u) / Real.log (2 * u * x)

namespace ShortPrimeReducedAnalyticInputs

/-- Fill the original concrete interface using the proved constant `M3 = 24`
and its short-prime estimate. -/
def toConcretePrimeAnalyticInputs
    (inputs : ShortPrimeReducedAnalyticInputs) :
    ConcretePrimeAnalyticInputs where
  cLower := inputs.cLower
  cUpper := inputs.cUpper
  H := inputs.H
  M3 := shortPrimeMassConstant
  tailConstant := inputs.tailConstant
  cLower_pos := inputs.cLower_pos
  cUpper_nonneg := inputs.cUpper_nonneg
  H_nonneg := inputs.H_nonneg
  M3_nonneg := shortPrimeMassConstant_nonneg
  tailConstant_nonneg := inputs.tailConstant_nonneg
  C_lower := inputs.C_lower
  C_upper := inputs.C_upper
  S_error := inputs.S_error
  short_prime_mass := short_prime_mass_le_constant
  prime_tail_bound := inputs.prime_tail_bound

/-- The prime-estimate package generated from the reduced analytic inputs. -/
def toPrimeEstimatePackage
    (inputs : ShortPrimeReducedAnalyticInputs) : PrimeEstimatePackage :=
  inputs.toConcretePrimeAnalyticInputs.toPrimeEstimatePackage

/-- The reduced package still agrees exactly with the finite prime functions
at every natural frontier. -/
theorem toPrimeEstimatePackage_matches
    (inputs : ShortPrimeReducedAnalyticInputs) :
    inputs.toPrimeEstimatePackage.MatchesFinitePrimeFunctions := by
  exact inputs.toConcretePrimeAnalyticInputs.toPrimeEstimatePackage_matches

/-- Bundle the package generated from the reduced inputs with its finite
function agreement certificate. -/
def realization (inputs : ShortPrimeReducedAnalyticInputs) :
    MatchedPrimeEstimatePackage :=
  inputs.toConcretePrimeAnalyticInputs.realization

/-- The bundled reduced realization exposes its finite-function agreement. -/
theorem realization_matches (inputs : ShortPrimeReducedAnalyticInputs) :
    inputs.realization.estimate.MatchesFinitePrimeFunctions :=
  inputs.realization.agreement

end ShortPrimeReducedAnalyticInputs

end

end LeanProofs.E469.Main
