-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PrimeEstimateRealization.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PrimeFunctions

/-!
# Realizing the prime-estimate interface

This module fixes the real-frontier functions in `PrimeEstimatePackage` to be
the natural-floor extensions of the concrete finite prime product and sum.
The remaining analytic hypotheses are therefore inequalities about those
specific functions, not about unrelated arbitrary functions.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-! ## Fixed real-frontier prime functions -/

/-- The natural frontier selected by a real number. Negative inputs map to
zero through the natural-floor convention. -/
def naturalPrimeFrontier (x : ℝ) : ℕ :=
  ⌊x⌋₊

/-- The finite prime product extended to real frontiers by natural floor. -/
def realFrontierPrimeC (x : ℝ) : ℝ :=
  finitePrimeC (naturalPrimeFrontier x)

/-- The finite prime logarithmic sum extended to real frontiers by natural
floor. -/
def realFrontierPrimeS (x : ℝ) : ℝ :=
  finitePrimeS (naturalPrimeFrontier x)

/-- Natural floor returns a natural number at its real cast. -/
@[simp]
theorem naturalPrimeFrontier_natCast (x : ℕ) :
    naturalPrimeFrontier (x : ℝ) = x := by
  simp [naturalPrimeFrontier]

/-- The real product agrees with the finite product at every natural
frontier. -/
@[simp]
theorem realFrontierPrimeC_natCast (x : ℕ) :
    realFrontierPrimeC (x : ℝ) = finitePrimeC x := by
  simp [realFrontierPrimeC]

/-- The real sum agrees with the finite sum at every natural frontier. -/
@[simp]
theorem realFrontierPrimeS_natCast (x : ℕ) :
    realFrontierPrimeS (x : ℝ) = finitePrimeS x := by
  simp [realFrontierPrimeS]

/-- Each factor in the finite prime product is nonnegative. -/
theorem finitePrimeFactor_nonneg (p : ℕ) :
    0 ≤ finitePrimeFactor p := by
  simp only [finitePrimeFactor]
  positivity

/-- The concrete finite prime product is nonnegative. -/
theorem finitePrimeC_nonneg (x : ℕ) : 0 ≤ finitePrimeC x := by
  exact Finset.prod_nonneg fun p _ => finitePrimeFactor_nonneg p

/-- The fixed real-frontier prime product is nonnegative. -/
theorem realFrontierPrimeC_nonneg (x : ℝ) :
    0 ≤ realFrontierPrimeC x :=
  finitePrimeC_nonneg (naturalPrimeFrontier x)

/-! ## Analytic inputs for the fixed functions -/

/-- The external analytic estimates, stated only for the fixed floor-extended
prime functions. No function-valued `C` or `S` field occurs here. -/
structure ConcretePrimeAnalyticInputs where
  cLower : ℝ
  cUpper : ℝ
  H : ℝ
  M3 : ℝ
  tailConstant : ℝ → ℝ
  cLower_pos : 0 < cLower
  cUpper_nonneg : 0 ≤ cUpper
  H_nonneg : 0 ≤ H
  M3_nonneg : 0 ≤ M3
  tailConstant_nonneg : ∀ a, 0 ≤ tailConstant a
  C_lower : ∀ x, 3 / 2 ≤ x →
    cLower / Real.log (2 * x) ≤ realFrontierPrimeC x
  C_upper : ∀ x, 3 / 2 ≤ x →
    realFrontierPrimeC x ≤ cUpper / Real.log (2 * x)
  S_error : ∀ x, 3 / 2 ≤ x →
    |Real.log x - realFrontierPrimeS x| ≤ H
  short_prime_mass : ∀ x : ℕ, 2 ≤ x →
    (∑ p ∈ (Nat.primesBelow (3 * x + 1)).filter (x < ·),
      ((p : ℝ)⁻¹)) ≤ M3 / Real.log (2 * x)
  prime_tail_bound : ∀ a x u : ℝ, 0 < a → 0 < x → 1 ≤ u → 2 ≤ u * x →
    (∑' p : ℕ, if Nat.Prime p ∧ u * x < p then
      Real.exp (-a * p / x) / p else 0) ≤
      tailConstant a * Real.exp (-a * u) / Real.log (2 * u * x)

namespace ConcretePrimeAnalyticInputs

/-- Construct the prime-estimate package with its functions fixed to the
natural-floor finite functions. -/
def toPrimeEstimatePackage
    (inputs : ConcretePrimeAnalyticInputs) : PrimeEstimatePackage where
  C := realFrontierPrimeC
  S := realFrontierPrimeS
  cLower := inputs.cLower
  cUpper := inputs.cUpper
  H := inputs.H
  M3 := inputs.M3
  tailConstant := inputs.tailConstant
  cLower_pos := inputs.cLower_pos
  cUpper_nonneg := inputs.cUpper_nonneg
  H_nonneg := inputs.H_nonneg
  M3_nonneg := inputs.M3_nonneg
  tailConstant_nonneg := inputs.tailConstant_nonneg
  C_nonneg := realFrontierPrimeC_nonneg
  C_lower := inputs.C_lower
  C_upper := inputs.C_upper
  S_error := inputs.S_error
  short_prime_mass := inputs.short_prime_mass
  prime_tail_bound := inputs.prime_tail_bound

/-- The constructed package agrees with the concrete finite functions at
every natural frontier. -/
theorem toPrimeEstimatePackage_matches
    (inputs : ConcretePrimeAnalyticInputs) :
    inputs.toPrimeEstimatePackage.MatchesFinitePrimeFunctions := by
  intro x
  exact ⟨realFrontierPrimeC_natCast x, realFrontierPrimeS_natCast x⟩

end ConcretePrimeAnalyticInputs

/-- A prime-estimate package bundled with the finite-function agreement needed
by the telescoping modules. -/
structure MatchedPrimeEstimatePackage where
  estimate : PrimeEstimatePackage
  agreement : estimate.MatchesFinitePrimeFunctions

/-- Construct the package and its agreement certificate together. -/
def ConcretePrimeAnalyticInputs.realization
    (inputs : ConcretePrimeAnalyticInputs) : MatchedPrimeEstimatePackage where
  estimate := inputs.toPrimeEstimatePackage
  agreement := inputs.toPrimeEstimatePackage_matches

end

end LeanProofs.E469.Main
