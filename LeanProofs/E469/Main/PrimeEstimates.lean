-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PrimeEstimates.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Prime-estimate interface

The manuscript uses Mertens bounds, a short-interval reciprocal-prime bound,
and an exponentially damped prime-tail bound. They are collected here as an
explicit theorem parameter. No external estimate is introduced as an unproved
declaration.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The exact analytic inputs used by the candidate and forced potentials. -/
structure PrimeEstimatePackage where
  C : ℝ → ℝ
  S : ℝ → ℝ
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
  C_nonneg : ∀ x, 0 ≤ C x
  C_lower : ∀ x, 3 / 2 ≤ x → cLower / Real.log (2 * x) ≤ C x
  C_upper : ∀ x, 3 / 2 ≤ x → C x ≤ cUpper / Real.log (2 * x)
  S_error : ∀ x, 3 / 2 ≤ x → |Real.log x - S x| ≤ H
  short_prime_mass : ∀ x : ℕ, 2 ≤ x →
    (∑ p ∈ (Nat.primesBelow (3 * x + 1)).filter (x < ·), ((p : ℝ)⁻¹)) ≤
      M3 / Real.log (2 * x)
  prime_tail_bound : ∀ a x u : ℝ, 0 < a → 0 < x → 1 ≤ u → 2 ≤ u * x →
    (∑' p : ℕ, if Nat.Prime p ∧ u * x < p then
      Real.exp (-a * p / x) / p else 0) ≤
      tailConstant a * Real.exp (-a * u) / Real.log (2 * u * x)

/-- The manuscript's `b(x) = log x + K - S(x)`. -/
def candidateB (pkg : PrimeEstimatePackage) (K x : ℝ) : ℝ :=
  Real.log x + K - pkg.S x

/-- The manuscript's `R(x) = K - S(x)`. -/
def candidateR (pkg : PrimeEstimatePackage) (K x : ℝ) : ℝ := K - pkg.S x

/-- Bounds (4.2) follow directly from the packaged Mertens error. -/
theorem candidateB_bounds (pkg : PrimeEstimatePackage) {K x : ℝ}
    (hx : 3 / 2 ≤ x) :
    K - pkg.H ≤ candidateB pkg K x ∧ candidateB pkg K x ≤ K + pkg.H := by
  have h := pkg.S_error x hx
  constructor <;> simp only [candidateB] <;> linarith [le_abs_self (Real.log x - pkg.S x),
    neg_le_abs (Real.log x - pkg.S x)]

end

end LeanProofs.E469.Main
