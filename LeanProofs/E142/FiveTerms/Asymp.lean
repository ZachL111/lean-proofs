import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorial.Basic

/-!
# five-terms, proof of Theorem 1: the parameters and the real estimates

With `L = lg N`, `a = lg(3/2)` and `T = 2 (aL)^{1/3}` (so `T³ = 8aL`, the paper's `T = (8aL)^{1/3}`), the paper
takes `d = ⌈T/a⌉` and `q` the largest odd integer at most `x = N^{1/d} = 2^{L/d}`. Here every "for large `N`"
of the paper is made explicit as `T ≥ 400`:
- `T ≤ d ≤ 4T`, `a d ≤ T + 1`;
- `d² + 2 ≤ x`, so `q ≥ d²`; `q ≤ x`, `q^d ≥ N/2`;
- for `M = d q² + 1` and `B = lg M`: `T²/32 ≤ B ≤ (T/2 + 1)²` (this is where the paper uses
  `lg d = o(√(L/d))`);
- `2t + 2B/t ≤ 4√B + 2` for `t = ⌈√B⌉`.
-/

namespace LeanProofs.E142.FiveTerms

/-- `y²/5 ≤ 2^y` for `y ≥ 0` (from `exp z ≥ z²/2`). -/
theorem sq_div_five_le_two_rpow {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 5 ≤ (2 : ℝ) ^ y := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h := Real.pow_div_factorial_le_exp (Real.log 2 * y) (show 0 ≤ Real.log 2 * y by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity) 2
  have hl := Real.log_two_gt_d9
  have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2] at h
  have : y ^ 2 / 5 ≤ (Real.log 2 * y) ^ 2 / 2 := by
    rw [mul_pow]
    have : (0.6931471803 : ℝ) ^ 2 ≤ Real.log 2 ^ 2 := pow_le_pow_left₀ (by norm_num) hl.le 2
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  linarith

/-- `1/2 < lg(3/2) < 1`. -/
theorem a_bounds : 1 / 2 < Real.logb 2 (3 / 2) ∧ Real.logb 2 (3 / 2) < 1 := by
  constructor
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

/-- `(2/3)^d = 2^{-a d}` with `a = lg(3/2)`. -/
theorem two_thirds_pow (d : ℕ) : (2 / 3 : ℝ) ^ d = (2 : ℝ) ^ (-(Real.logb 2 (3 / 2) * d)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast, ← inv_pow]
  norm_num

/-- `d^{-3/2} = 1/(d √d)`. -/
theorem rpow_neg_three_halves {d : ℝ} (hd : 0 < d) : d ^ (-(3 / 2 : ℝ)) = 1 / (d * Real.sqrt d) := by
  rw [Real.rpow_neg hd.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd, Real.rpow_one,
    ← Real.sqrt_eq_rpow, one_div]

/-- `2t + 2B/t ≤ 4√B + 2` when `√B ≤ t < √B + 1` and `t ≥ 1`. -/
theorem two_t_add_le {B t : ℝ} (hB : 0 ≤ B) (h1 : Real.sqrt B ≤ t) (h2 : t < Real.sqrt B + 1)
    (ht : 1 ≤ t) : 2 * t + 2 * B / t ≤ 4 * Real.sqrt B + 2 := by
  have hs := Real.sq_sqrt hB
  have ht0 : 0 < t := by linarith
  rw [← sub_nonneg]
  have e : 4 * Real.sqrt B + 2 - (2 * t + 2 * B / t) = (2 * t - 2 * (t - Real.sqrt B) ^ 2) / t := by
    field_simp; nlinarith [hs]
  rw [e]
  apply div_nonneg _ ht0.le
  have : (t - Real.sqrt B) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ t - Real.sqrt B := by linarith
    nlinarith
  nlinarith

end LeanProofs.E142.FiveTerms
