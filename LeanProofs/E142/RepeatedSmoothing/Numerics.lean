import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The explicit numerical inequalities of the paper

Each theorem is the numerical fact the paper uses at the line given, about the paper's own constants
(`σ = 2^{-13}`, the thresholds `2^{-4}, 2^{-5}, 2^{-7}, 2^{-10}`, `ℓ ≥ 1024`).
-/

namespace LeanProofs.E142.RepeatedSmoothing

open Real

/-- Line 171-172, for eq. (2): dividing every circle into `⌈2π/r⌉` arcs costs at most `8/r` cells per
character, for `0 < r ≤ 1`. -/
theorem ceil_two_pi_div_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : (⌈2 * π / r⌉₊ : ℝ) ≤ 8 / r := by
  have h1 : (⌈2 * π / r⌉₊ : ℝ) < 2 * π / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * π / r ≤ 6.3 / r := by
    apply div_le_div_of_nonneg_right _ hr.le
    have := Real.pi_lt_d2
    linarith
  have h3 : (1 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
  have h4 : 6.3 / r + 1 / r = 7.3 / r := by ring
  have h5 : 7.3 / r ≤ 8 / r := div_le_div_of_nonneg_right (by norm_num) hr.le
  linarith

/-- Line 927: `2^{-1/p}(1/2-σ)(2/3) > 1/4` for `p ≥ 4`, `σ = 2^{-13}`, in the fourth-power form
`2 (1/4)^4 < ((1/2-σ)(2/3))^4` (the case `p = 4`, which is the worst). -/
theorem unbalancing_start : 2 * ((1 : ℝ) / 4) ^ 4 < ((1 / 2 - (2 : ℝ)⁻¹ ^ 13) * (2 / 3)) ^ 4 := by
  norm_num

/-- Line 931-934: `(6/4)^{1/6} > 1 + 2^{-4}`, in the form `(1 + 2^{-4})^6 < 6/4`. -/
theorem six_fourths_root : (1 + (2 : ℝ)⁻¹ ^ 4) ^ 6 < 6 / 4 := by norm_num

/-- Line 934-935: `(1 + 2^{-4}) - σ ≥ 1 + 2^{-5}` with `σ = 2^{-13}`. -/
theorem moment_norm_margin : 1 + (2 : ℝ)⁻¹ ^ 5 ≤ 1 + (2 : ℝ)⁻¹ ^ 4 - (2 : ℝ)⁻¹ ^ 13 := by norm_num

/-- Line 944: `4 (1 - 2^{-7})^{1024} < 2^{-7}`. -/
theorem bad_pairs_small : 4 * (1 - (2 : ℝ)⁻¹ ^ 7) ^ 1024 < (2 : ℝ)⁻¹ ^ 7 := by
  have h0 : (1 - (2 : ℝ)⁻¹ ^ 7) = 127 / 128 := by norm_num
  have h1 : ((127 : ℝ) / 128) ^ 128 ≤ 37 / 100 := by norm_num
  have h2 : ((127 : ℝ) / 128) ^ 1024 = (((127 : ℝ) / 128) ^ 128) ^ 8 := by rw [← pow_mul]
  have h3 : (((127 : ℝ) / 128) ^ 128) ^ 8 ≤ ((37 : ℝ) / 100) ^ 8 :=
    pow_le_pow_left₀ (by positivity) h1 8
  have h4 : 4 * ((37 : ℝ) / 100) ^ 8 < (2 : ℝ)⁻¹ ^ 7 := by norm_num
  rw [h0, h2]
  linarith

/-- Line 948: `(1 - 2^{-7})^2 (1 + 2^{-5}) > 1 + 2^{-7}`. -/
theorem energy_start : 1 + (2 : ℝ)⁻¹ ^ 7 < (1 - (2 : ℝ)⁻¹ ^ 7) ^ 2 * (1 + (2 : ℝ)⁻¹ ^ 5) := by norm_num

/-- Line 670: `a_J = v_*/4 > 2^{-10}` where `v_* = log(1 + 2^{-7})`. -/
theorem cap_floor : (2 : ℝ)⁻¹ ^ 10 < Real.log (1 + (2 : ℝ)⁻¹ ^ 7) / 4 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + (2 : ℝ)⁻¹ ^ 7) (by norm_num)
  have h2 : (1 : ℝ) - (1 + (2 : ℝ)⁻¹ ^ 7)⁻¹ = 1 / 129 := by norm_num
  rw [h2] at h
  have : (2 : ℝ)⁻¹ ^ 10 < 1 / 129 / 4 := by norm_num
  linarith

/-- Line 958: `R + log(1 - 2^{-11}) ≥ R/3` for `R ≥ 2^{-10}` (`1 - 4σ = 1 - 2^{-11}`). -/
theorem gain_after_loss {R : ℝ} (hR : (2 : ℝ)⁻¹ ^ 10 ≤ R) :
    R / 3 ≤ R + Real.log (1 - (2 : ℝ)⁻¹ ^ 11) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 - (2 : ℝ)⁻¹ ^ 11) (by norm_num)
  have h2 : (1 : ℝ) - (1 - (2 : ℝ)⁻¹ ^ 11)⁻¹ = -(1 / 2047) := by norm_num
  rw [h2] at h
  have h3 : (2 : ℝ)⁻¹ ^ 10 = 1 / 1024 := by norm_num
  rw [h3] at hR
  linarith

/-- Line 877: if two numbers are below `1 + 2σ` and their sum is at least `2 - 2σ`, each is at least
`1 - 4σ`. -/
theorem two_scale_lower {σ u v : ℝ} (hu : u < 1 + 2 * σ) (hv : v < 1 + 2 * σ)
    (huv : 2 - 2 * σ ≤ u + v) : 1 - 4 * σ < u ∧ 1 - 4 * σ < v := by
  constructor <;> linarith

end LeanProofs.E142.RepeatedSmoothing
