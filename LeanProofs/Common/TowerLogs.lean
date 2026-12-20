import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithm enclosures to about twenty digits (shared by the torus-tower papers)

Kernel-checked rational enclosures of `log 2` and of `log(1/μ)` for the rates `μ` of the five torus-tower
papers of erdos-142. Method: the Taylor sum of `-log(1 - x)` with the geometric remainder
(`Real.abs_log_sub_add_sum_range_le`), applied to

* `A = log(16/15)`, `B = log(25/24)`, `C = log(81/80)` (17, 15, 11 terms), with
  `log 2 = 7A + 5B + 3C` and `log(216/125) = 6A + 3B + 3C`;
* `log(216 μ / 125) = -log(1 - x)`, `x = 1 - 125/(216 μ)` (8 terms; `x ≈ 0.00313`), and
  `log(1/μ) = log(216/125) - log(216 μ/125)`.

Each enclosure has width below `10⁻²⁰`. Nothing here is specific to one paper.
-/

namespace LeanProofs

theorem log_sixteen_fifteenths_bounds :
    (0.064538521137571171672685 : ℝ) < Real.log (16 / 15) ∧
      Real.log (16 / 15) < 0.064538521137571171673138 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 16) (by norm_num [abs_of_pos]) 17
  have e : Real.log (1 - 1 / 16) = - Real.log (16 / 15) := by
    rw [show (1 : ℝ) - 1 / 16 = (16 / 15)⁻¹ by norm_num, Real.log_inv]
  rw [e] at h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem log_twentyfive_twentyfourths_bounds :
    (0.040821994520255129554529 : ℝ) < Real.log (25 / 24) ∧
      Real.log (25 / 24) < 0.040821994520255129554620 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 25) (by norm_num [abs_of_pos]) 15
  have e : Real.log (1 - 1 / 25) = - Real.log (25 / 24) := by
    rw [show (1 : ℝ) - 1 / 25 = (25 / 24)⁻¹ by norm_num, Real.log_inv]
  rw [e] at h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem log_eightyone_eightieths_bounds :
    (0.012422519998557153311279 : ℝ) < Real.log (81 / 80) ∧
      Real.log (81 / 80) < 0.012422519998557153311305 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 81) (by norm_num [abs_of_pos]) 11
  have e : Real.log (1 - 1 / 81) = - Real.log (81 / 80) := by
    rw [show (1 : ℝ) - 1 / 81 = (81 / 80)⁻¹ by norm_num, Real.log_inv]
  rw [e] at h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem log_two_eq_ABC :
    Real.log 2 = 7 * Real.log (16 / 15) + 5 * Real.log (25 / 24) + 3 * Real.log (81 / 80) := by
  calc Real.log 2 = Real.log ((16 / 15) ^ 7 * (25 / 24) ^ 5 * (81 / 80) ^ 3) := by norm_num
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring

theorem log_216_125_eq_ABC :
    Real.log (216 / 125) = 6 * Real.log (16 / 15) + 3 * Real.log (25 / 24) + 3 * Real.log (81 / 80) := by
  calc Real.log (216 / 125) = Real.log ((16 / 15) ^ 6 * (25 / 24) ^ 3 * (81 / 80) ^ 3) := by norm_num
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring

/-- `log 2` to 21 digits. -/
theorem log_two_bounds :
    (0.693147180559945309415277 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.693147180559945309418981 := by
  obtain ⟨a1, a2⟩ := log_sixteen_fifteenths_bounds
  obtain ⟨b1, b2⟩ := log_twentyfive_twentyfourths_bounds
  obtain ⟨c1, c2⟩ := log_eightyone_eightieths_bounds
  rw [log_two_eq_ABC]
  constructor <;> linarith

/-- `log(216/125)` to 21 digits. -/
theorem log_216_125_bounds :
    (0.546964670381863878633534 : ℝ) < Real.log (216 / 125) ∧
      Real.log (216 / 125) < 0.546964670381863878636603 := by
  obtain ⟨a1, a2⟩ := log_sixteen_fifteenths_bounds
  obtain ⟨b1, b2⟩ := log_twentyfive_twentyfourths_bounds
  obtain ⟨c1, c2⟩ := log_eightyone_eightieths_bounds
  rw [log_216_125_eq_ABC]
  constructor <;> linarith

/-- `log(1/μ) = log(216/125) + log(1 - x)` with `x = 1 - 125/(216 μ)`. -/
theorem log_inv_eq_of_rate {μ : ℝ} (hμ : 0 < μ) :
    Real.log (1 / μ) = Real.log (216 / 125) + Real.log (1 - (1 - 125 / (216 * μ))) := by
  rw [sub_sub_cancel, ← Real.log_mul (by norm_num) (by positivity)]
  congr 1
  field_simp

end LeanProofs
