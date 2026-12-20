import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Torus towers: elementary real estimates for the asymptotic step of the transfer

* `exists_odd_between`: for `x ≥ 1` the odd integer `Q = 2⌊(x+1)/2⌋ + 1` has `x < Q ≤ x + 2`, `Q ≥ 3`.
* `log_le_two_sqrt`: `log y ≤ 2 √y` for `y > 0`.
* `sqrt_two_div_mul`: `α √(2/α) = √(2α)` and `2/√(2/α) = √(2α)`, `√(8α) = 2√(2α)`.
-/

namespace LeanProofs

theorem exists_odd_between {x : ℝ} (hx : 1 ≤ x) :
    ∃ Q : ℕ, Odd Q ∧ 3 ≤ Q ∧ x < Q ∧ (Q : ℝ) ≤ x + 2 := by
  set k := ⌊(x + 1) / 2⌋₊
  have hk0 : 0 ≤ (x + 1) / 2 := by linarith
  have h1 := Nat.floor_le hk0
  have h2 := Nat.lt_floor_add_one ((x + 1) / 2)
  have hk1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
  refine ⟨2 * k + 1, ⟨k, rfl⟩, by omega, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have e : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← Real.log_rpow hs, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt hy.le]
  rw [e]
  have := Real.log_le_sub_one_of_pos hs
  linarith

theorem alpha_mul_sqrt_two_div {α : ℝ} (hα : 0 < α) : α * Real.sqrt (2 / α) = Real.sqrt (2 * α) := by
  have e : Real.sqrt (2 * α) = Real.sqrt (α ^ 2 * (2 / α)) := by congr 1; field_simp
  rw [e, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]

theorem two_div_sqrt_two_div {α : ℝ} (hα : 0 < α) : 2 / Real.sqrt (2 / α) = Real.sqrt (2 * α) := by
  have hs : 0 < Real.sqrt (2 / α) := Real.sqrt_pos.2 (by positivity)
  rw [div_eq_iff hs.ne', ← Real.sqrt_mul (by positivity)]
  rw [show 2 * α * (2 / α) = 2 ^ 2 by field_simp, Real.sqrt_sq (by norm_num)]

theorem sqrt_eight_mul (α : ℝ) : Real.sqrt (8 * α) = 2 * Real.sqrt (2 * α) := by
  rw [show 8 * α = 2 ^ 2 * (2 * α) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

end LeanProofs
