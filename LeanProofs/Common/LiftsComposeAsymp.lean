import LeanProofs.Common.LiftsCompose
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Composition of steps (periodic-lifts, Proposition 3): the asymptotic part

`compose_asymp`: with `a_j = lg(1/ρ_j)`, `T = (2^{n-1} γ L ∏ a_j)^{1/n}` and `d_j = ⌈T/a_j⌉` (the paper's choice),
the size conditions of `compose_det` hold for large `N`, and the exponent is at most `(C + ε) L^{1/n}` with
`C = n (2^{n-1} γ ∏ a_j)^{1/n}`.
-/

namespace LeanProofs

open Finset Filter

/-- `β lg(c T² + c') ≤ T` for all large `T` (`c ≥ 0`, `c' ≥ 1`). -/
theorem eventually_mul_logb_le (β c c' : ℝ) (hc : 0 ≤ c) (hc' : 1 ≤ c') :
    ∀ᶠ T : ℝ in atTop, β * Real.logb 2 (c * T ^ 2 + c') ≤ T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := c + c'
  have hK : 1 ≤ K := by simp only [K]; linarith
  set δ := Real.log 2 / (4 * (|β| + 1))
  have hδ : 0 < δ := by positivity
  have h1 := Real.isLittleO_log_id_atTop.bound hδ
  have h2 := eventually_ge_atTop (max 1 (2 * |β| * Real.logb 2 K + 1))
  filter_upwards [h1, h2] with T hT hT2
  have hT1 : 1 ≤ T := le_of_max_le_left hT2
  have hT0 : 0 < T := by linarith
  have hx1 : 1 ≤ c * T ^ 2 + c' := by have := mul_nonneg hc (sq_nonneg T); linarith
  have hxK : c * T ^ 2 + c' ≤ K * T ^ 2 := by
    have hT2' : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hT2' (by linarith : (0 : ℝ) ≤ c')
    simp only [K]; nlinarith
  have hlogT : Real.log T ≤ δ * T := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT1), abs_of_pos hT0] using hT
  have hl0 : 0 ≤ Real.logb 2 (c * T ^ 2 + c') := Real.logb_nonneg (by norm_num) hx1
  have hl1 : Real.logb 2 (c * T ^ 2 + c') ≤ Real.logb 2 K + 2 * (Real.log T / Real.log 2) := by
    calc Real.logb 2 (c * T ^ 2 + c') ≤ Real.logb 2 (K * T ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hxK
      _ = Real.logb 2 K + 2 * (Real.log T / Real.log 2) := by
          rw [Real.logb_mul (by linarith) (by positivity), Real.logb_pow]; unfold Real.logb; ring
  have hβ : β * Real.logb 2 (c * T ^ 2 + c') ≤ |β| * Real.logb 2 (c * T ^ 2 + c') :=
    mul_le_mul_of_nonneg_right (le_abs_self β) hl0
  have hc1 : |β| * Real.logb 2 K ≤ T / 2 := by
    have := le_of_max_le_right hT2
    have : 0 ≤ |β| * Real.logb 2 K := mul_nonneg (abs_nonneg _) (Real.logb_nonneg (by norm_num) hK)
    linarith
  have hc2 : |β| * (2 * (Real.log T / Real.log 2)) ≤ T / 2 := by
    have : Real.log T / Real.log 2 ≤ δ * T / Real.log 2 := div_le_div_of_nonneg_right hlogT hlog2.le
    have e : |β| * (2 * (δ * T / Real.log 2)) = T * (|β| / (2 * (|β| + 1))) := by
      simp only [δ]; field_simp; ring
    have e2 : |β| / (2 * (|β| + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [abs_nonneg β]
    calc |β| * (2 * (Real.log T / Real.log 2)) ≤ |β| * (2 * (δ * T / Real.log 2)) := by gcongr
      _ = T * (|β| / (2 * (|β| + 1))) := e
      _ ≤ T * (1 / 2) := by gcongr
      _ = T / 2 := by ring
  calc β * Real.logb 2 (c * T ^ 2 + c') ≤ |β| * Real.logb 2 (c * T ^ 2 + c') := hβ
    _ ≤ |β| * (Real.logb 2 K + 2 * (Real.log T / Real.log 2)) := by gcongr
    _ ≤ T := by rw [mul_add]; linarith

theorem tendsto_T (κ : ℝ) (hκ : 0 < κ) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ => κ * (Real.logb 2 N) ^ (1 / (n : ℝ))) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => Real.logb 2 N) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_atTop (show 0 < 1 / (n : ℝ) by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity)).comp h1
  exact Tendsto.const_mul_atTop hκ h2

end LeanProofs
