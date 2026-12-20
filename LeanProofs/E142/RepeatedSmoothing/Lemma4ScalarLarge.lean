import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarConstants
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# repeated-smoothing, Lemma 4: what "`L` sufficiently large" has to mean

`Large` lists, as explicit inequalities in `ℓ = log L`, everything the accounting of l.547-564 needs from
"`L` large" once the constants are fixed. `eventually_large`: each holds for all large `ℓ`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open Filter

/-- The requirements on `ℓ = log L`. `κ2 = (1-η/10)κ`, `lξ = -log(1-ξ)`, `lc = -log(1-c)`, `k1 = log K1c`,
`Gm` the threshold of `l4cond_exists`. -/
def Large (C₁ η τ κ2 lξ lc k1 Gm ℓ : ℝ) : Prop :=
  1 ≤ ℓ ∧ Real.log C₁ ≤ ℓ ∧ (ℓ⁻¹) ^ 2 ≤ Gm ∧
  (1 + (Real.log (2 / κ2) + 2 * Real.log ℓ) / lξ) * k1 ≤ τ / 2 * ℓ ∧
  1 + (Real.log (2 / κ2) + 2 * Real.log ℓ) / lξ ≤ ℓ ∧
  (1 + τ) * Real.log C₁ ≤ ℓ ∧
  2 * (ℓ⁻¹) ^ 2 * (1 + 9 * ℓ / lc) ≤ η / 10 ∧ (ℓ⁻¹) ^ 2 ≤ η / 10 ∧
  (2 + 9 / lc) * ℓ ≤ Real.exp ℓ / 2

theorem ev_log_le (c : ℝ) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  have h := Real.isLittleO_log_id_atTop.def hc
  filter_upwards [h, eventually_ge_atTop 0] with x hx hx0
  have h1 : Real.log x ≤ |Real.log x| := le_abs_self _
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hx0] at hx
  linarith

theorem inv_sq_le {ℓ g : ℝ} (hg : 0 < g) (h1 : 1 ≤ ℓ) (h2 : 1 / g ≤ ℓ) : (ℓ⁻¹) ^ 2 ≤ g := by
  have hℓ : 0 < ℓ := by linarith
  have hu1 : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hu0 : 0 < ℓ⁻¹ := inv_pos.2 hℓ
  have hug : ℓ⁻¹ ≤ g := by
    rw [inv_le_comm₀ hℓ hg]; simpa [one_div] using h2
  nlinarith

theorem eventually_large (C₁ η τ κ2 lξ lc k1 Gm : ℝ) (hη : 0 < η) (hτ : 0 < τ) (hlξ : 0 < lξ)
    (hlc : 0 < lc) (hk1 : 0 ≤ k1) (hGm : 0 < Gm) :
    ∀ᶠ ℓ : ℝ in atTop, Large C₁ η τ κ2 lξ lc k1 Gm ℓ := by
  set D := Real.log (2 / κ2) with hD
  have hc : 0 < min (τ * lξ / (8 * (k1 + 1))) (lξ / 4) := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Real.log C₁),
    eventually_ge_atTop (1 / Gm), eventually_ge_atTop (4 * ((1 + D / lξ) * k1) / τ),
    eventually_ge_atTop (2 * (1 + D / lξ)), eventually_ge_atTop ((1 + τ) * Real.log C₁),
    eventually_ge_atTop (20 * (1 + 9 / lc) / η), eventually_ge_atTop (1 / (η / 10)),
    eventually_ge_atTop (4 * (2 + 9 / lc)), ev_log_le _ hc] with ℓ h1 h2 h3 h4 h5 h6 h7 h8 h9 hlog
  have hℓ : 0 < ℓ := by linarith
  have hlog1 : Real.log ℓ ≤ τ * lξ / (8 * (k1 + 1)) * ℓ :=
    hlog.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ.le)
  have hlog2 : Real.log ℓ ≤ lξ / 4 * ℓ :=
    hlog.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ.le)
  refine ⟨h1, h2, inv_sq_le hGm h1 h3, ?_, ?_, h6, ?_, inv_sq_le (by positivity) h1 h8, ?_⟩
  · -- (1 + (D + 2 log ℓ)/lξ) k1 ≤ τ/2 ℓ
    have ea : (1 + D / lξ) * k1 ≤ τ / 4 * ℓ := by
      rw [div_le_iff₀ hτ] at h4; linarith
    have eb : 2 * k1 / lξ * Real.log ℓ ≤ τ / 4 * ℓ := by
      have e1 : 2 * k1 / lξ * Real.log ℓ ≤ 2 * k1 / lξ * (τ * lξ / (8 * (k1 + 1)) * ℓ) :=
        mul_le_mul_of_nonneg_left hlog1 (by positivity)
      have e2 : 2 * k1 / lξ * (τ * lξ / (8 * (k1 + 1)) * ℓ) = k1 / (k1 + 1) * (τ / 4 * ℓ) := by
        field_simp; ring
      have e3 : k1 / (k1 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have e4 : k1 / (k1 + 1) * (τ / 4 * ℓ) ≤ 1 * (τ / 4 * ℓ) :=
        mul_le_mul_of_nonneg_right e3 (by positivity)
      linarith
    have e : (1 + (D + 2 * Real.log ℓ) / lξ) * k1 = (1 + D / lξ) * k1 + 2 * k1 / lξ * Real.log ℓ := by
      field_simp; ring
    rw [e]; linarith
  · have ea : 1 + D / lξ ≤ ℓ / 2 := by linarith
    have eb : 2 / lξ * Real.log ℓ ≤ ℓ / 2 := by
      have e1 : 2 / lξ * Real.log ℓ ≤ 2 / lξ * (lξ / 4 * ℓ) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      have e2 : 2 / lξ * (lξ / 4 * ℓ) = ℓ / 2 := by field_simp; ring
      linarith
    have e : 1 + (D + 2 * Real.log ℓ) / lξ = 1 + D / lξ + 2 / lξ * Real.log ℓ := by
      field_simp; ring
    rw [e]; linarith
  · -- 2 ℓ⁻² (1 + 9ℓ/lc) ≤ η/10
    have hu1 : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hu0 : 0 < ℓ⁻¹ := inv_pos.2 hℓ
    have hul : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ hℓ.ne'
    have hA : 0 < 1 + 9 / lc := by positivity
    have hu : ℓ⁻¹ * (20 * (1 + 9 / lc)) ≤ η := by
      rw [div_le_iff₀ hη] at h7
      have := mul_le_mul_of_nonneg_left h7 hu0.le
      nlinarith
    have e : 2 * (ℓ⁻¹) ^ 2 * (1 + 9 * ℓ / lc) = 2 * (ℓ⁻¹) ^ 2 + 18 * ℓ⁻¹ * (ℓ⁻¹ * ℓ) / lc := by
      field_simp; ring
    rw [e, hul]
    have e2 : (ℓ⁻¹) ^ 2 ≤ ℓ⁻¹ := by nlinarith
    have e3 : 18 * ℓ⁻¹ * 1 / lc = ℓ⁻¹ * (18 / lc) := by ring
    have e4 : ℓ⁻¹ * (20 * (1 + 9 / lc)) = 20 * ℓ⁻¹ + 10 * (ℓ⁻¹ * (18 / lc)) := by ring
    rw [e3]
    linarith
  · have hq := Real.quadratic_le_exp_of_nonneg hℓ.le
    have hA : 0 < 2 + 9 / lc := by positivity
    have : (2 + 9 / lc) * ℓ ≤ ℓ ^ 2 / 4 := by nlinarith
    linarith

end LeanProofs.E142.RepeatedSmoothing
