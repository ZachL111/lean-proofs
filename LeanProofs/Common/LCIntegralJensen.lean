import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The local contraction claim (`replica-permutation` / `coupled-skipping` Lemma 2.4, Step 5): strict Jensen

`I(r) = ∫_0^1 (u/(1-r+ru))^B du` (RP line 656) and the strict Jensen inequality of line 662:
`log I(r) > B ∫_0^1 log(u/(1-r+ru)) du = B (1-r)/r log(1-r)`, with the two integrals
`∫_0^1 log u du = -1`, `∫_0^1 log(1-r+ru) du = -1 - (1-r)/r log(1-r)`.

Strictness: with `φ = B log(u/(1-r+ru))` and `c = ∫ φ`, the integral of
`e^c (e^{φ-c} - 1 - (φ - c)) ≥ 0` is `I(r) - e^c`, and the integrand is positive on `(0, u_1)`,
`u_1 = (1-r) e^{(c-1)/B}`, where `φ < c - 1`. Shared by both papers (their Section 2.1 is the same text).
-/

open Real intervalIntegral MeasureTheory Set

namespace LeanProofs.FinAnalysis.LC

/-- `I(r) = ∫_0^1 (u/(1-r+ru))^B du` (line 656). -/
noncomputable def Iint (B r : ℝ) : ℝ := ∫ u in (0:ℝ)..1, (u / (1 - r + r * u)) ^ B

theorem integral_log_lin {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    ∫ u in (0:ℝ)..1, Real.log (1 - r + r * u) = -1 - (1 - r) / r * Real.log (1 - r) := by
  have h := intervalIntegral.integral_comp_mul_add (f := Real.log) (a := 0) (b := 1) hr0.ne' (1 - r)
  have e : (fun u : ℝ => Real.log (1 - r + r * u)) = fun u => Real.log (r * u + (1 - r)) := by
    funext u; ring_nf
  rw [e, h, integral_log]
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul]
  rw [show r + (1 - r) = 1 by ring, Real.log_one]
  field_simp
  ring

theorem den_pos {r u : ℝ} (hr1 : r < 1) (hr0 : 0 ≤ r) (hu : 0 ≤ u) : 0 < 1 - r + r * u := by
  nlinarith

theorem continuousOn_integrand {B r : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (fun u : ℝ => (u / (1 - r + r * u)) ^ B) (Icc 0 1) := by
  apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr hB)
  apply ContinuousOn.div continuousOn_id (by fun_prop)
  intro u hu
  exact (den_pos hr1 hr0 hu.1).ne'

theorem intervalIntegrable_integrand {B r : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntervalIntegrable (fun u : ℝ => (u / (1 - r + r * u)) ^ B) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_integrand hB hr0 hr1

theorem intervalIntegrable_log_lin {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntervalIntegrable (fun u : ℝ => Real.log (1 - r + r * u)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  apply ContinuousOn.log (by fun_prop)
  intro u hu
  exact (den_pos hr1 hr0 hu.1).ne'

/-- Strict Jensen (line 662): `I(r) > exp (B ∫_0^1 log(u/(1-r+ru)) du) = exp (B (1-r)/r log(1-r))`. -/
theorem exp_lt_Iint {B r : ℝ} (hB : 0 < B) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.exp (B * ((1 - r) / r * Real.log (1 - r))) < Iint B r := by
  set c := B * ((1 - r) / r * Real.log (1 - r)) with hc
  set φ : ℝ → ℝ := fun u => B * (Real.log u - Real.log (1 - r + r * u)) with hφ
  set g : ℝ → ℝ := fun u => (u / (1 - r + r * u)) ^ B - Real.exp c - Real.exp c * (φ u - c) with hg
  have hI1 := intervalIntegrable_integrand hB.le hr0.le hr1
  have hL1 : IntervalIntegrable Real.log volume 0 1 := intervalIntegrable_log'
  have hL2 := intervalIntegrable_log_lin hr0.le hr1
  have hφi : IntervalIntegrable φ volume 0 1 := (hL1.sub hL2).const_mul B
  have hgi : IntervalIntegrable g volume 0 1 :=
    ((hI1.sub intervalIntegrable_const).sub ((hφi.sub intervalIntegrable_const).const_mul _))
  have hφint : ∫ u in (0:ℝ)..1, φ u = c := by
    simp only [hφ]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hL1 hL2, integral_log,
      integral_log_lin hr0 hr1]
    simp only [hc, Real.log_one]; ring
  have hgint : ∫ u in (0:ℝ)..1, g u = Iint B r - Real.exp c := by
    simp only [hg]
    rw [intervalIntegral.integral_sub (hI1.sub intervalIntegrable_const)
        ((hφi.sub intervalIntegrable_const).const_mul _),
      intervalIntegral.integral_sub hI1 intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hφi intervalIntegrable_const, hφint]
    simp [Iint]
  -- on `u > 0`, `g = e^c (e^{φ - c} - 1 - (φ - c))`
  have hgform : ∀ u, 0 < u → g u = Real.exp c * (Real.exp (φ u - c) - 1 - (φ u - c)) := by
    intro u hu
    have hd : 0 < 1 - r + r * u := den_pos hr1 hr0.le hu.le
    simp only [hg, hφ]
    rw [Real.rpow_def_of_pos (div_pos hu hd), Real.log_div hu.ne' hd.ne', Real.exp_sub]
    field_simp
  have hgnn : ∀ u, 0 < u → 0 ≤ g u := by
    intro u hu
    rw [hgform u hu]
    have := Real.add_one_le_exp (φ u - c)
    have := Real.exp_pos c
    nlinarith
  -- the threshold `u_1 = (1-r) e^{(c-1)/B}`
  set u₁ := (1 - r) * Real.exp ((c - 1) / B) with hu₁
  have hc0 : c ≤ 0 := by
    have : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have : 0 ≤ (1 - r) / r := div_nonneg (by linarith) hr0.le
    have : (1 - r) / r * Real.log (1 - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by assumption) (by assumption)
    simp only [hc]; nlinarith
  have hu₁0 : 0 < u₁ := mul_pos (by linarith) (Real.exp_pos _)
  have hu₁1 : u₁ < 1 := by
    have : Real.exp ((c - 1) / B) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by linarith) hB
    have : (1 - r) * Real.exp ((c - 1) / B) < 1 * 1 := by
      apply mul_lt_mul' (by linarith) this (Real.exp_pos _).le (by norm_num)
    simpa [hu₁] using this
  have hpos : ∀ u ∈ Ioo 0 u₁, 0 < g u := by
    intro u hu
    rw [hgform u hu.1]
    have hd : 1 - r < 1 - r + r * u := by nlinarith [hu.1]
    have hlt : u / (1 - r + r * u) < Real.exp ((c - 1) / B) := by
      rw [div_lt_iff₀ (by linarith)]
      calc u < u₁ := hu.2
        _ = (1 - r) * Real.exp ((c - 1) / B) := rfl
        _ ≤ Real.exp ((c - 1) / B) * (1 - r + r * u) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd.le (Real.exp_pos _).le
    have hlog : Real.log (u / (1 - r + r * u)) < (c - 1) / B := by
      rw [Real.log_lt_iff_lt_exp (div_pos hu.1 (by linarith))]; exact hlt
    have hφu : φ u - c < -1 := by
      have e : φ u = B * Real.log (u / (1 - r + r * u)) := by
        simp only [hφ]; rw [Real.log_div hu.1.ne' (by linarith)]
      rw [e]
      have := (lt_div_iff₀ hB).1 hlog
      linarith
    have := Real.exp_pos (φ u - c)
    have := Real.exp_pos c
    nlinarith
  have hsplit : ∫ u in (0:ℝ)..1, g u = (∫ u in (0:ℝ)..u₁, g u) + ∫ u in u₁..1, g u :=
    (intervalIntegral.integral_add_adjacent_intervals (hgi.mono_set (by
      rw [uIcc_of_le hu₁0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hu₁1.le))
      (hgi.mono_set (by
      rw [uIcc_of_le hu₁1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu₁0.le le_rfl))).symm
  have h1 : 0 < ∫ u in (0:ℝ)..u₁, g u :=
    intervalIntegral_pos_of_pos_on (hgi.mono_set (by
      rw [uIcc_of_le hu₁0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hu₁1.le)) hpos hu₁0
  have h2 : 0 ≤ ∫ u in u₁..1, g u :=
    intervalIntegral.integral_nonneg hu₁1.le (fun u hu => hgnn u (lt_of_lt_of_le hu₁0 hu.1))
  linarith

/-- Strict Jensen (line 662) in the text's form: `log I(r) > B (1-r)/r log(1-r)`. -/
theorem log_Iint_gt {B r : ℝ} (hB : 0 < B) (hr0 : 0 < r) (hr1 : r < 1) :
    B * ((1 - r) / r * Real.log (1 - r)) < Real.log (Iint B r) :=
  (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) (exp_lt_Iint hB hr0 hr1))).2 (exp_lt_Iint hB hr0 hr1)

end LeanProofs.FinAnalysis.LC
