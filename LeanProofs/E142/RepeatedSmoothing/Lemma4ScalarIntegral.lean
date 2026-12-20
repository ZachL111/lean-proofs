import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# repeated-smoothing, Lemma 4: the integral inequality behind "choose `c` small, and then `L` large"

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 520-538.
With `ϑ = 1 + τ`, `Ξ = 2^ϑ`, `Λ = Ξ/(ϑ+1) - 1`, the paper puts
`ψ_ϱ(x) = (ϱ + (1-ϱ)(x/(1-c))^{1/ϑ})/(2-4G)`, `I_ϱ(x) = ∫_0^x ψ_ϱ`, and says: "By continuity on the compact
interval `0 ≤ ϱ ≤ 1`, choose `c > 0` sufficiently small in terms of `ϑ`, and then `L` large, so that
`I_ϱ(Ξ) ≤ Ξ - 1 - 5Λ/6`." (`G = (log L)^{-2}`.)  Here the constants are exhibited:
`c = Λ/(24(Ξ-1-Λ))` and `G ≤ Λ/(48(Ξ-1-Λ))`, for every `ϑ > 1`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open Real

/-- `Ξ = 2^ϑ` (l.508). -/
noncomputable def Xi (ϑ : ℝ) : ℝ := (2 : ℝ) ^ ϑ

/-- `Λ = Ξ/(ϑ+1) - 1` (l.508). -/
noncomputable def Lam (ϑ : ℝ) : ℝ := Xi ϑ / (ϑ + 1) - 1

/-- `ψ_ϱ(x) = (ϱ + (1-ϱ)(x/(1-c))^{1/ϑ})/(2-4G)` (l.517). -/
noncomputable def psi (ϑ c G ϱ x : ℝ) : ℝ := (ϱ + (1 - ϱ) * (x / (1 - c)) ^ (1 / ϑ)) / (2 - 4 * G)

/-- `I_ϱ(x) = ∫_0^x ψ_ϱ(y) dy` (l.518). -/
noncomputable def Iint (ϑ c G ϱ x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, psi ϑ c G ϱ y

/-- The exhibited value of the paper's `c = c(ϑ)`. -/
noncomputable def cStar (ϑ : ℝ) : ℝ := Lam ϑ / (24 * (Xi ϑ - 1 - Lam ϑ))

/-- The exhibited bound on `G` (the paper's "and then `L` large"). -/
noncomputable def GStar (ϑ : ℝ) : ℝ := Lam ϑ / (48 * (Xi ϑ - 1 - Lam ϑ))

/-- `2^ϑ > ϑ + 1` for `ϑ > 1` (l.508). -/
theorem Xi_gt {ϑ : ℝ} (hϑ : 1 < ϑ) : ϑ + 1 < Xi ϑ := by
  have h := one_add_mul_self_lt_rpow_one_add (s := 1) (by norm_num) (by norm_num) hϑ
  unfold Xi
  norm_num at h
  linarith

theorem Lam_pos {ϑ : ℝ} (hϑ : 1 < ϑ) : 0 < Lam ϑ := by
  have h := Xi_gt hϑ
  unfold Lam
  have : 1 < Xi ϑ / (ϑ + 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  linarith

/-- `Ξ - 1 - Λ = Ξϑ/(ϑ+1)` (l.533). -/
theorem Xi_sub_eq {ϑ : ℝ} (hϑ : 1 < ϑ) : Xi ϑ - 1 - Lam ϑ = Xi ϑ * ϑ / (ϑ + 1) := by
  unfold Lam
  field_simp
  ring

theorem Xi_sub_pos {ϑ : ℝ} (hϑ : 1 < ϑ) : 0 < Xi ϑ - 1 - Lam ϑ := by
  rw [Xi_sub_eq hϑ]
  have := Xi_gt hϑ
  have : 0 < Xi ϑ := by linarith
  positivity

/-- `Λ < Ξ - 1 - Λ`, so the exhibited `c` is below `1/24` (the paper asks `0 < c < 1/8`). -/
theorem Lam_lt {ϑ : ℝ} (hϑ : 1 < ϑ) : Lam ϑ < Xi ϑ - 1 - Lam ϑ := by
  have hX := Xi_gt hϑ
  rw [Xi_sub_eq hϑ]
  unfold Lam
  have h1 : Xi ϑ * ϑ / (ϑ + 1) - Xi ϑ / (ϑ + 1) = Xi ϑ * (ϑ - 1) / (ϑ + 1) := by ring
  have h2 : 0 < Xi ϑ * (ϑ - 1) / (ϑ + 1) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

theorem cStar_pos {ϑ : ℝ} (hϑ : 1 < ϑ) : 0 < cStar ϑ := by
  have := Lam_pos hϑ; have := Xi_sub_pos hϑ; unfold cStar; positivity

theorem cStar_lt {ϑ : ℝ} (hϑ : 1 < ϑ) : cStar ϑ < 1 / 24 := by
  have h1 := Lam_lt hϑ; have h2 := Xi_sub_pos hϑ
  unfold cStar
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem GStar_pos {ϑ : ℝ} (hϑ : 1 < ϑ) : 0 < GStar ϑ := by
  have := Lam_pos hϑ; have := Xi_sub_pos hϑ; unfold GStar; positivity

theorem GStar_lt {ϑ : ℝ} (hϑ : 1 < ϑ) : GStar ϑ < 1 / 48 := by
  have h1 := Lam_lt hϑ; have h2 := Xi_sub_pos hϑ
  unfold GStar
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- The integral in closed form. -/
theorem Iint_eq {ϑ c G ϱ x : ℝ} (hϑ : 0 < ϑ) (hc : c < 1) (hx : 0 ≤ x) :
    Iint ϑ c G ϱ x =
      (ϱ * x + (1 - ϱ) * ((1 - c) ^ (1 / ϑ))⁻¹ * (x ^ (1 / ϑ + 1) / (1 / ϑ + 1))) / (2 - 4 * G) := by
  have hpos : 0 < 1 / ϑ := by positivity
  have hr : (-1 : ℝ) < 1 / ϑ := by linarith
  have h1 : Set.EqOn (psi ϑ c G ϱ)
      (fun y => (ϱ + ((1 - ϱ) * ((1 - c) ^ (1 / ϑ))⁻¹) * y ^ (1 / ϑ)) / (2 - 4 * G)) (Set.uIcc (0 : ℝ) x) := by
    intro y hy
    rw [Set.uIcc_of_le hx] at hy
    simp only [psi]
    rw [Real.div_rpow hy.1 (by linarith)]
    ring
  unfold Iint
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_div, intervalIntegral.integral_add
    intervalIntegrable_const
    ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul _),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr), intervalIntegral.integral_const]
  rw [Real.zero_rpow (by linarith : (1 / ϑ + 1) ≠ 0)]
  simp only [smul_eq_mul, sub_zero]
  ring

/-- **Referee item 1 of the map, with the constants exhibited.** For every `ϑ > 1` (the paper has
`ϑ = 1 + τ`, `0 < τ < 1/4`), with `c = cStar ϑ = Λ/(24(Ξ-1-Λ)) ∈ (0, 1/24)`: for all `ϱ ∈ [0,1]` and all
`0 ≤ G ≤ GStar ϑ = Λ/(48(Ξ-1-Λ))`, `I_ϱ(Ξ) ≤ Ξ - 1 - 5Λ/6`. -/
theorem Iint_Xi_le {ϑ G ϱ : ℝ} (hϑ : 1 < ϑ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hG0 : 0 ≤ G)
    (hG : G ≤ GStar ϑ) :
    Iint ϑ (cStar ϑ) G ϱ (Xi ϑ) ≤ Xi ϑ - 1 - 5 * Lam ϑ / 6 := by
  have hϑ0 : 0 < ϑ := by linarith
  have hX := Xi_gt hϑ
  have hX0 : 0 < Xi ϑ := by linarith
  have hP := Xi_sub_pos hϑ
  have hL := Lam_pos hϑ
  have hLlt := Lam_lt hϑ
  have hc0 := cStar_pos hϑ
  have hc1 := cStar_lt hϑ
  have hG1 := GStar_lt hϑ
  rw [Iint_eq hϑ0 (by linarith) hX0.le]
  -- `Ξ^{1/ϑ} = 2`
  have h2 : Xi ϑ ^ (1 / ϑ + 1) = 2 * Xi ϑ := by
    rw [Real.rpow_add hX0, Real.rpow_one]
    have : Xi ϑ ^ (1 / ϑ) = 2 := by
      unfold Xi
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hϑ0.ne', Real.rpow_one]
    rw [this]
  -- `(1-c)^{-1/ϑ} ≤ 1/(1-c)`
  set k := ((1 - cStar ϑ) ^ (1 / ϑ))⁻¹ with hk
  have hbase : 0 < 1 - cStar ϑ := by linarith
  have hk1 : k ≤ (1 - cStar ϑ)⁻¹ := by
    rw [hk]
    apply inv_anti₀ hbase
    have := Real.rpow_le_rpow_of_exponent_ge hbase (by linarith) (by
      rw [div_le_iff₀ hϑ0]; linarith : 1 / ϑ ≤ 1)
    rwa [Real.rpow_one] at this
  have hk0 : 1 ≤ k := by
    rw [hk]
    apply (one_le_inv₀ (by positivity)).2
    exact Real.rpow_le_one hbase.le (by linarith) (by positivity)
  rw [h2]
  -- now pure arithmetic; write `P = Ξ - 1 - Λ = Ξϑ/(ϑ+1)` and `ε = Λ/(6P)`
  have hc : cStar ϑ * (24 * (Xi ϑ - 1 - Lam ϑ)) = Lam ϑ := by unfold cStar; field_simp
  have hGs : GStar ϑ * (48 * (Xi ϑ - 1 - Lam ϑ)) = Lam ϑ := by unfold GStar; field_simp
  set P := Xi ϑ - 1 - Lam ϑ with hPdef
  have hPeq : P = Xi ϑ * ϑ / (ϑ + 1) := Xi_sub_eq hϑ
  have hXP : Xi ϑ ≤ 2 * P := by
    rw [hPeq, mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have hfrac : 2 * Xi ϑ / (1 / ϑ + 1) = 2 * P := by
    rw [hPeq]; field_simp; ring
  have hGle : G * (48 * P) ≤ Lam ϑ := by nlinarith
  have hden : 0 < 2 - 4 * G := by linarith
  rw [div_le_iff₀ hden]
  have hkc : k * (1 - cStar ϑ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hk1 hbase.le
    rwa [inv_mul_cancel₀ hbase.ne'] at this
  -- numerator `≤ 2 P k`
  have hnum : ϱ * Xi ϑ + (1 - ϱ) * k * (2 * Xi ϑ / (1 / ϑ + 1)) ≤ 2 * P * k := by
    rw [hfrac]
    have : ϱ * Xi ϑ ≤ ϱ * (2 * P * k) := by
      apply mul_le_mul_of_nonneg_left _ hϱ0
      nlinarith
    nlinarith
  -- `2 P k ≤ (P + Λ/6)(2 - 4G)`
  have hgoal : 2 * P * k * (1 - cStar ϑ) ≤ (P + Lam ϑ / 6) * (2 - 4 * G) * (1 - cStar ϑ) := by
    have h1 : 2 * P * k * (1 - cStar ϑ) ≤ 2 * P := by nlinarith
    -- with `ε = Λ/(6P)`: `c P = εP/4`, `G P ≤ εP/8`
    have hcP : cStar ϑ * P = Lam ϑ / 24 := by linarith
    have hGP : G * P ≤ Lam ϑ / 48 := by linarith
    have hGc : 0 ≤ G * cStar ϑ := by positivity
    nlinarith [mul_nonneg hG0 hL.le, mul_nonneg hc0.le hL.le, mul_nonneg hGc hL.le,
      mul_nonneg hGc hP.le]
  have : 2 * P * k ≤ (P + Lam ϑ / 6) * (2 - 4 * G) := le_of_mul_le_mul_right hgoal hbase
  have hfin : Xi ϑ - 1 - 5 * Lam ϑ / 6 = P + Lam ϑ / 6 := by rw [hPdef]; ring
  rw [hfin]
  linarith

end LeanProofs.E142.RepeatedSmoothing
