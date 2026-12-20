import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF

/-!
# Standard normal distribution function and Gaussian tail bounds

Shared by the open-conjectures-public papers `gaussian-increments`, `buckley-westen`,
`hypergeometric-intersection`, `hypergeometric-coupling` and `tusnady`.

`stdNormalCDF` is Mathlib's `cdf (gaussianReal 0 1)`, and `stdNormalPDF` is Mathlib's
`gaussianPDFReal 0 1`; nothing new is defined. Proved here: the integral formulas for `Φ(x)` and `1 - Φ(x)`,
the symmetry `Φ(-x) = 1 - Φ(x)`, `Φ(0) = 1/2`, and the Mills-ratio tail bound `1 - Φ(x) ≤ φ(x)/x` for `x > 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real

namespace LeanProofs

/-- The standard normal distribution function `Φ`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- The standard normal density `φ(x) = exp(-x²/2)/√(2π)`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma stdNormalPDF_eq (x : ℝ) : stdNormalPDF x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  simp [stdNormalPDF, gaussianPDFReal]

lemma stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos _ _ _ one_ne_zero

lemma stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp [stdNormalPDF_eq]

lemma integrable_stdNormalPDF : Integrable stdNormalPDF := integrable_gaussianPDFReal 0 1

lemma gaussianReal_real_eq_integral (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ t in s, stdNormalPDF t := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero s, ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg_of_ae (ae_of_all _ (fun t => gaussianPDFReal_nonneg 0 1 t))

lemma stdNormalCDF_eq_integral (x : ℝ) : stdNormalCDF x = ∫ t in Iic x, stdNormalPDF t := by
  rw [stdNormalCDF, cdf_eq_real, gaussianReal_real_eq_integral]

lemma one_sub_stdNormalCDF (x : ℝ) : 1 - stdNormalCDF x = ∫ t in Ioi x, stdNormalPDF t := by
  rw [stdNormalCDF, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
    gaussianReal_real_eq_integral]

lemma stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  rw [one_sub_stdNormalCDF, stdNormalCDF_eq_integral, ← integral_comp_neg_Ioi]
  simp only [stdNormalPDF_neg]

lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have := stdNormalCDF_neg 0
  rw [neg_zero] at this
  linarith

lemma stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x := cdf_nonneg _ x

lemma stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 := cdf_le_one _ x

lemma stdNormalCDF_mono : Monotone stdNormalCDF := monotone_cdf _

lemma hasDerivAt_stdNormalPDF (t : ℝ) : HasDerivAt stdNormalPDF (-t * stdNormalPDF t) t := by
  have h : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-t) t := by
    have h0 := ((hasDerivAt_pow 2 t).neg).div_const 2
    have e : -((2 : ℕ) * t ^ (2 - 1)) / 2 = -t := by push_cast; ring
    rw [e] at h0
    exact h0
  have h1 := (h.exp).const_mul (√(2 * π))⁻¹
  have e : stdNormalPDF = fun y => (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2) := funext stdNormalPDF_eq
  rw [e]
  have e2 : -t * ((√(2 * π))⁻¹ * rexp (-t ^ 2 / 2)) = (√(2 * π))⁻¹ * (rexp (-t ^ 2 / 2) * -t) := by
    ring
  rw [e2]
  exact h1

lemma tendsto_stdNormalPDF_atTop : Tendsto stdNormalPDF atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := h2.const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h3
  refine h3.congr (fun t => ?_)
  simp [stdNormalPDF_eq, neg_div]

/-- Mills-ratio upper bound: `1 - Φ(x) ≤ φ(x)/x` for `x > 0`. -/
theorem one_sub_stdNormalCDF_le (x : ℝ) (hx : 0 < x) :
    1 - stdNormalCDF x ≤ stdNormalPDF x / x := by
  rw [one_sub_stdNormalCDF]
  set g : ℝ → ℝ := fun t => -stdNormalPDF t / x
  set g' : ℝ → ℝ := fun t => t * stdNormalPDF t / x
  have hderiv : ∀ t ∈ Ici x, HasDerivAt g (g' t) t := by
    intro t _
    have h1 := ((hasDerivAt_stdNormalPDF t).neg).div_const x
    have h2 : g' t = -(-t * stdNormalPDF t) / x := by simp only [g']; ring
    rw [h2]; exact h1
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := (tendsto_stdNormalPDF_atTop.neg).div_const x
    simpa [g, neg_div] using this
  have hpos : ∀ t ∈ Ioi x, 0 ≤ g' t := by
    intro t ht
    have : 0 < t := lt_trans hx ht
    exact div_nonneg (mul_nonneg this.le (stdNormalPDF_pos t).le) hx.le
  have hint : IntegrableOn g' (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv x self_mem_Ici).continuousAt.continuousWithinAt
      (fun t ht => hderiv t (mem_Ici.2 (le_of_lt ht))) hpos hlim
  have heq : ∫ t in Ioi x, g' t = stdNormalPDF x / x := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
    simp [g, neg_div]
  rw [← heq]
  refine setIntegral_mono_on integrable_stdNormalPDF.integrableOn hint measurableSet_Ioi ?_
  intro t ht
  have ht' : x < t := ht
  simp only [g']
  rw [le_div_iff₀ hx, mul_comm]
  exact mul_le_mul_of_nonneg_right ht'.le (stdNormalPDF_pos t).le

/-- Lower-tail Mills bound: `Φ(-x) ≤ φ(x)/x` for `x > 0`. -/
theorem stdNormalCDF_neg_le (x : ℝ) (hx : 0 < x) : stdNormalCDF (-x) ≤ stdNormalPDF x / x := by
  rw [stdNormalCDF_neg]; exact one_sub_stdNormalCDF_le x hx

lemma continuous_stdNormalPDF : Continuous stdNormalPDF :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_stdNormalPDF t).continuousAt

lemma stdNormalCDF_sub (a b : ℝ) : stdNormalCDF b - stdNormalCDF a = ∫ t in a..b, stdNormalPDF t := by
  rw [stdNormalCDF_eq_integral, stdNormalCDF_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic integrable_stdNormalPDF.integrableOn
    integrable_stdNormalPDF.integrableOn

lemma hasDerivAt_stdNormalCDF (x : ℝ) : HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  have e : stdNormalCDF = fun u => stdNormalCDF 0 + ∫ t in (0:ℝ)..u, stdNormalPDF t := by
    funext u; rw [← stdNormalCDF_sub]; ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_stdNormalPDF.intervalIntegrable _ _)
    (continuous_stdNormalPDF.stronglyMeasurableAtFilter _ _) continuous_stdNormalPDF.continuousAt).const_add _

lemma continuous_stdNormalCDF : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_stdNormalCDF t).continuousAt

lemma stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  have := intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_stdNormalPDF.intervalIntegrable a b) (fun t _ => stdNormalPDF_pos t) hab
  rw [← stdNormalCDF_sub] at this
  linarith

lemma half_lt_stdNormalCDF {x : ℝ} (hx : 0 < x) : 1 / 2 < stdNormalCDF x := by
  rw [← stdNormalCDF_zero]; exact stdNormalCDF_strictMono hx

lemma stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  have := stdNormalCDF_strictMono (show x - 1 < x by linarith)
  linarith [stdNormalCDF_nonneg (x - 1)]

lemma stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  have := stdNormalCDF_strictMono (show x < x + 1 by linarith)
  linarith [stdNormalCDF_le_one (x + 1)]

/-- `x ↦ exp(x²/2) Φ(-x)` is antitone on `[0, ∞)`. -/
lemma antitoneOn_exp_mul_stdNormalCDF_neg :
    AntitoneOn (fun x : ℝ => rexp (x ^ 2 / 2) * stdNormalCDF (-x)) (Ici 0) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => rexp (x ^ 2 / 2) * stdNormalCDF (-x))
      (rexp (x ^ 2 / 2) * (x * stdNormalCDF (-x) - stdNormalPDF x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have h0 := (hasDerivAt_pow 2 x).div_const 2
      have e : ((2 : ℕ) * x ^ (2 - 1)) / 2 = x := by push_cast; ring
      rw [e] at h0; exact h0
    have h2 : HasDerivAt (fun x : ℝ => stdNormalCDF (-x)) (-stdNormalPDF x) x := by
      have h0 := (hasDerivAt_stdNormalCDF (-x)).comp x (hasDerivAt_neg x)
      rw [stdNormalPDF_neg, mul_neg_one] at h0
      exact h0
    have h3 := (h1.exp).mul h2
    have e : rexp (x ^ 2 / 2) * (x * stdNormalCDF (-x) - stdNormalPDF x) =
        rexp (x ^ 2 / 2) * x * stdNormalCDF (-x) + rexp (x ^ 2 / 2) * -stdNormalPDF x := by ring
    rw [e]; exact h3
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    rw [(hd x).deriv]
    have := stdNormalCDF_neg_le x hx'
    rw [le_div_iff₀ hx'] at this
    have : x * stdNormalCDF (-x) - stdNormalPDF x ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le this

/-- `T(D) = exp(D) Φ(-√(2D))` is antitone on `D ≥ 0`. -/
lemma antitoneOn_tailT :
    AntitoneOn (fun D : ℝ => rexp D * stdNormalCDF (-√(2 * D))) (Ici 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) ≤ a := ha
  have hb' : (0:ℝ) ≤ b := hb
  have key := antitoneOn_exp_mul_stdNormalCDF_neg (mem_Ici.2 (sqrt_nonneg (2 * a)))
    (mem_Ici.2 (sqrt_nonneg (2 * b))) (sqrt_le_sqrt (by linarith))
  have e : ∀ D : ℝ, 0 ≤ D → √(2 * D) ^ 2 / 2 = D := by
    intro D hD; rw [sq_sqrt (by linarith)]; ring
  simp only [e a ha', e b hb'] at key
  exact key

/-- Chernoff-type bound `Φ(-√(2D)) ≤ exp(-D)/2` for `D ≥ 0`. -/
lemma stdNormalCDF_neg_sqrt_le {D : ℝ} (hD : 0 ≤ D) :
    stdNormalCDF (-√(2 * D)) ≤ rexp (-D) / 2 := by
  have := antitoneOn_tailT (mem_Ici.2 le_rfl) (mem_Ici.2 hD) hD
  simp only [mul_zero, sqrt_zero, neg_zero, exp_zero, one_mul, stdNormalCDF_zero] at this
  calc stdNormalCDF (-√(2 * D)) = rexp (-D) * (rexp D * stdNormalCDF (-√(2 * D))) := by
        rw [← mul_assoc, ← exp_add]; simp
    _ ≤ rexp (-D) * (1 / 2) := mul_le_mul_of_nonneg_left this (exp_pos _).le
    _ = rexp (-D) / 2 := by ring

end LeanProofs
