import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Generalized polar coordinates and Gamma integrals (for Lemma 2 of `graph-hunt-2/one-tick`)

* `lintegral_le_of_radial`: if, along every ray from the origin, the radial integrals
  `∫_0^∞ r^{n-1} f(r u) dr` are at most `c` times those of `g`, then `∫ f ≤ c ∫ g` (Haar measure on an
  `n`-dimensional real normed space). This is Mathlib's `measurePreserving_homeomorphUnitSphereProd` plus
  Tonelli.
* `lintegral_pow_mul_exp`: `∫_0^∞ y^m e^{-b y} dy = m!/b^{m+1}` for `b > 0`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace LeanProofs

/-- **Comparison in polar coordinates.** -/
theorem lintegral_le_of_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h : ∀ u : Metric.sphere (0 : E) 1,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • (u : E)) ≤
        c * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * g (r • (u : E))) :
    ∫⁻ x, f x ∂μ ≤ c * ∫⁻ x, g x ∂μ := by
  have key : ∀ φ : E → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂μ =
      ∫⁻ u : Metric.sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * φ (r • (u : E))) ∂μ.toSphere := by
    intro φ hφ
    have h1 : ∫⁻ x, φ x ∂μ = ∫⁻ x : ({0}ᶜ : Set E), φ x ∂(μ.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton 0).compl, restrict_compl_singleton]
    rw [h1]
    have hmeas : Measurable fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) => φ (p.2.1 • p.1.1) :=
      hφ.comp ((measurable_subtype_coe.comp measurable_snd).smul
        (measurable_subtype_coe.comp measurable_fst))
    have h2 := (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
      (Homeomorph.measurableEmbedding _) (fun p => φ (p.2.1 • p.1.1))
    have h3 : ∀ x : ({0}ᶜ : Set E),
        ((homeomorphUnitSphereProd E x).2 : ℝ) • ((homeomorphUnitSphereProd E x).1 : E) = x := by
      intro x
      have hx : (x : E) ≠ 0 := x.2
      rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    simp only [h3] at h2
    rw [h2, lintegral_prod _ hmeas.aemeasurable]
    congr 1
    funext u
    have hdens : Measurable fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (Module.finrank ℝ E - 1)) :=
      ((measurable_subtype_coe).pow_const _).ennreal_ofReal
    have hint : Measurable fun r : Ioi (0 : ℝ) => φ (r.1 • (u : E)) :=
      hφ.comp ((measurable_subtype_coe).smul_const _)
    show ∫⁻ y : Ioi (0 : ℝ), φ (y.1 • (u : E)) ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) = _
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hdens hint]
    simp only [Pi.mul_apply]
    exact lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * φ (r • (u : E)))
  rw [key f hf, key g hg, ← lintegral_const_mul' c _ hc]
  exact lintegral_mono fun u => h u

/-- `∫_0^∞ y^m e^{-b y} dy = m!/b^{m+1}`. -/
theorem integral_pow_mul_exp (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), y ^ m * Real.exp (-(b * y)) = (m.factorial : ℝ) / b ^ (m + 1) := by
  have := integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := b) (by positivity) hb
  simp only [add_sub_cancel_right, Real.rpow_natCast] at this
  rw [this, show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    show (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [div_pow, one_pow]; ring

theorem integrableOn_pow_mul_exp (m : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(b * y))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ)) (p := 1) (b := b)
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith) one_pos hb
  refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

/-- `∫⁻_0^∞ y^m e^{-b y} dy = m!/b^{m+1}`. -/
theorem lintegral_pow_mul_exp (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ m * Real.exp (-(b * y))) =
      ENNReal.ofReal ((m.factorial : ℝ) / b ^ (m + 1)) := by
  rw [← integral_pow_mul_exp m hb, ofReal_integral_eq_lintegral_ofReal (integrableOn_pow_mul_exp m hb)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (pow_nonneg (le_of_lt hy) _) (Real.exp_pos _).le

/-- The radial integral of a finite nonnegative combination of `r^{s-1+deg} e^{-Y r}`. -/
theorem lintegral_radial_sum {ι : Type*} (S : Finset ι) (coef : ι → ℝ) (hc : ∀ i ∈ S, 0 ≤ coef i)
    (deg : ι → ℕ) {Y : ℝ} (hY : 0 < Y) (n : ℕ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) *
        ENNReal.ofReal (∑ i ∈ S, coef i * r ^ deg i * Real.exp (-(Y * r))) =
      ENNReal.ofReal (∑ i ∈ S, coef i * (((n + deg i).factorial : ℝ) / Y ^ (n + deg i + 1))) := by
  have hpt : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) *
      ENNReal.ofReal (∑ i ∈ S, coef i * r ^ deg i * Real.exp (-(Y * r))) =
      ∑ i ∈ S, ENNReal.ofReal (coef i) * ENNReal.ofReal (r ^ (n + deg i) * Real.exp (-(Y * r))) := by
    intro r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [← ENNReal.ofReal_mul (pow_nonneg hr0 _), Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun i hi => by
        have := hc i hi; have := Real.exp_pos (-(Y * r)); positivity)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← ENNReal.ofReal_mul (hc i hi), pow_add]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_finsetSum _ (fun i _ => by fun_prop)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => by have := hc i hi; positivity)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_pow_mul_exp _ hY, ← ENNReal.ofReal_mul (hc i hi)]

end LeanProofs
