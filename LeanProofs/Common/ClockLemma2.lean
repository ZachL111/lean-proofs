import LeanProofs.Common.ClockRenewal
import LeanProofs.Common.ClockPolar
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Order.Antidiag.Pi


open MeasureTheory Set Real Polynomial Finset
open scoped ENNReal

namespace LeanProofs

/-- The coefficient of `z^r` in `∏_j G_j^{n_j}` vanishes when `Σ n_j > r` and every `G_j(0) = 0`. -/
lemma coeff_prod_pow_eq_zero {s : ℕ} (G : Fin s → Polynomial ℝ) (hG0 : ∀ j, (G j).coeff 0 = 0)
    (n : Fin s → ℕ) (r : ℕ) (hr : r < ∑ j, n j) : (∏ j, G j ^ n j).coeff r = 0 := by
  have hdvd : X ^ (∑ j, n j) ∣ ∏ j, G j ^ n j := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ =>
      pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.2 (hG0 j)) _
  obtain ⟨p, hp⟩ := hdvd
  rw [hp, coeff_X_pow_mul']
  simp [show ¬ (∑ j, n j ≤ r) by omega]

/-- The one-dimensional profile `y ↦ 1_{y>0} y^m e^{-b y}/m!`. -/
noncomputable def gammaProfile (b : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun y => y ^ m * Real.exp (-(b * y)) / (m.factorial : ℝ)) y

lemma gammaProfile_nonneg (b : ℝ) (m : ℕ) (y : ℝ) : 0 ≤ gammaProfile b m y := by
  unfold gammaProfile
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hy]
    have : 0 < y := hy
    have := Real.exp_pos (-(b * y))
    positivity
  · rw [indicator_of_notMem hy]

lemma measurable_gammaProfile (b : ℝ) (m : ℕ) : Measurable (gammaProfile b m) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

lemma integrable_gammaProfile {b : ℝ} (hb : 0 < b) (m : ℕ) : Integrable (gammaProfile b m) := by
  unfold gammaProfile
  have h : IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(b * y)) / (m.factorial : ℝ)) (Ioi 0) :=
    (integrableOn_pow_mul_exp m hb).div_const _
  exact h.integrable_indicator measurableSet_Ioi

lemma integral_gammaProfile {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∫ y, gammaProfile b m y = 1 / b ^ (m + 1) := by
  unfold gammaProfile
  rw [integral_indicator measurableSet_Ioi, integral_div, integral_pow_mul_exp m hb]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma gammaProfile_of_pos (b : ℝ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    gammaProfile b m y = y ^ m * Real.exp (-(b * y)) / (m.factorial : ℝ) := by
  unfold gammaProfile; rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]

lemma gammaProfile_of_nonpos (b : ℝ) (m : ℕ) {y : ℝ} (hy : y ≤ 0) : gammaProfile b m y = 0 := by
  unfold gammaProfile; rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.2 hy)]

section Assembly

variable {s : ℕ}

/-- The multinomial collapse used in the radial computation. -/
lemma box_sum_eq_multinomial (G : Fin s → Polynomial ℝ) (hG0 : ∀ j, (G j).coeff 0 = 0) (u : Fin s → ℝ)
    (D : ℕ → ℝ) (r K : ℕ) (hrK : r ≤ K) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin s => range (K + 1)),
        (∏ j, G j ^ n j).coeff r * (∏ j, u j ^ n j / ((n j).factorial : ℝ)) * D (∑ j, n j) =
      ∑ k ∈ range (K + 1), ((∑ j, C (u j) * G j) ^ k).coeff r / (k.factorial : ℝ) * D k := by
  set box := Fintype.piFinset (fun _ : Fin s => range (K + 1))
  set A : (Fin s → ℕ) → ℝ := fun n =>
    (∏ j, G j ^ n j).coeff r * (∏ j, u j ^ n j / ((n j).factorial : ℝ)) * D (∑ j, n j)
  -- terms with `Σ n > K` vanish
  have h1 : ∑ n ∈ box, A n = ∑ n ∈ box with (∑ j, n j) ≤ K, A n := by
    rw [Finset.sum_filter_of_ne]
    intro n _ hn
    by_contra hK
    apply hn
    simp only [A]
    rw [coeff_prod_pow_eq_zero G hG0 n r (by omega)]
    simp
  have h2 : ∑ n ∈ box with (∑ j, n j) ≤ K, A n =
      ∑ k ∈ range (K + 1), ∑ n ∈ piAntidiag (univ : Finset (Fin s)) k, A n := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := range (K + 1)) (g := fun n => ∑ j, n j)
      (fun n hn => by simp only [Finset.mem_filter] at hn; exact Finset.mem_range.2 (by omega))]
    refine Finset.sum_congr rfl fun k hk => ?_
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    have hk' : k < K + 1 := Finset.mem_range.1 hk
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Fintype.mem_piFinset, Finset.mem_range,
      box, Finset.mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro hn
      have e : (∑ j, n j) = Finset.univ.sum n := rfl
      refine ⟨⟨fun j => ?_, by omega⟩, hn⟩
      have : n j ≤ ∑ i, n i := Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ j)
      omega
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_pow_eq_sum_piAntidiag, finsetSum_coeff, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mem_piAntidiag] at hn
  have hspec := Nat.multinomial_spec (univ : Finset (Fin s)) n
  rw [hn.1] at hspec
  have hfact : (k.factorial : ℝ) = (∏ j, ((n j).factorial : ℝ)) * (Nat.multinomial univ n : ℝ) := by
    exact_mod_cast hspec.symm
  have hprod : ∏ j, (C (u j) * G j) ^ n j = C (∏ j, u j ^ n j) * ∏ j, G j ^ n j := by
    rw [map_prod]; simp_rw [mul_pow, ← C_pow]; rw [Finset.prod_mul_distrib]
  simp only [A, hn.1]
  rw [hprod, show ((Nat.multinomial univ n : ℕ) : Polynomial ℝ) = C (Nat.multinomial univ n : ℝ) from
    (map_natCast C _).symm, ← mul_assoc, ← C_mul, coeff_C_mul, hfact, Finset.prod_div_distrib]
  have hne : (∏ j, ((n j).factorial : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by positivity
  have hne2 : (Nat.multinomial univ n : ℝ) ≠ 0 := by
    have := Nat.multinomial_pos univ n; positivity
  field_simp

/-- The product of the profiles along the ray `ρ u` (all `u_j > 0`, `ρ > 0`). -/
lemma prod_gammaProfile_ray (b : Fin s → ℝ) (n : Fin s → ℕ) (u : Fin s → ℝ) (hu : ∀ j, 0 < u j)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∏ j, gammaProfile (b j) (n j) (ρ * u j) =
      (∏ j, u j ^ n j / ((n j).factorial : ℝ)) * ρ ^ (∑ j, n j) *
        Real.exp (-((∑ j, b j * u j) * ρ)) := by
  have h1 : ∀ j ∈ (univ : Finset (Fin s)), gammaProfile (b j) (n j) (ρ * u j) =
      (u j ^ n j / ((n j).factorial : ℝ)) * ρ ^ n j * Real.exp (-(b j * u j * ρ)) := by
    intro j _
    rw [gammaProfile_of_pos _ _ (mul_pos hρ (hu j)), mul_pow]
    rw [show b j * (ρ * u j) = b j * u j * ρ by ring]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]

/-- **Lemma 2** (compound geometric sums), polynomial form. -/
theorem compound_coeff_le (hs : 1 ≤ s) (F : Fin s → Polynomial ℝ) (q : Fin s → ℝ)
    (hF : ∀ j, NonnegCoeffs (F j)) (hF0 : ∀ j, (F j).coeff 0 = 0) (hFq : ∀ j, (F j).eval 1 ≤ q j)
    (hq1 : ∀ j, q j < 1) (r K : ℕ) (hr : 1 ≤ r) (hrK : r ≤ K) :
    (∏ j, (C (1 - q j) * ∑ k ∈ range (K + 1), F j ^ k)).coeff r ≤ clockBd s := by
  haveI : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hq0 : ∀ j, 0 ≤ q j := fun j => (eval_one_nonneg (hF j)).trans (hFq j)
  set b : Fin s → ℝ := fun j => 1 / (1 - q j) with hbdef
  have hb1q : ∀ j, b j * (1 - q j) = 1 := fun j => by
    simp only [hbdef]; field_simp [(sub_pos.2 (hq1 j)).ne']
  have hb : ∀ j, 0 < b j := fun j => by simp only [hbdef]; have := hq1 j; positivity
  have hbge : ∀ j, 1 ≤ b j := fun j => by
    simp only [hbdef]; rw [le_div_iff₀ (sub_pos.2 (hq1 j))]; linarith [hq0 j]
  set G : Fin s → Polynomial ℝ := fun j => C (b j) * F j with hGdef
  have hG : ∀ j, NonnegCoeffs (G j) := fun j => (NonnegCoeffs.C' (hb j).le).mul (hF j)
  have hG0 : ∀ j, (G j).coeff 0 = 0 := fun j => by simp [hGdef, hF0 j]
  have hG1 : ∀ j, (G j).eval 1 ≤ b j - 1 := fun j => by
    simp only [hGdef, eval_mul, eval_C]
    have : b j * q j = b j - 1 := by linarith [hb1q j]
    rw [← this]; exact mul_le_mul_of_nonneg_left (hFq j) (hb j).le
  set box := Fintype.piFinset (fun _ : Fin s => range (K + 1)) with hbox
  set c : (Fin s → ℕ) → ℝ := fun n => (∏ j, G j ^ n j).coeff r with hcdef
  have hc : ∀ n, 0 ≤ c n := fun n =>
    (NonnegCoeffs.prod _ fun j _ => (hG j).pow (n j)) r
  -- Step 1: the coefficient as a sum over the box
  have hT : (∏ j, (C (1 - q j) * ∑ k ∈ range (K + 1), F j ^ k)).coeff r =
      ∑ n ∈ box, c n * ∏ j, (1 / b j ^ (n j + 1)) := by
    have hfac : ∀ j, C (1 - q j) * ∑ k ∈ range (K + 1), F j ^ k =
        ∑ k ∈ range (K + 1), C (1 / b j ^ (k + 1)) * G j ^ k := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hGdef, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
      congr 2
      have hbne : b j ≠ 0 := (hb j).ne'
      rw [pow_succ]
      field_simp
      linarith [hb1q j]
    simp_rw [hfac]
    rw [Finset.prod_univ_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, mul_comm]
  -- Step 2: the functions on `ℝ^s`
  set fR : (Fin s → ℝ) → ℝ := fun x => ∑ n ∈ box, c n * ∏ j, gammaProfile (b j) (n j) (x j)
    with hfRdef
  set gR : (Fin s → ℝ) → ℝ := fun x => ∏ j, gammaProfile 1 0 (x j) with hgRdef
  have hfR_nn : ∀ x, 0 ≤ fR x := fun x =>
    Finset.sum_nonneg fun n _ => mul_nonneg (hc n)
      (Finset.prod_nonneg fun j _ => gammaProfile_nonneg _ _ _)
  have hgR_nn : ∀ x, 0 ≤ gR x := fun x => Finset.prod_nonneg fun j _ => gammaProfile_nonneg _ _ _
  have hprodint : ∀ (b' : Fin s → ℝ), (∀ j, 0 < b' j) → ∀ n : Fin s → ℕ,
      Integrable (fun x : Fin s → ℝ => ∏ j, gammaProfile (b' j) (n j) (x j)) := by
    intro b' hb' n
    exact Integrable.fintype_prod (f := fun j => gammaProfile (b' j) (n j))
      (fun j => integrable_gammaProfile (hb' j) (n j))
  have hfR_int : Integrable fR :=
    integrable_finset_sum _ fun n _ => (hprodint b hb n).const_mul (c n)
  have hgR_int : Integrable gR := hprodint (fun _ => 1) (fun _ => one_pos) (fun _ => 0)
  have hfR_meas : Measurable fun x => ENNReal.ofReal (fR x) :=
    (Finset.measurable_sum _ fun n _ => measurable_const.mul
      (Finset.measurable_prod _ fun j _ =>
        (measurable_gammaProfile _ _).comp (measurable_pi_apply j))).ennreal_ofReal
  have hgR_meas : Measurable fun x => ENNReal.ofReal (gR x) :=
    (Finset.measurable_prod _ fun j _ =>
        (measurable_gammaProfile _ _).comp (measurable_pi_apply j)).ennreal_ofReal
  have hIf : ∫⁻ x, ENNReal.ofReal (fR x) = ENNReal.ofReal (∑ n ∈ box, c n * ∏ j, (1 / b j ^ (n j + 1))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfR_int (Filter.Eventually.of_forall hfR_nn)]
    congr 1
    rw [hfRdef, integral_finset_sum _ fun n _ => (hprodint b hb n).const_mul (c n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod]
    simp_rw [integral_gammaProfile (hb _)]
  have hIg : ∫⁻ x, ENNReal.ofReal (gR x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgR_int (Filter.Eventually.of_forall hgR_nn)]
    rw [hgRdef, integral_fintype_prod_volume_eq_prod]
    simp_rw [integral_gammaProfile one_pos]
    simp
  -- Step 3: comparison along rays
  have hray : ∀ u : Metric.sphere (0 : Fin s → ℝ) 1,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ (Fin s → ℝ) - 1)) *
          ENNReal.ofReal (fR (ρ • (u : Fin s → ℝ))) ≤
        ENNReal.ofReal (clockBd s) * ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (Module.finrank ℝ (Fin s → ℝ) - 1)) *
            ENNReal.ofReal (gR (ρ • (u : Fin s → ℝ))) := by
    intro u
    rw [Module.finrank_fin_fun]
    by_cases hpos : ∀ j, 0 < (u : Fin s → ℝ) j
    · set v : Fin s → ℝ := (u : Fin s → ℝ) with hv
      set X : ℝ := ∑ j, v j with hX
      set Y : ℝ := ∑ j, b j * v j with hY
      have hX0 : 0 < X := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
      have hY0 : 0 < Y := Finset.sum_pos (fun j _ => mul_pos (hb j) (hpos j)) Finset.univ_nonempty
      have hf_ray : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (fR (ρ • v)) =
          ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (∑ n ∈ box,
            (c n * ∏ j, v j ^ n j / ((n j).factorial : ℝ)) * ρ ^ (∑ j, n j) * Real.exp (-(Y * ρ))) := by
        intro ρ hρ
        congr 2
        simp only [hfRdef, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [prod_gammaProfile_ray b n v hpos hρ]
        ring
      have hg_ray : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (gR (ρ • v)) =
          ENNReal.ofReal (ρ ^ (s - 1) * Real.exp (-(X * ρ))) := by
        intro ρ hρ
        rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hρ) _)]
        congr 2
        simp only [hgRdef, Pi.smul_apply, smul_eq_mul]
        rw [prod_gammaProfile_ray (fun _ => 1) (fun _ => 0) v hpos hρ]
        simp [hX]
      rw [setLIntegral_congr_fun measurableSet_Ioi hf_ray, setLIntegral_congr_fun measurableSet_Ioi hg_ray,
        lintegral_radial_sum box _ (fun n _ => mul_nonneg (hc n)
          (Finset.prod_nonneg fun j _ => by have := hpos j; positivity)) _ hY0,
        lintegral_pow_mul_exp _ hX0, ← ENNReal.ofReal_mul (clockBd_nonneg s)]
      apply ENNReal.ofReal_le_ofReal
      -- the algebraic inequality
      have hmult := box_sum_eq_multinomial G hG0 v
        (fun k => ((s - 1 + k).factorial : ℝ) / Y ^ (s - 1 + k + 1)) r K hrK
      set H : Polynomial ℝ := ∑ j, C (v j) * G j with hH
      have hHnn : NonnegCoeffs H :=
        NonnegCoeffs.sum _ fun j _ => (NonnegCoeffs.C' (hpos j).le).mul (hG j)
      have hH0 : H.coeff 0 = 0 := by simp [hH, finsetSum_coeff, coeff_C_mul, hG0]
      set Cc : ℝ := ∑ j, v j * (b j - 1) with hCc
      have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hpos j).le (by linarith [hbge j])
      have hH1 : H.eval 1 ≤ Cc := by
        simp only [hH, eval_finset_sum, eval_mul, eval_C, hCc]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hG1 j) (hpos j).le
      have hXC : X + Cc = Y := by
        simp only [hX, hCc, hY, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hpw := pointwise_bound s r K hs hr X Cc hX0 hCc0 H hHnn hH0 hH1
      rw [hXC] at hpw
      have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
      calc ∑ n ∈ box, (c n * ∏ j, v j ^ n j / ((n j).factorial : ℝ)) *
            (((s - 1 + ∑ j, n j).factorial : ℝ) / Y ^ (s - 1 + ∑ j, n j + 1))
          = ∑ k ∈ range (K + 1), (H ^ k).coeff r / (k.factorial : ℝ) *
              (((s - 1 + k).factorial : ℝ) / Y ^ (s - 1 + k + 1)) := by
            rw [← hmult]
        _ = ∑ k ∈ range (K + 1), (H ^ k).coeff r *
              (((s - 1 + k).factorial : ℝ) / ((k.factorial : ℝ) * Y ^ (s + k))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [show s - 1 + k + 1 = s + k by omega]
            have : (k.factorial : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ clockBd s * (((s - 1).factorial : ℝ) / X ^ s) := hpw
        _ = clockBd s * (((s - 1).factorial : ℝ) / X ^ (s - 1 + 1)) := by rw [hs1]
    · push_neg at hpos
      obtain ⟨j0, hj0⟩ := hpos
      have hzero : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) *
          ENNReal.ofReal (fR (ρ • (u : Fin s → ℝ))) = 0 := by
        intro ρ hρ
        have : fR (ρ • (u : Fin s → ℝ)) = 0 := by
          simp only [hfRdef, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun n _ => ?_
          rw [Finset.prod_eq_zero (Finset.mem_univ j0)
            (gammaProfile_of_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hρ) hj0)), mul_zero]
        rw [this, ENNReal.ofReal_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
      exact bot_le
  have hmain := lintegral_le_of_radial (volume : Measure (Fin s → ℝ)) hfR_meas hgR_meas
    (ENNReal.ofReal (clockBd s)) ENNReal.ofReal_ne_top hray
  rw [hIf, hIg, mul_one, ENNReal.ofReal_le_ofReal_iff (clockBd_nonneg s)] at hmain
  rw [hT]; exact hmain

end Assembly

end LeanProofs
