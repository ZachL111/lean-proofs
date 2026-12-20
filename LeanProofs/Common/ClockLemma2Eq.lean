import LeanProofs.Common.ClockLemma2Ray

/-!
# The equality case of Lemma 2 of `graph-hunt-2/one-tick`

`compound_coeff_eq`: under the hypotheses of `compound_coeff_le`, if
`[z^r] ∏_j (1 - q_j) Σ_{k ≤ K} F_j^k = B_s` then every `q_j = 1/(s+1)` and every `F_j = q_j X^r`
(the paper: every `q_j = 1/(s+1)` and every `ν_j` is the point mass at `r`).

Route (the paper uses that the simplex has full support): if the radial inequality `l2ray_le` is strict
along one positive direction `v0`, it is strict, with a uniform margin `ε`, on an open cone of directions around
`v0` (continuity and homogeneity of `l2ray`); adding `ε · gR · 1_cone` to the integrand in
`lintegral_le_of_radial` then gives a strict inequality, because a nonempty open set has positive Lebesgue
measure (`compound_coeff_lt_of_ray`). So equality forces equality along every positive direction, and
`l2ray_eq_imp` at the directions `1` and `1 + e_i` gives the conclusion.
-/

open MeasureTheory Set Real Polynomial Finset
open scoped ENNReal

namespace LeanProofs

section Integrals

variable {s : ℕ} {F : Fin s → Polynomial ℝ} {q : Fin s → ℝ}

/-- The integrand of Lemma 2 on `ℝ^s`. -/
noncomputable def l2fR (F : Fin s → Polynomial ℝ) (q : Fin s → ℝ) (r K : ℕ) (x : Fin s → ℝ) : ℝ :=
  ∑ n ∈ l2box s K, l2c F q r n * ∏ j, gammaProfile (l2b q j) (n j) (x j)

/-- The comparison density `∏_j 1_{x_j > 0} e^{-x_j}`. -/
noncomputable def l2gR (x : Fin s → ℝ) : ℝ := ∏ j, gammaProfile 1 0 (x j)

lemma l2fR_nonneg (h : L2Hyp s F q) (r K : ℕ) (x : Fin s → ℝ) : 0 ≤ l2fR F q r K x :=
  Finset.sum_nonneg fun n _ => mul_nonneg (h.c_nonneg r n)
    (Finset.prod_nonneg fun j _ => gammaProfile_nonneg _ _ _)

lemma l2gR_nonneg (x : Fin s → ℝ) : 0 ≤ l2gR x :=
  Finset.prod_nonneg fun j _ => gammaProfile_nonneg _ _ _

lemma measurable_l2fR (r K : ℕ) : Measurable (l2fR F q r K) :=
  Finset.measurable_sum _ fun n _ => measurable_const.mul
    (Finset.measurable_prod _ fun j _ => (measurable_gammaProfile _ _).comp (measurable_pi_apply j))

lemma measurable_l2gR : Measurable (l2gR (s := s)) :=
  Finset.measurable_prod _ fun j _ => (measurable_gammaProfile _ _).comp (measurable_pi_apply j)

lemma integrable_prod_gammaProfile (b' : Fin s → ℝ) (hb' : ∀ j, 0 < b' j) (n : Fin s → ℕ) :
    Integrable (fun x : Fin s → ℝ => ∏ j, gammaProfile (b' j) (n j) (x j)) :=
  Integrable.fintype_prod (f := fun j => gammaProfile (b' j) (n j))
    (fun j => integrable_gammaProfile (hb' j) (n j))

/-- `∫ fR` is the coefficient of Lemma 2. -/
lemma lintegral_l2fR (h : L2Hyp s F q) (r K : ℕ) :
    ∫⁻ x, ENNReal.ofReal (l2fR F q r K x) =
      ENNReal.ofReal ((∏ j, (C (1 - q j) * ∑ k ∈ range (K + 1), F j ^ k)).coeff r) := by
  have hint : Integrable (l2fR F q r K) :=
    integrable_finset_sum _ fun n _ => (integrable_prod_gammaProfile _ h.b_pos n).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (l2fR_nonneg h r K))]
  congr 1
  have hT : (∏ j, (C (1 - q j) * ∑ k ∈ range (K + 1), F j ^ k)).coeff r =
      ∑ n ∈ l2box s K, l2c F q r n * ∏ j, (1 / l2b q j ^ (n j + 1)) := by
    have hfac : ∀ j, C (1 - q j) * ∑ k ∈ range (K + 1), F j ^ k =
        ∑ k ∈ range (K + 1), C (1 / l2b q j ^ (k + 1)) * l2G F q j ^ k := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [l2G, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
      congr 2
      have hbne : l2b q j ≠ 0 := (h.b_pos j).ne'
      rw [pow_succ]
      field_simp
      linarith [h.b_one_sub j]
    simp_rw [hfac]
    rw [Finset.prod_univ_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, mul_comm]
    rfl
  rw [hT]
  simp only [l2fR]
  rw [integral_finsetSum _ fun n _ => (integrable_prod_gammaProfile _ h.b_pos n).const_mul _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_gammaProfile (h.b_pos _)]

lemma lintegral_l2gR : ∫⁻ x, ENNReal.ofReal (l2gR (s := s) x) = 1 := by
  have hint : Integrable (l2gR (s := s)) :=
    integrable_prod_gammaProfile (fun _ => 1) (fun _ => one_pos) (fun _ => 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall l2gR_nonneg)]
  simp only [l2gR]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_gammaProfile one_pos]
  simp

/-- The radial integral of `fR` along a positive direction. -/
lemma ray_l2fR (h : L2Hyp s F q) (r K : ℕ) (v : Fin s → ℝ) (hv : ∀ j, 0 < v j) (hs : 1 ≤ s) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (l2fR F q r K (ρ • v)) =
      ENNReal.ofReal (l2ray F q r K v) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  set Y : ℝ := ∑ j, l2b q j * v j with hY
  have hY0 : 0 < Y := Finset.sum_pos (fun j _ => mul_pos (h.b_pos j) (hv j)) Finset.univ_nonempty
  have hf_ray : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (l2fR F q r K (ρ • v)) =
      ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (∑ n ∈ l2box s K,
        (l2c F q r n * ∏ j, v j ^ n j / ((n j).factorial : ℝ)) * ρ ^ (∑ j, n j) * Real.exp (-(Y * ρ))) := by
    intro ρ hρ
    congr 2
    simp only [l2fR, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [prod_gammaProfile_ray (l2b q) n v hv hρ]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hf_ray,
    lintegral_radial_sum (l2box s K) _ (fun n _ => mul_nonneg (h.c_nonneg r n)
      (Finset.prod_nonneg fun j _ => by have := hv j; positivity)) _ hY0]
  rfl

/-- The radial integral of `gR` along a positive direction. -/
lemma ray_l2gR (v : Fin s → ℝ) (hv : ∀ j, 0 < v j) (hs : 1 ≤ s) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (l2gR (ρ • v)) =
      ENNReal.ofReal (((s - 1).factorial : ℝ) / (∑ j, v j) ^ s) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hX0 : 0 < ∑ j, v j := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have hg_ray : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (l2gR (ρ • v)) =
      ENNReal.ofReal (ρ ^ (s - 1) * Real.exp (-((∑ j, v j) * ρ))) := by
    intro ρ hρ
    rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hρ) _)]
    congr 2
    simp only [l2gR, Pi.smul_apply, smul_eq_mul]
    rw [prod_gammaProfile_ray (fun _ => 1) (fun _ => 0) v hv hρ]
    simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hg_ray, lintegral_pow_mul_exp _ hX0,
    show s - 1 + 1 = s by omega]

/-- Off the open orthant the radial integral of `fR` vanishes. -/
lemma ray_l2fR_zero (r K : ℕ) (u : Fin s → ℝ) (hu : ∃ j, u j ≤ 0) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (l2fR F q r K (ρ • u)) = 0 := by
  obtain ⟨j0, hj0⟩ := hu
  have hzero : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) *
      ENNReal.ofReal (l2fR F q r K (ρ • u)) = 0 := by
    intro ρ hρ
    have : l2fR F q r K (ρ • u) = 0 := by
      simp only [l2fR, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ j0)
        (gammaProfile_of_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hρ) hj0)), mul_zero]
    rw [this, ENNReal.ofReal_zero, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]

end Integrals

section Strict

variable {s : ℕ} {F : Fin s → Polynomial ℝ} {q : Fin s → ℝ}

lemma isOpen_posOrthant : IsOpen {x : Fin s → ℝ | ∀ j, 0 < x j} := by
  have : {x : Fin s → ℝ | ∀ j, 0 < x j} = ⋂ j, (fun x : Fin s → ℝ => x j) ⁻¹' Ioi 0 := by
    ext x; simp
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j)

/-- **Strictness.** If the radial inequality is strict along one positive direction, Lemma 2 is strict. -/
theorem compound_coeff_lt_of_ray (hs : 1 ≤ s) (h : L2Hyp s F q) (r K : ℕ) (hr : 1 ≤ r) (hrK : r ≤ K)
    (v0 : Fin s → ℝ) (hv0 : ∀ j, 0 < v0 j)
    (hlt : l2ray F q r K v0 < clockBd s * (((s - 1).factorial : ℝ) / (∑ j, v0 j) ^ s)) :
    (∏ j, (C (1 - q j) * ∑ k ∈ range (K + 1), F j ^ k)).coeff r < clockBd s := by
  classical
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  set B := clockBd s with hBdef
  have hB0 : 0 ≤ B := clockBd_nonneg s
  set P : Set (Fin s → ℝ) := {x | ∀ j, 0 < x j} with hPdef
  set Φ : (Fin s → ℝ) → ℝ := fun x => l2ray F q r K x * (∑ j, x j) ^ s with hΦdef
  have hX0 : 0 < ∑ j, v0 j := Finset.sum_pos (fun j _ => hv0 j) Finset.univ_nonempty
  set A0 : ℝ := ((s - 1).factorial : ℝ) / (∑ j, v0 j) ^ s with hA0
  have hA0pos : 0 < A0 := by positivity
  set ε : ℝ := (B * A0 - l2ray F q r K v0) / (2 * A0) with hεdef
  have hε : 0 < ε := by
    rw [hεdef]; apply div_pos <;> [linarith; positivity]
  set cone : Set (Fin s → ℝ) := P ∩ Φ ⁻¹' Iio ((B - ε) * ((s - 1).factorial : ℝ)) with hcone
  have hΦcont : ContinuousOn Φ P :=
    (continuousOn_l2ray hs h r K).mul (Continuous.continuousOn (by fun_prop))
  have hopen : IsOpen cone := hΦcont.isOpen_inter_preimage isOpen_posOrthant isOpen_Iio
  have hmeas : MeasurableSet cone := hopen.measurableSet
  have hv0cone : v0 ∈ cone := by
    refine ⟨hv0, ?_⟩
    show l2ray F q r K v0 * (∑ j, v0 j) ^ s < (B - ε) * ((s - 1).factorial : ℝ)
    have h1 : l2ray F q r K v0 < (B - ε) * A0 := by
      have : ε * (2 * A0) = B * A0 - l2ray F q r K v0 := by
        rw [hεdef]; field_simp
      nlinarith
    have h2 : (B - ε) * ((s - 1).factorial : ℝ) = (B - ε) * A0 * (∑ j, v0 j) ^ s := by
      rw [hA0]; field_simp
    rw [h2]
    exact mul_lt_mul_of_pos_right h1 (by positivity)
  -- scale invariance of the cone
  have hscale : ∀ (u : Fin s → ℝ) {ρ : ℝ}, 0 < ρ → (ρ • u ∈ cone ↔ u ∈ cone) := by
    intro u ρ hρ
    have hP : ρ • u ∈ P ↔ u ∈ P := by
      simp only [hPdef, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
      exact forall_congr' fun j => ⟨fun hj => pos_of_mul_pos_right hj hρ.le, fun hj => mul_pos hρ hj⟩
    have hΦ : Φ (ρ • u) = Φ u := by
      simp only [hΦdef]
      rw [← l2ray_smul r K u hρ hs]
      have : ∑ j, (ρ • u) j = ρ * ∑ j, u j := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [this, mul_pow]; ring
    simp only [hcone, Set.mem_inter_iff, Set.mem_preimage, hΦ, hP]
  -- the enlarged integrand
  set hR : (Fin s → ℝ) → ℝ≥0∞ := cone.indicator fun x => ENNReal.ofReal (l2gR x) with hhR
  have hRmeas : Measurable hR := (measurable_l2gR.ennreal_ofReal).indicator hmeas
  set f' : (Fin s → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (l2fR F q r K x) + ENNReal.ofReal ε * hR x
    with hf'
  have hfmeas : Measurable fun x => ENNReal.ofReal (l2fR F q r K x) := (measurable_l2fR r K).ennreal_ofReal
  have hf'meas : Measurable f' := hfmeas.add (measurable_const.mul hRmeas)
  have hgmeas : Measurable fun x => ENNReal.ofReal (l2gR (s := s) x) := measurable_l2gR.ennreal_ofReal
  -- the radial comparison
  have hray : ∀ u : Metric.sphere (0 : Fin s → ℝ) 1,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ (Fin s → ℝ) - 1)) * f' (ρ • (u : Fin s → ℝ)) ≤
        ENNReal.ofReal B * ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (Module.finrank ℝ (Fin s → ℝ) - 1)) *
            ENNReal.ofReal (l2gR (ρ • (u : Fin s → ℝ))) := by
    intro u
    rw [Module.finrank_fin_fun]
    set w : Fin s → ℝ := (u : Fin s → ℝ)
    have hsplit : ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * f' (ρ • w) =
        (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (l2fR F q r K (ρ • w))) +
          ENNReal.ofReal ε * ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) *
            (if w ∈ cone then ENNReal.ofReal (l2gR (ρ • w)) else 0) := by
      have hm1 : Measurable fun ρ : ℝ => ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (l2fR F q r K (ρ • w)) :=
        (measurable_id.pow_const _).ennreal_ofReal.mul (hfmeas.comp (measurable_id.smul_const w))
      have hpt : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (s - 1)) * f' (ρ • w) =
          ENNReal.ofReal (ρ ^ (s - 1)) * ENNReal.ofReal (l2fR F q r K (ρ • w)) +
            ENNReal.ofReal ε * (ENNReal.ofReal (ρ ^ (s - 1)) *
              (if w ∈ cone then ENNReal.ofReal (l2gR (ρ • w)) else 0)) := by
        intro ρ hρ
        have hind : hR (ρ • w) = if w ∈ cone then ENNReal.ofReal (l2gR (ρ • w)) else 0 := by
          simp only [hhR, Set.indicator_apply, hscale w hρ]
        simp only [hf', hind]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_add_left hm1, lintegral_const_mul']
      exact ENNReal.ofReal_ne_top
    rw [hsplit]
    by_cases hpos : ∀ j, 0 < w j
    · rw [ray_l2fR h r K w hpos hs, ray_l2gR w hpos hs]
      have hle := l2ray_le hs h r K hr hrK w hpos
      have hX : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
      set A : ℝ := ((s - 1).factorial : ℝ) / (∑ j, w j) ^ s with hA
      have hApos : 0 < A := by positivity
      have hl0 : 0 ≤ l2ray F q r K w := by
        unfold l2ray
        refine Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg (h.c_nonneg r n)
          (Finset.prod_nonneg fun j _ => by have := hpos j; positivity)) ?_
        have : 0 < ∑ j, l2b q j * w j :=
          Finset.sum_pos (fun j _ => mul_pos (h.b_pos j) (hpos j)) Finset.univ_nonempty
        positivity
      by_cases hw : w ∈ cone
      · simp only [hw, if_true]
        rw [ray_l2gR w hpos hs, ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add hl0 (by positivity),
          ← ENNReal.ofReal_mul hB0]
        apply ENNReal.ofReal_le_ofReal
        have hc : l2ray F q r K w * (∑ j, w j) ^ s < (B - ε) * ((s - 1).factorial : ℝ) := hw.2
        have h2 : (B - ε) * ((s - 1).factorial : ℝ) = (B - ε) * A * (∑ j, w j) ^ s := by
          rw [hA]; field_simp
        rw [h2] at hc
        have := lt_of_mul_lt_mul_right hc (by positivity)
        linarith
      · simp only [hw, if_false, mul_zero, lintegral_zero, add_zero]
        rw [← ENNReal.ofReal_mul hB0]
        exact ENNReal.ofReal_le_ofReal hle
    · push Not at hpos
      have hw : w ∉ cone := fun hc => by
        obtain ⟨j, hj⟩ := hpos; exact absurd (hc.1 j) (not_lt.2 hj)
      simp only [hw, if_false, mul_zero, lintegral_zero, add_zero]
      rw [ray_l2fR_zero r K w hpos]
      exact bot_le
  have hmain := lintegral_le_of_radial (volume : Measure (Fin s → ℝ)) hf'meas hgmeas
    (ENNReal.ofReal B) ENNReal.ofReal_ne_top hray
  rw [lintegral_l2gR, mul_one] at hmain
  have hsum : ∫⁻ x, f' x = (∫⁻ x, ENNReal.ofReal (l2fR F q r K x)) + ENNReal.ofReal ε * ∫⁻ x, hR x := by
    rw [hf', lintegral_add_left hfmeas, lintegral_const_mul _ hRmeas]
  rw [hsum, lintegral_l2fR h r K] at hmain
  -- `∫ hR > 0`
  have hIpos : 0 < ∫⁻ x, hR x := by
    rw [hhR, lintegral_indicator hmeas, setLIntegral_pos_iff hgmeas]
    have hsupp : cone ⊆ Function.support (fun x => ENNReal.ofReal (l2gR (s := s) x)) ∩ cone := by
      intro x hx
      refine ⟨?_, hx⟩
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      unfold l2gR
      refine Finset.prod_pos fun j _ => ?_
      rw [gammaProfile_of_pos _ _ (hx.1 j)]
      simp [Real.exp_pos]
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨v0, hv0cone⟩) (measure_mono hsupp)
  have hne : ENNReal.ofReal ε * ∫⁻ x, hR x ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 hε).ne' hIpos.ne'
  have hlt' := lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.ofReal_ne_top hne) hmain
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlt').1

/-- **Equality case of Lemma 2** (paper: equality holds precisely if every `q_j = 1/(s+1)` and every `ν_j`
is the point mass at `r`). -/
theorem compound_coeff_eq (hs : 1 ≤ s) (h : L2Hyp s F q) (r K : ℕ) (hr : 1 ≤ r) (hrK : r ≤ K)
    (heq : (∏ j, (C (1 - q j) * ∑ k ∈ range (K + 1), F j ^ k)).coeff r = clockBd s) :
    ∀ j, q j = 1 / ((s : ℝ) + 1) ∧ F j = C (1 / ((s : ℝ) + 1)) * Polynomial.X ^ r := by
  have hall : ∀ v : Fin s → ℝ, (∀ j, 0 < v j) →
      (∀ j, F j = C (q j) * Polynomial.X ^ r) ∧ ∑ j, v j * (l2b q j - 1) = (∑ j, v j) / s := by
    intro v hv
    refine l2ray_eq_imp hs h r K hr hrK v hv ?_
    by_contra hne
    have hlt := lt_of_le_of_ne (l2ray_le hs h r K hr hrK v hv) hne
    have := compound_coeff_lt_of_ray hs h r K hr hrK v hv hlt
    linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hb : ∀ i, l2b q i - 1 = 1 / s := by
    intro i
    have h1 := (hall (fun _ => 1) (fun _ => one_pos)).2
    have h2 := (hall (fun j => if j = i then 2 else 1) (fun j => by split_ifs <;> norm_num)).2
    have e2 : ∑ j, (if j = i then (2 : ℝ) else 1) * (l2b q j - 1) =
        ∑ j, (1 : ℝ) * (l2b q j - 1) + (l2b q i - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]]
      ring
    have e3 : ∑ j : Fin s, (if j = i then (2 : ℝ) else 1) = ∑ _j : Fin s, (1 : ℝ) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]]
      ring
    rw [e2, e3] at h2
    rw [add_div] at h2
    linarith
  intro j
  have hqj : q j = 1 / ((s : ℝ) + 1) := by
    have := hb j
    unfold l2b at this
    have h1q : 0 < 1 - q j := sub_pos.2 (h.lt_one j)
    field_simp at this
    field_simp
    linarith
  refine ⟨hqj, ?_⟩
  rw [(hall (fun _ => 1) (fun _ => one_pos)).1 j, hqj]

end Strict

end LeanProofs
