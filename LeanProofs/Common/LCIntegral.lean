import LeanProofs.Common.LCIntegralJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The local contraction claim, Step 5: the integrals `I`, `A` and the function `R` (RP lines 630-667)

* `Rfun p r = [(r I(r))^{q_*} + ((1-r) I(1-r))^{q_*}]^{p+1}`, `B = 1/p`; `Rfun_gt_one` (`R > 1` on `(0,1)`,
  line 666), `continuousOn_Rfun`, `Rfun_symm`, `exists_r0` (`(1-r_0) R(r_0) > 1` for some `r_0 ∈ (0,1/2)`,
  line 667; `r_0 = κ^{2/ν_*}` with `κ = 1/(4(B+1)(2+2/ν_*))`).
* `Kfun C z = Cz/(1+z)`, `Aint C B ζ = ∫_0^ζ K^B`; `Aint_eq` (the substitution `z = λu`, line 656:
  `A(λ) = λ K(λ)^B I(λ/(1+λ))`); `exists_weights` (the weights `z_i` of line 632).
-/

open Real intervalIntegral MeasureTheory Set Filter Topology

namespace LeanProofs.FinAnalysis.LC

/-- `R(r) = [(r I(r))^{q_*} + ((1-r) I(1-r))^{q_*}]^{p+1}` with `B = 1/p`, `q_* = p/(p+1)` (line 658). -/
noncomputable def Rfun (p r : ℝ) : ℝ :=
  ((r * Iint (1 / p) r) ^ (p / (p + 1)) + ((1 - r) * Iint (1 / p) (1 - r)) ^ (p / (p + 1))) ^ (p + 1)

theorem Rfun_symm (p r : ℝ) : Rfun p (1 - r) = Rfun p r := by
  unfold Rfun; rw [sub_sub_cancel, add_comm]

/-- Line 664: `(r I(r))^{q_*} > r exp(ν_* [(1-r)/r log(1-r) - log r])`. -/
theorem term_gt {p r : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hr1 : r < 1) :
    r * Real.exp (1 / (p + 1) * ((1 - r) / r * Real.log (1 - r) - Real.log r)) <
      (r * Iint (1 / p) r) ^ (p / (p + 1)) := by
  have hI := exp_lt_Iint (B := 1 / p) (by positivity) hr0 hr1
  set c := (1 - r) / r * Real.log (1 - r) with hc
  have hq : 0 < p / (p + 1) := by positivity
  have h1 : (r * Real.exp (1 / p * c)) ^ (p / (p + 1)) < (r * Iint (1 / p) r) ^ (p / (p + 1)) :=
    Real.rpow_lt_rpow (by positivity) (mul_lt_mul_of_pos_left hI hr0) hq
  refine lt_of_eq_of_lt ?_ h1
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hr0.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [show ∀ X : ℝ, r * Real.exp X = Real.exp (Real.log r + X) from fun X => by
    rw [Real.exp_add, Real.exp_log hr0]]
  congr 1
  field_simp
  ring

/-- Lines 664-666: `R(r)^{ν_*} > 1`, i.e. the bracket exceeds `1`. -/
theorem bracket_gt_one {p r : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hr1 : r < 1) :
    1 < (r * Iint (1 / p) r) ^ (p / (p + 1)) + ((1 - r) * Iint (1 / p) (1 - r)) ^ (p / (p + 1)) := by
  have h1 := term_gt hp hr0 hr1
  have h2 := term_gt hp (r := 1 - r) (by linarith) (by linarith)
  rw [sub_sub_cancel] at h2
  set x := 1 / (p + 1) * ((1 - r) / r * Real.log (1 - r) - Real.log r)
  set y := 1 / (p + 1) * (r / (1 - r) * Real.log r - Real.log (1 - r))
  have hconv := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) hr0.le (by linarith : (0:ℝ) ≤ 1 - r)
    (by ring : r + (1 - r) = 1)
  simp only [smul_eq_mul] at hconv
  have hzero : r * x + (1 - r) * y = 0 := by
    have : (1 : ℝ) - r ≠ 0 := by linarith
    simp only [x, y]; field_simp; ring
  rw [hzero, Real.exp_zero] at hconv
  linarith

/-- Line 666: `R(r) > 1` on `(0,1)`. -/
theorem Rfun_gt_one {p r : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hr1 : r < 1) : 1 < Rfun p r :=
  Real.one_lt_rpow (bracket_gt_one hp hr0 hr1) (by linarith)

/-- `I` is continuous on `(0,1)`. -/
theorem continuousOn_Iint {B : ℝ} (hB : 0 ≤ B) : ContinuousOn (Iint B) (Ioo 0 1) := by
  intro r₀ hr₀
  apply ContinuousAt.continuousWithinAt
  set δ := (1 - r₀) / 2 with hδ
  have hδ0 : 0 < δ := by have := hr₀.2; simp only [hδ]; linarith
  set F : ℝ → ℝ → ℝ := fun r u => (max u 0 / max (1 - r + r * u) δ) ^ B with hF
  have hFc : Continuous (Function.uncurry F) := by
    apply Continuous.rpow_const _ (fun _ => Or.inr hB)
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x; exact (lt_of_lt_of_le hδ0 (le_max_right _ _)).ne'
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hFc 0 1
  apply (hcont.continuousAt (x := r₀)).congr
  have hnhd : Ioo 0 (1 - δ) ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 (by have := hr₀.2; simp only [hδ]; linarith)
  filter_upwards [hnhd] with r hr
  unfold Iint
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  simp only [hF]
  rw [max_eq_left hu.1, max_eq_left (by nlinarith [hr.1, hr.2, hu.1])]

theorem continuousOn_Rfun {p : ℝ} (hp : 0 < p) : ContinuousOn (Rfun p) (Ioo 0 1) := by
  have hI := continuousOn_Iint (B := 1 / p) (by positivity)
  have hI' : ContinuousOn (fun r => Iint (1 / p) (1 - r)) (Ioo 0 1) :=
    hI.comp (by fun_prop) (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  unfold Rfun
  apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr (by linarith))
  apply ContinuousOn.add
  · exact (continuousOn_id.mul hI).rpow_const (fun _ _ => Or.inr (by positivity))
  · exact ((continuousOn_const.sub continuousOn_id).mul hI').rpow_const (fun _ _ => Or.inr (by positivity))

/-- `I(r) ≥ ∫_0^1 u^B du = 1/(1+B)` (line 666). -/
theorem Iint_ge {B r : ℝ} (hB : 0 < B) (hr0 : 0 ≤ r) (hr1 : r < 1) : 1 / (B + 1) ≤ Iint B r := by
  have hpow : ∫ u in (0:ℝ)..1, u ^ B = 1 / (B + 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    rw [Real.one_rpow, Real.zero_rpow (by linarith)]; ring
  rw [← hpow]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.rpow_const (fun _ _ => Or.inr hB.le))
  · exact intervalIntegrable_integrand hB.le hr0 hr1
  · intro u hu
    have hd := den_pos hr1 hr0 hu.1
    apply Real.rpow_le_rpow hu.1 _ hB.le
    rw [le_div_iff₀ hd]
    have : 1 - r + r * u ≤ 1 := by nlinarith [hu.2]
    nlinarith [hu.1]

theorem Iint_pos {B r : ℝ} (hB : 0 < B) (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < Iint B r :=
  lt_of_lt_of_le (by positivity) (Iint_ge hB hr0 hr1)

/-- Line 667: there is `r_0 ∈ (0, 1/2)` with `(1 - r_0) R(r_0) > 1`. -/
theorem exists_r0 {p : ℝ} (hp : 0 < p) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 2 ∧ 1 < (1 - r₀) * Rfun p r₀ := by
  set ν := 1 / (p + 1) with hν
  set q := p / (p + 1) with hq
  set B := 1 / p with hB
  have hν0 : 0 < ν := by positivity
  have hν1 : ν < 1 := by rw [hν, div_lt_one (by linarith)]; linarith
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; linarith
  have hqν : q + ν = 1 := by rw [hq, hν]; field_simp
  have hB0 : 0 < B := by positivity
  set κ := 1 / (4 * (B + 1) * (2 + 2 / ν)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 16 := by
    rw [hκ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : 2 ≤ 2 / ν := by rw [le_div_iff₀ hν0]; linarith
    have h3 : (1:ℝ) ≤ B + 1 := by linarith
    nlinarith
  set r := κ ^ (2 / ν) with hr
  have hr0 : 0 < r := by positivity
  have hrκ : r ≤ κ := by
    rw [hr]; apply Real.rpow_le_self_of_le_one hκ0.le (by linarith)
    rw [le_div_iff₀ hν0]; linarith
  have hr12 : r < 1 / 2 := by linarith
  have hrhalf : r ^ (ν / 2) = κ := by
    rw [hr, ← Real.rpow_mul hκ0.le, show 2 / ν * (ν / 2) = 1 by field_simp, Real.rpow_one]
  refine ⟨r, hr0, hr12, ?_⟩
  -- lower bounds for the two terms
  have hT1 : (r / (B + 1)) ^ q ≤ (r * Iint B r) ^ q := by
    apply Real.rpow_le_rpow (by positivity) _ hq0.le
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (Iint_ge hB0 hr0.le (by linarith)) hr0.le
  have hT2 : 1 - r + ν * (r * Real.log r) ≤ ((1 - r) * Iint B (1 - r)) ^ q := by
    have h := term_gt hp (r := 1 - r) (by linarith) (by linarith)
    rw [sub_sub_cancel] at h
    have hlog1 : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hmono : Real.exp (ν * (r / (1 - r) * Real.log r)) ≤
        Real.exp (1 / (p + 1) * (r / (1 - r) * Real.log r - Real.log (1 - r))) := by
      apply Real.exp_le_exp.2
      rw [← hν]; nlinarith
    have hexp := Real.add_one_le_exp (ν * (r / (1 - r) * Real.log r))
    have h1r : (0:ℝ) < 1 - r := by linarith
    have e : (1 - r) * (ν * (r / (1 - r) * Real.log r) + 1) = 1 - r + ν * (r * Real.log r) := by
      field_simp; ring
    calc 1 - r + ν * (r * Real.log r) = (1 - r) * (ν * (r / (1 - r) * Real.log r) + 1) := e.symm
      _ ≤ (1 - r) * Real.exp (ν * (r / (1 - r) * Real.log r)) := mul_le_mul_of_nonneg_left hexp h1r.le
      _ ≤ (1 - r) * Real.exp (1 / (p + 1) * (r / (1 - r) * Real.log r - Real.log (1 - r))) :=
          mul_le_mul_of_nonneg_left hmono h1r.le
      _ ≤ ((1 - r) * Iint (1 / p) (1 - r)) ^ (p / (p + 1)) := h.le
  set S := (r * Iint B r) ^ q + ((1 - r) * Iint B (1 - r)) ^ q with hS
  have hS1 : 1 < S := bracket_gt_one hp hr0 (by linarith)
  -- the key numerical inequality `(1-r) S > 1`
  have hlogr : Real.log (1 / r) ≤ (1 / r) ^ (ν / 2) / (ν / 2) :=
    Real.log_le_rpow_div (by positivity) (by positivity)
  have hinvpow : (1 / r) ^ (ν / 2) = 1 / κ := by
    rw [Real.div_rpow zero_le_one hr0.le, Real.one_rpow, hrhalf]
  rw [hinvpow] at hlogr
  have hlogr' : -Real.log r ≤ 2 / (ν * κ) := by
    rw [one_div, Real.log_inv] at hlogr
    calc -Real.log r ≤ 1 / κ / (ν / 2) := hlogr
      _ = 2 / (ν * κ) := by field_simp
  have hrν : r ^ ν = κ ^ 2 := by
    rw [hr, ← Real.rpow_mul hκ0.le, show 2 / ν * ν = (2:ℝ) by field_simp]; norm_cast
  have hrq : r ^ q = r / κ ^ 2 := by
    rw [← hrν, eq_div_iff (by positivity), ← Real.rpow_add hr0, hqν, Real.rpow_one]
  have hBq : (B + 1) ^ q ≤ B + 1 := by
    calc (B + 1) ^ q ≤ (B + 1) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hq1
      _ = B + 1 := Real.rpow_one _
  have hT1' : r / (κ ^ 2 * (B + 1)) ≤ (r / (B + 1)) ^ q := by
    rw [Real.div_rpow hr0.le (by linarith), hrq, div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hBq (by positivity)
  -- assemble
  have hmain : 1 < (1 - r) * S := by
    clear_value S r κ B q ν
    have hA : r / (κ ^ 2 * (B + 1)) ≤ (r * Iint B r) ^ q := le_trans hT1' hT1
    have hlog_neg : Real.log r < 0 := Real.log_neg hr0 (by linarith)
    -- `(1 - r) S ≥ (1-r)(r/(κ²(B+1)) + 1 - r + ν r log r)`
    have hlow : r / (κ ^ 2 * (B + 1)) + (1 - r + ν * (r * Real.log r)) ≤ S := by
      rw [hS]; linarith
    have hκB : κ * (4 * (B + 1) * (2 + 2 / ν)) = 1 := by rw [hκ]; field_simp
    -- `r/(κ²(B+1)) ≥ 4 r (2 + 2/ν)/κ`
    have hX : 4 * r * (2 + 2 / ν) / κ ≤ r / (κ ^ 2 * (B + 1)) := by
      rw [div_le_div_iff₀ hκ0 (by positivity)]
      have e : 4 * r * (2 + 2 / ν) * (κ ^ 2 * (B + 1)) = r * κ * (κ * (4 * (B + 1) * (2 + 2 / ν))) := by
        ring
      rw [e, hκB, mul_one]
    have hY : -(ν * (r * Real.log r)) ≤ 2 * r / κ := by
      have : -(ν * (r * Real.log r)) = ν * r * (-Real.log r) := by ring
      rw [this]
      calc ν * r * (-Real.log r) ≤ ν * r * (2 / (ν * κ)) :=
            mul_le_mul_of_nonneg_left hlogr' (by positivity)
        _ = 2 * r / κ := by field_simp
    have hκsmall : 16 ≤ 1 / κ := by rw [le_div_iff₀ hκ0]; linarith
    have hX' : 8 * (r * (1 / κ)) ≤ r / (κ ^ 2 * (B + 1)) := by
      refine le_trans ?_ hX
      have : 0 < 2 / ν := by positivity
      have e : 4 * r * (2 + 2 / ν) / κ = 8 * (r * (1 / κ)) + 4 * (r * (1 / κ)) * (2 / ν) := by ring
      rw [e]; have : 0 ≤ r * (1 / κ) := by positivity
      nlinarith
    have hY' : -(ν * (r * Real.log r)) ≤ 2 * (r * (1 / κ)) := by
      calc _ ≤ 2 * r / κ := hY
        _ = 2 * (r * (1 / κ)) := by ring
    have hrt : 16 * r ≤ r * (1 / κ) := by nlinarith
    have hS' : 1 + 3 * r ≤ S := by linarith
    have : (1 - r) * (1 + 3 * r) ≤ (1 - r) * S := mul_le_mul_of_nonneg_left hS' (by linarith)
    have e : (1 - r) * (1 + 3 * r) = 1 + r * (2 - 3 * r) := by ring
    have : 0 < r * (2 - 3 * r) := mul_pos hr0 (by linarith)
    linarith
  -- `(1-r) S^{p+1} ≥ (1-r) S`
  have hSpow : S ≤ S ^ (p + 1) := by
    calc S = S ^ (1:ℝ) := (Real.rpow_one S).symm
      _ ≤ S ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le hS1.le (by linarith)
  have hR : Rfun p r = S ^ (p + 1) := rfl
  have : (1 - r) * S ≤ (1 - r) * Rfun p r := by
    rw [hR]; exact mul_le_mul_of_nonneg_left hSpow (by linarith)
  linarith

end LeanProofs.FinAnalysis.LC

namespace LeanProofs.FinAnalysis.LC

/-- `K(z) = C z/(1+z)` (line 626, `K(θ) = C θ/(1+θ)`). -/
noncomputable def Kfun (C z : ℝ) : ℝ := C * z / (1 + z)

/-- `A(ζ) = ∫_0^ζ K(z)^B dz` (line 630). -/
noncomputable def Aint (C B ζ : ℝ) : ℝ := ∫ z in (0:ℝ)..ζ, Kfun C z ^ B

theorem Kfun_nonneg {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) : 0 ≤ Kfun C z := by
  unfold Kfun; positivity

theorem Kfun_pos {C z : ℝ} (hC : 0 < C) (hz : 0 < z) : 0 < Kfun C z := by
  unfold Kfun; positivity

theorem Kfun_mono {C x y : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hxy : x ≤ y) : Kfun C x ≤ Kfun C y := by
  unfold Kfun
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem continuousOn_Kpow {C B : ℝ} (hB : 0 ≤ B) : ContinuousOn (fun z => Kfun C z ^ B) (Ici 0) := by
  apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr hB)
  unfold Kfun
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz; have : (0:ℝ) ≤ z := hz; linarith

theorem intervalIntegrable_Kpow {C B x y : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntervalIntegrable (fun z => Kfun C z ^ B) volume x y := by
  apply ContinuousOn.intervalIntegrable
  apply (continuousOn_Kpow hB).mono
  intro z hz
  rcases le_total x y with h | h
  · rw [uIcc_of_le h] at hz; exact le_trans hx hz.1
  · rw [uIcc_of_ge h] at hz; exact le_trans hy hz.1

/-- The substitution `z = λu` (line 656): `A(λ) = λ K(λ)^B I(r)` with `r = λ/(1+λ)`. -/
theorem Aint_eq {C B lam : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hlam : 0 < lam) :
    Aint C B lam = lam * Kfun C lam ^ B * Iint B (lam / (1 + lam)) := by
  unfold Aint Iint
  have h := intervalIntegral.integral_comp_mul_left (f := fun z => Kfun C z ^ B) (a := 0) (b := 1)
    hlam.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have h' : ∫ z in (0:ℝ)..lam, Kfun C z ^ B = lam * ∫ x in (0:ℝ)..1, Kfun C (lam * x) ^ B := by
    rw [h]; field_simp
  rw [h', mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  simp only
  have h1 : 0 < 1 + lam := by linarith
  have hd : 0 < 1 - lam / (1 + lam) + lam / (1 + lam) * u := by
    have : 0 ≤ lam / (1 + lam) * u := mul_nonneg (by positivity) hu.1
    have : lam / (1 + lam) < 1 := by rw [div_lt_one h1]; linarith
    linarith
  rw [← Real.mul_rpow (Kfun_nonneg hC hlam.le) (div_nonneg hu.1 hd.le)]
  congr 1
  unfold Kfun
  field_simp
  ring

theorem Aint_sub {C B x y : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Aint C B y - Aint C B x = ∫ z in x..y, Kfun C z ^ B := by
  unfold Aint
  exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_Kpow hB le_rfl hy)
    (intervalIntegrable_Kpow hB le_rfl hx)

theorem Aint_strictMono {C B x y : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hx : 0 ≤ x) (hxy : x < y) :
    Aint C B x < Aint C B y := by
  have := Aint_sub (C := C) hB hx (by linarith : 0 ≤ y)
  have hpos : 0 < ∫ z in x..y, Kfun C z ^ B :=
    intervalIntegral_pos_of_pos_on (intervalIntegrable_Kpow hB hx (by linarith))
      (fun z hz => Real.rpow_pos_of_pos (Kfun_pos hC (by linarith [hz.1])) _) hxy
  linarith

theorem Aint_zero (C B : ℝ) : Aint C B 0 = 0 := by simp [Aint]

theorem continuousOn_Aint {C B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) : ContinuousOn (Aint C B) (Icc 0 L) := by
  have hint : IntegrableOn (fun z => Kfun C z ^ B) (uIcc 0 L) volume := by
    apply ContinuousOn.integrableOn_compact isCompact_uIcc
    apply (continuousOn_Kpow hB).mono
    intro x hx; rw [uIcc_of_le hL] at hx; exact hx.1
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  rw [uIcc_of_le hL] at h; exact h

/-- The deterministic weights of Step 4 (line 632): `0 = z_0 < z_1 < ... < z_n = λ` with
`(z_{i+1} - z_i) K(z_{i+1})^B ≥ A(λ)/n`, from `A(z_i) = (i/n) A(λ)` and `K` increasing. -/
theorem exists_weights {C B lam : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℕ → ℝ, z 0 = 0 ∧ z n = lam ∧ (∀ i < n, z i < z (i + 1)) ∧ (∀ i ≤ n, 0 ≤ z i) ∧
      ∀ i < n, Aint C B lam / n ≤ (z (i + 1) - z i) * Kfun C (z (i + 1)) ^ B := by
  have hcont := continuousOn_Aint (C := C) hB hlam.le
  have hivt := intermediate_value_Icc hlam.le hcont
  have hA0 := Aint_zero C B
  have hApos : 0 < Aint C B lam := by
    have := Aint_strictMono hC hB le_rfl hlam; rwa [hA0] at this
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set val : ℕ → ℝ := fun i => ((min i n : ℕ) : ℝ) / n * Aint C B lam with hval
  have hmem : ∀ i, val i ∈ Icc (Aint C B 0) (Aint C B lam) := by
    intro i
    rw [hA0]
    have h1 : ((min i n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right i n
    refine ⟨by positivity, ?_⟩
    calc val i = ((min i n : ℕ) : ℝ) / n * Aint C B lam := rfl
      _ ≤ 1 * Aint C B lam := by
          apply mul_le_mul_of_nonneg_right _ hApos.le
          rw [div_le_one hn0]; exact h1
      _ = Aint C B lam := one_mul _
  choose z hz hzA using fun i => hivt (hmem i)
  -- monotonicity of `A`
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → Aint C B x ≤ Aint C B y := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · exact (Aint_strictMono hC hB hx h).le
  refine ⟨z, ?_, ?_, ?_, fun i _ => (hz i).1, ?_⟩
  · -- `z 0 = 0`
    have h0 : Aint C B (z 0) = 0 := by rw [hzA 0]; simp [hval]
    by_contra hne
    have hpos : 0 < z 0 := lt_of_le_of_ne (hz 0).1 (Ne.symm hne)
    have := Aint_strictMono hC hB le_rfl hpos
    rw [hA0, h0] at this; exact lt_irrefl _ this
  · -- `z n = λ`
    have h1 : Aint C B (z n) = Aint C B lam := by
      rw [hzA n]; simp only [hval, min_self]; field_simp
    by_contra hne
    have hlt : z n < lam := lt_of_le_of_ne (hz n).2 hne
    have := Aint_strictMono hC hB (hz n).1 hlt
    rw [h1] at this; exact lt_irrefl _ this
  · intro i hi
    have hv : val i < val (i + 1) := by
      simp only [hval]
      rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ n)]
      apply mul_lt_mul_of_pos_right _ hApos
      apply div_lt_div_of_pos_right _ hn0
      push_cast; linarith
    by_contra hle
    rw [not_lt] at hle
    have := hmono _ _ (hz (i + 1)).1 hle
    rw [hzA, hzA] at this; linarith
  · intro i hi
    have hzi := hz i
    have hzi1 := hz (i + 1)
    have hlt : z i < z (i + 1) := by
      have hv : val i < val (i + 1) := by
        simp only [hval]
        rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ n)]
        apply mul_lt_mul_of_pos_right _ hApos
        apply div_lt_div_of_pos_right _ hn0
        push_cast; linarith
      by_contra hle
      rw [not_lt] at hle
      have := hmono _ _ (hz (i + 1)).1 hle
      rw [hzA, hzA] at this; linarith
    have hdiff : val (i + 1) - val i = Aint C B lam / n := by
      simp only [hval]
      rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ n)]
      push_cast; field_simp; ring
    rw [← hdiff, ← hzA, ← hzA, Aint_sub hB hzi.1 hzi1.1]
    calc ∫ x in z i..z (i + 1), Kfun C x ^ B ≤ ∫ x in z i..z (i + 1), Kfun C (z (i + 1)) ^ B := by
          apply intervalIntegral.integral_mono_on hlt.le (intervalIntegrable_Kpow hB hzi.1 hzi1.1)
            intervalIntegrable_const
          intro x hx
          exact Real.rpow_le_rpow (Kfun_nonneg hC.le (le_trans hzi.1 hx.1))
            (Kfun_mono hC.le (le_trans hzi.1 hx.1) hx.2) hB
      _ = (z (i + 1) - z i) * Kfun C (z (i + 1)) ^ B := by
          rw [intervalIntegral.integral_const, smul_eq_mul]

end LeanProofs.FinAnalysis.LC
