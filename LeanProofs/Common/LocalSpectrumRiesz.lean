import LeanProofs.Common.LocalSpectrumAlg
import LeanProofs.Common.Fourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Riesz product step of the local spectrum lemma

RS Lemma 2, lines 214-222: `riesz_product_false`. Also two elementary inequalities used there:
`sub_two_sq_le_log_one_add` and Jensen for `exp` under a density, `exp_expect_mul_le`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `log(1 + y) ≥ y - 2y²` for `y ≥ -1/2`. -/
theorem sub_two_sq_le_log_one_add {y : ℝ} (hy : -1 / 2 ≤ y) : y - 2 * y ^ 2 ≤ Real.log (1 + y) := by
  have h1 : 0 < 1 + y := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1
  have e : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
  rw [e] at h
  refine le_trans ?_ h
  rw [le_div_iff₀ h1]
  nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 1 + 2 * y)]

/-- Jensen for `exp` under a density, by the tangent line at the mean. -/
theorem exp_expect_mul_le {q : G → ℝ} (hq : IsDensity q) (Y : G → ℝ) :
    Real.exp (𝔼 x, q x * Y x) ≤ 𝔼 x, q x * Real.exp (Y x) := by
  set c := 𝔼 x, q x * Y x with hc
  have hpt : ∀ x, q x * (Real.exp c * (1 + (Y x - c))) ≤ q x * Real.exp (Y x) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (hq.1 x)
    have h1 := Real.add_one_le_exp (Y x - c)
    have h2 : Real.exp (Y x) = Real.exp c * Real.exp (Y x - c) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    nlinarith [Real.exp_pos c]
  have e1 : ∀ x, q x * (Real.exp c * (1 + (Y x - c))) =
      Real.exp c * q x + Real.exp c * (q x * Y x) - Real.exp c * c * q x := by intro x; ring
  have h3 : 𝔼 x, q x * (Real.exp c * (1 + (Y x - c))) = Real.exp c := by
    rw [Finset.expect_congr rfl (fun x _ => e1 x), Finset.expect_sub_distrib,
      Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, ← Finset.mul_expect, hq.2,
      ← hc]
    ring
  rw [← h3]
  exact Finset.expect_le_expect fun x _ => hpt x

/-- The Riesz product step of the local spectrum argument (RS lines 216-222): a set `T` of `ℓ` characters,
each with `|q̂(χ)| ≥ δ` and dissociated modulo `Q`, cannot exist if `Φ ≥ 0` dominates `e^{-m} q/2` on the
support of `q`, `|Φ̂| ≤ 1`, `|Φ̂| ≤ 2^{-ℓ}` off `Q`, and `ℓ δ² ≥ 64 m`, `m ≥ 1`.

Route: the paper takes `λ = δ/2` and `log(1+x) ≥ x - x²` for `|x| ≤ 1/2`; here `λ = δ/4` and
`log(1+x) ≥ x - 2x²` for `x ≥ -1/2`, which gives `E Φ T ≥ e^{7m}/2 ≥ 4` against `E Φ T ≤ 2`. -/
theorem riesz_product_false {q Φ : G → ℝ} (hq : IsDensity q) {m δ : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {ℓ : ℕ} (hℓ : 64 * m ≤ ℓ * δ ^ 2)
    (hΦ0 : ∀ x, 0 ≤ Φ x) (hΦq : ∀ x, q x ≠ 0 → Real.exp (-m) * q x / 2 ≤ Φ x)
    (Q : Set (AddChar G ℂ)) (hΦ1 : ∀ ψ, ‖ft Φ ψ‖ ≤ 1) (hΦQ : ∀ ψ, ψ ∉ Q → ‖ft Φ ψ‖ ≤ (1 / 2) ^ ℓ)
    (T : Finset (AddChar G ℂ)) (hTD : ∀ χ ∈ T, δ ≤ ‖ft q χ‖) (hT : DissocMod Q T)
    (hTc : T.card = ℓ) : False := by
  classical
  set lam : ℝ := δ / 4 with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 / 4 := by rw [hlam]; linarith
  set a : AddChar G ℂ → ℂ := fun χ => ft q χ / ((‖ft q χ‖ : ℝ) : ℂ) with ha
  have hne : ∀ χ ∈ T, ft q χ ≠ 0 := fun χ hχ h => by
    have := hTD χ hχ; rw [h, norm_zero] at this; linarith
  have hnorma : ∀ χ ∈ T, ‖a χ‖ = 1 := by
    intro χ hχ
    simp only [ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (norm_ne_zero_iff.2 (hne χ hχ))
  have haconj : ∀ χ ∈ T, a χ * conj (ft q χ) = ((‖ft q χ‖ : ℝ) : ℂ) := by
    intro χ hχ
    have hn : ((‖ft q χ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hne χ hχ)
    simp only [ha]
    rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff hn]
    push_cast; ring
  -- the factors
  set F : AddChar G ℂ → G → ℝ := fun χ x => 1 + lam * (a χ * χ x).re with hF
  have hre : ∀ χ ∈ T, ∀ x, |(a χ * χ x).re| ≤ 1 := by
    intro χ hχ x
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, hnorma χ hχ, AddChar.norm_apply, one_mul]
  have hy : ∀ χ ∈ T, ∀ x, |lam * (a χ * χ x).re| ≤ lam := by
    intro χ hχ x
    rw [abs_mul, abs_of_pos hlam0]
    exact mul_le_of_le_one_right hlam0.le (hre χ hχ x)
  have hFpos : ∀ χ ∈ T, ∀ x, 0 < F χ x := by
    intro χ hχ x
    have := (abs_le.1 (hy χ hχ x)).1
    simp only [hF]; linarith
  set P : G → ℝ := fun x => ∏ χ ∈ T, F χ x with hP
  have hPpos : ∀ x, 0 < P x := fun x => Finset.prod_pos fun χ hχ => hFpos χ hχ x
  -- lower bound
  have hlogF : ∀ χ ∈ T, ∀ x, lam * (a χ * χ x).re - 2 * lam ^ 2 ≤ Real.log (F χ x) := by
    intro χ hχ x
    have h1 := abs_le.1 (hy χ hχ x)
    have h2 := sub_two_sq_le_log_one_add (y := lam * (a χ * χ x).re) (by linarith)
    have h3 : (lam * (a χ * χ x).re) ^ 2 ≤ lam ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy χ hχ x) 2
    simp only [hF]; linarith
  have hEre : ∀ χ ∈ T, δ ≤ 𝔼 x, q x * (a χ * χ x).re := by
    intro χ hχ
    have h1 : 𝔼 x, q x * (a χ * χ x).re = (a χ * conj (ft q χ)).re := by
      rw [conj_ft, Finset.mul_expect, Complex.re_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [show a χ * ((q x : ℂ) * χ x) = (q x : ℂ) * (a χ * χ x) by ring, Complex.re_ofReal_mul]
    rw [h1, haconj χ hχ, Complex.ofReal_re]
    exact hTD χ hχ
  have hElog : (ℓ : ℝ) * δ ^ 2 / 8 ≤ 𝔼 x, q x * Real.log (P x) := by
    have e1 : ∀ x, q x * Real.log (P x) = ∑ χ ∈ T, q x * Real.log (F χ x) := by
      intro x
      rw [hP, Real.log_prod (fun χ hχ => (hFpos χ hχ x).ne'), Finset.mul_sum]
    rw [Finset.expect_congr rfl (fun x _ => e1 x), Finset.expect_sum_comm]
    have h2 : ∀ χ ∈ T, lam * δ - 2 * lam ^ 2 ≤ 𝔼 x, q x * Real.log (F χ x) := by
      intro χ hχ
      have h3 : 𝔼 x, q x * (lam * (a χ * χ x).re - 2 * lam ^ 2) ≤ 𝔼 x, q x * Real.log (F χ x) :=
        Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (hlogF χ hχ x) (hq.1 x)
      have h4 : 𝔼 x, q x * (lam * (a χ * χ x).re - 2 * lam ^ 2) =
          lam * 𝔼 x, q x * (a χ * χ x).re - 2 * lam ^ 2 := by
        have e : ∀ x, q x * (lam * (a χ * χ x).re - 2 * lam ^ 2) =
            lam * (q x * (a χ * χ x).re) - 2 * lam ^ 2 * q x := by intro x; ring
        rw [Finset.expect_congr rfl (fun x _ => e x), Finset.expect_sub_distrib, ← Finset.mul_expect,
          ← Finset.mul_expect, hq.2, mul_one]
      have := hEre χ hχ
      nlinarith
    calc (ℓ : ℝ) * δ ^ 2 / 8 = ∑ _χ ∈ T, (lam * δ - 2 * lam ^ 2) := by
          rw [sum_const, hTc, nsmul_eq_mul, hlam]; ring
      _ ≤ _ := Finset.sum_le_sum h2
  have hEqP : Real.exp ((ℓ : ℝ) * δ ^ 2 / 8) ≤ 𝔼 x, q x * P x := by
    refine (Real.exp_le_exp.2 hElog).trans ((exp_expect_mul_le hq _).trans (le_of_eq ?_))
    exact Finset.expect_congr rfl fun x _ => by rw [Real.exp_log (hPpos x)]
  have hEPiP : Real.exp (-m) / 2 * 𝔼 x, q x * P x ≤ 𝔼 x, Φ x * P x := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases hqx : q x = 0
    · rw [hqx]; simp only [zero_mul, mul_zero]; exact mul_nonneg (hΦ0 x) (hPpos x).le
    · have := hΦq x hqx
      have hP0 := (hPpos x).le
      calc Real.exp (-m) / 2 * (q x * P x) = (Real.exp (-m) * q x / 2) * P x := by ring
        _ ≤ Φ x * P x := mul_le_mul_of_nonneg_right this hP0
  have hlower : 4 ≤ 𝔼 x, Φ x * P x := by
    have h8 : 8 * m ≤ (ℓ : ℝ) * δ ^ 2 / 8 := by linarith
    have h1 : Real.exp (8 * m) ≤ Real.exp ((ℓ : ℝ) * δ ^ 2 / 8) := Real.exp_le_exp.2 h8
    have h2 : Real.exp (-m) * Real.exp (8 * m) = Real.exp (7 * m) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (8 : ℝ) ≤ Real.exp (7 * m) := by
      have := Real.add_one_le_exp (7 * m); linarith
    have h4 : Real.exp (-m) / 2 * Real.exp (8 * m) ≤ Real.exp (-m) / 2 * 𝔼 x, q x * P x :=
      mul_le_mul_of_nonneg_left (h1.trans hEqP) (by positivity)
    have h5 : Real.exp (-m) / 2 * Real.exp (8 * m) = Real.exp (7 * m) / 2 := by
      rw [div_mul_eq_mul_div, h2]
    linarith
  -- upper bound: expansion of the Riesz product into characters
  set w : AddChar G ℂ → Fin 3 → ℂ := fun χ e =>
    if e = 0 then 1 else if χ ∈ T then (if e = 1 then (lam / 2 : ℝ) * a χ else (lam / 2 : ℝ) * conj (a χ))
    else 0 with hw
  have hfac : ∀ χ x, (if χ ∈ T then ((F χ x : ℝ) : ℂ) else 1) = ∑ e : Fin 3, w χ e * sel χ e x := by
    intro χ x
    rw [Fin.sum_univ_three]
    by_cases hχ : χ ∈ T
    · simp only [hw, hχ, if_true, sel_zero, sel_one, sel_two, AddChar.one_apply, one_mul,
        Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, if_false]
      rw [AddChar.inv_apply', AddChar.inv_apply_eq_conj, hF]
      push_cast
      rw [Complex.re_eq_add_conj, map_mul]
      ring
    · simp [hw, hχ]
  have hPexp : ∀ x, ((P x : ℝ) : ℂ) = ∑ ε : AddChar G ℂ → Fin 3, (∏ χ, w χ (ε χ)) * sprod ε x := by
    intro x
    have h1 : ((P x : ℝ) : ℂ) = ∏ χ, (if χ ∈ T then ((F χ x : ℝ) : ℂ) else 1) := by
      rw [Finset.prod_ite_mem, univ_inter, hP]; push_cast; rfl
    rw [h1, Finset.prod_congr rfl (fun χ _ => hfac χ x), Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.prod_mul_distrib, sprod, AddChar.prod_apply]
  have hEPPc : ((𝔼 x, Φ x * P x : ℝ) : ℂ) =
      ∑ ε : AddChar G ℂ → Fin 3, (∏ χ, w χ (ε χ)) * conj (ft Φ (sprod ε)) := by
    rw [Complex.ofReal_expect]
    have e1 : ∀ x, ((Φ x * P x : ℝ) : ℂ) =
        ∑ ε : AddChar G ℂ → Fin 3, (∏ χ, w χ (ε χ)) * ((Φ x : ℂ) * sprod ε x) := by
      intro x
      rw [Complex.ofReal_mul, hPexp x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ε _ => by ring
    rw [Finset.expect_congr rfl (fun x _ => e1 x), Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← Finset.mul_expect, conj_ft]
  have hterm : ∀ ε : AddChar G ℂ → Fin 3, ‖∏ χ, w χ (ε χ)‖ * ‖conj (ft Φ (sprod ε))‖ ≤
      (if ε = 0 then 1 else 0) + (1 / 2) ^ ℓ * ∏ χ, ‖w χ (ε χ)‖ := by
    intro ε
    rw [Complex.norm_conj]
    have hw0 : 0 ≤ (1 / 2 : ℝ) ^ ℓ * ∏ χ, ‖w χ (ε χ)‖ := by positivity
    by_cases hε : ε = 0
    · rw [if_pos hε]
      have : ∏ χ, w χ (ε χ) = 1 := by
        refine Finset.prod_eq_one fun χ _ => ?_
        rw [hε]; simp [hw]
      rw [this, norm_one, one_mul]
      linarith [hΦ1 (sprod ε)]
    · rw [if_neg hε, zero_add]
      by_cases hsupp : ∀ χ, χ ∉ T → ε χ = 0
      · have hQ := hΦQ _ (hT ε hsupp hε)
        rw [norm_prod]
        have h0 : 0 ≤ ∏ χ, ‖w χ (ε χ)‖ := by positivity
        calc (∏ χ, ‖w χ (ε χ)‖) * ‖ft Φ (sprod ε)‖ ≤ (∏ χ, ‖w χ (ε χ)‖) * (1 / 2) ^ ℓ :=
              mul_le_mul_of_nonneg_left hQ h0
          _ = _ := by ring
      · push Not at hsupp
        obtain ⟨χ, hχT, hχε⟩ := hsupp
        have : ∏ χ, w χ (ε χ) = 0 :=
          Finset.prod_eq_zero (mem_univ χ) (by simp [hw, hχT, hχε])
        rw [this, norm_zero, zero_mul]
        exact hw0
  have hsumw : ∑ ε : AddChar G ℂ → Fin 3, ∏ χ, ‖w χ (ε χ)‖ = (1 + lam) ^ ℓ := by
    rw [← Fintype.prod_sum (fun χ e => ‖w χ e‖)]
    have h1 : ∀ χ, ∑ e : Fin 3, ‖w χ e‖ = if χ ∈ T then 1 + lam else 1 := by
      intro χ
      rw [Fin.sum_univ_three]
      by_cases hχ : χ ∈ T
      · simp only [hw, hχ, if_true, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, norm_one,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, hnorma χ hχ, mul_one]
        rw [abs_of_pos (by positivity : (0 : ℝ) < lam / 2)]
        ring
      · simp [hw, hχ]
    rw [Finset.prod_congr rfl (fun χ _ => h1 χ), Finset.prod_ite_mem, univ_inter, prod_const, hTc]
  have hupper : 𝔼 x, Φ x * P x ≤ 1 + (1 / 2) ^ ℓ * (1 + lam) ^ ℓ := by
    calc 𝔼 x, Φ x * P x ≤ ‖((𝔼 x, Φ x * P x : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
      _ = ‖∑ ε : AddChar G ℂ → Fin 3, (∏ χ, w χ (ε χ)) * conj (ft Φ (sprod ε))‖ := by rw [hEPPc]
      _ ≤ ∑ ε : AddChar G ℂ → Fin 3, ‖(∏ χ, w χ (ε χ)) * conj (ft Φ (sprod ε))‖ := norm_sum_le _ _
      _ ≤ ∑ ε : AddChar G ℂ → Fin 3, ((if ε = 0 then 1 else 0) + (1 / 2) ^ ℓ * ∏ χ, ‖w χ (ε χ)‖) :=
          Finset.sum_le_sum fun ε _ => by rw [norm_mul]; exact hterm ε
      _ = 1 + (1 / 2) ^ ℓ * (1 + lam) ^ ℓ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ (0 : AddChar G ℂ → Fin 3),
            if_pos (mem_univ _), ← Finset.mul_sum, hsumw]
  have hpow : (1 / 2 : ℝ) ^ ℓ * (1 + lam) ^ ℓ ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by linarith)
  linarith

end LeanProofs.FinAnalysis
