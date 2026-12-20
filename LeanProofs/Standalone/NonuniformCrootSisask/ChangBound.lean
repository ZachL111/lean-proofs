import LeanProofs.Standalone.NonuniformCrootSisask.ChangSpan
import LeanProofs.Common.LocalSpectrumRiesz
import LeanProofs.Common.LocalSpectrumAlg
import LeanProofs.Common.BohrBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Lemma 4.2(1) of nonuniform-croot-sisask: the dissociated Chang bound (source lines 569-592)

For dissociated `Λ ⊆ {|Û_T| ≥ ε₂}`: `e^{λ d ε₂} ≤ E_{U_T} e^{λF} ≤ 2^{K_T} E_{U_G} e^{λF} ≤ 2^{K_T} (cosh λ)^d
E_{U_G} ∏(1 + c_ξ tanh λ) = 2^{K_T} (cosh λ)^d ≤ 2^{K_T} e^{dλ²/2}`, and `λ = ε₂`. The expansion of the Riesz
product into characters follows `LeanProofs/Common/LocalSpectrumRiesz.lean` (`riesz_product_false`), with the
uniform density, for which `f̂(ψ) = 0` off the trivial character.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset ComplexConjugate LeanProofs.FinAnalysis
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- `Û_T = ft (μ_T)`: the paper's unnormalized transform of `U_T` is the normalized transform of `μ_T`. -/
lemma fourier_unif_eq_ft (T : Finset G) (ξ : AddChar G ℂ) : fourier (unif T) ξ = ft (mu T) ξ := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  unfold fourier ft
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, eq_div_iff hN, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mu_apply]
  unfold unif beta
  split_ifs with hx
  · push_cast
    rcases T.eq_empty_or_nonempty with hT | hT
    · subst hT; simp at hx
    · have : (T.card : ℂ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
      field_simp
  · simp

/-- Dissociated in the sense of the paper implies `DissocMod {1}` of `LocalSpectrumAlg.lean`. -/
lemma dissocMod_of_isDissociated {Λ : Finset (AddChar G ℂ)} (h : IsDissociated Λ) :
    DissocMod ({1} : Set (AddChar G ℂ)) Λ := by
  classical
  intro ε hsupp hε hmem
  rw [Set.mem_singleton_iff] at hmem
  set σ : AddChar G ℂ → ℤ := fun χ => if ε χ = 1 then 1 else if ε χ = 2 then -1 else 0
  have hσ : ∀ χ, σ χ = -1 ∨ σ χ = 0 ∨ σ χ = 1 := fun χ => by
    simp only [σ]; split_ifs <;> simp
  have htri : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2 := by decide
  have hsel : ∀ χ, sel χ (ε χ) = χ ^ σ χ := by
    intro χ
    rcases htri (ε χ) with h | h | h <;> simp [σ, h, sel_zero, sel_one, sel_two]
  have hprod : ∏ χ ∈ Λ, χ ^ σ χ = 1 := by
    rw [← hmem, sprod]
    rw [← Finset.prod_subset (subset_univ Λ) (fun χ _ hχ => by rw [hsupp χ hχ]; simp [sel])]
    exact prod_congr rfl fun χ _ => (hsel χ).symm
  apply hε
  funext χ
  by_cases hχ : χ ∈ Λ
  · have h0 := h σ hσ hprod χ hχ
    rcases htri (ε χ) with h1 | h1 | h1
    · exact h1
    · simp [σ, h1] at h0
    · simp [σ, h1] at h0
  · exact hsupp χ hχ

/-- `𝔼ₓ ∏_{ξ ∈ Λ} (1 + s Re(a_ξ ξ(x))) ≤ 1` for dissociated `Λ`, unit `a_ξ` and `s ≥ 0` (only the empty term of
the expansion has a trivial character). -/
lemma expect_riesz_le_one {Λ : Finset (AddChar G ℂ)} (hdis : IsDissociated Λ) (a : AddChar G ℂ → ℂ)
    (ha : ∀ χ ∈ Λ, ‖a χ‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    𝔼 x, ∏ χ ∈ Λ, (1 + s * (a χ * χ x).re) ≤ 1 := by
  classical
  have hT := dissocMod_of_isDissociated hdis
  set F : AddChar G ℂ → G → ℝ := fun χ x => 1 + s * (a χ * χ x).re with hF
  set P : G → ℝ := fun x => ∏ χ ∈ Λ, F χ x with hP
  set w : AddChar G ℂ → Fin 3 → ℂ := fun χ e =>
    if e = 0 then 1 else if χ ∈ Λ then (if e = 1 then (s / 2 : ℝ) * a χ else (s / 2 : ℝ) * conj (a χ))
    else 0 with hw
  have hfac : ∀ χ x, (if χ ∈ Λ then ((F χ x : ℝ) : ℂ) else 1) = ∑ e : Fin 3, w χ e * sel χ e x := by
    intro χ x
    rw [Fin.sum_univ_three]
    by_cases hχ : χ ∈ Λ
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
    have h1 : ((P x : ℝ) : ℂ) = ∏ χ, (if χ ∈ Λ then ((F χ x : ℝ) : ℂ) else 1) := by
      rw [Finset.prod_ite_mem, univ_inter, hP]; push_cast; rfl
    rw [h1, Finset.prod_congr rfl (fun χ _ => hfac χ x), Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.prod_mul_distrib, sprod, AddChar.prod_apply]
  have hEP : ((𝔼 x, P x : ℝ) : ℂ) =
      ∑ ε : AddChar G ℂ → Fin 3, (∏ χ, w χ (ε χ)) * (if sprod ε = 1 then 1 else 0) := by
    rw [Complex.ofReal_expect]
    rw [Finset.expect_congr rfl (fun x _ => hPexp x), Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← Finset.mul_expect]
    congr 1
    have := LeanProofs.FinAnalysis.expect_char_mul_conj (sprod ε) 1
    simpa using this
  have hterm : ∀ ε : AddChar G ℂ → Fin 3,
      ‖(∏ χ, w χ (ε χ)) * (if sprod ε = 1 then (1 : ℂ) else 0)‖ ≤ (if ε = 0 then 1 else 0) := by
    intro ε
    by_cases hε : ε = 0
    · rw [if_pos hε]
      have h1 : ∏ χ, w χ (ε χ) = 1 := by
        refine Finset.prod_eq_one fun χ _ => ?_
        rw [hε]; simp [hw]
      rw [h1, one_mul]
      split_ifs <;> simp
    · rw [if_neg hε]
      by_cases hsupp : ∀ χ, χ ∉ Λ → ε χ = 0
      · have hne := hT ε hsupp hε
        rw [Set.mem_singleton_iff] at hne
        rw [if_neg hne, mul_zero, norm_zero]
      · push Not at hsupp
        obtain ⟨χ, hχT, hχε⟩ := hsupp
        have : ∏ χ, w χ (ε χ) = 0 :=
          Finset.prod_eq_zero (mem_univ χ) (by simp [hw, hχT, hχε])
        rw [this, zero_mul, norm_zero]
  calc 𝔼 x, P x ≤ ‖((𝔼 x, P x : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ = ‖∑ ε : AddChar G ℂ → Fin 3, (∏ χ, w χ (ε χ)) * (if sprod ε = 1 then (1 : ℂ) else 0)‖ := by rw [hEP]
    _ ≤ ∑ ε : AddChar G ℂ → Fin 3, ‖(∏ χ, w χ (ε χ)) * (if sprod ε = 1 then (1 : ℂ) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ ε : AddChar G ℂ → Fin 3, (if ε = 0 then (1 : ℝ) else 0) := Finset.sum_le_sum fun ε _ => hterm ε
    _ = 1 := by rw [Finset.sum_ite_eq' univ (0 : AddChar G ℂ → Fin 3), if_pos (mem_univ _)]

/-- `e^{λc} ≤ cosh λ + c sinh λ` for `|c| ≤ 1` (convexity of `exp`). -/
lemma exp_mul_le_cosh_add (l : ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    Real.exp (l * c) ≤ Real.cosh l + c * Real.sinh l := by
  have h1 := abs_le.1 hc
  have hw1 : 0 ≤ (1 + c) / 2 := by linarith
  have hw2 : 0 ≤ (1 - c) / 2 := by linarith
  have := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ (-l)) hw1 hw2 (by ring)
  simp only [smul_eq_mul] at this
  rw [Real.cosh_eq, Real.sinh_eq]
  calc Real.exp (l * c) = Real.exp ((1 + c) / 2 * l + (1 - c) / 2 * -l) := by ring_nf
    _ ≤ (1 + c) / 2 * Real.exp l + (1 - c) / 2 * Real.exp (-l) := this
    _ = _ := by ring

/-- Lemma 4.2(1): every dissociated `Λ ⊆ {|Û_T| ≥ ε₂}` has `|Λ| ≤ (2 ln 2/ε₂²) K_T`. -/
theorem chang_bound {T : Finset G} (hT : T.Nonempty) {ε₂ : ℝ} (hε : 0 < ε₂)
    {Λ : Finset (AddChar G ℂ)} (hΛ : Λ ⊆ specSet T ε₂) (hdis : IsDissociated Λ) :
    (Λ.card : ℝ) ≤ 2 * Real.log 2 / ε₂ ^ 2 * Real.logb 2 ((Fintype.card G : ℝ) / (T.card : ℝ)) := by
  classical
  set q := mu T
  have hq : IsDensity q := isDensity_mu hT
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hΛq : ∀ ξ ∈ Λ, ε₂ ≤ ‖ft q ξ‖ := by
    intro ξ hξ
    have := hΛ hξ
    simp only [specSet, mem_filter, mem_univ, true_and] at this
    rwa [fourier_unif_eq_ft] at this
  have hne : ∀ ξ ∈ Λ, ft q ξ ≠ 0 := fun ξ hξ h => by
    have := hΛq ξ hξ; rw [h, norm_zero] at this; linarith
  set a : AddChar G ℂ → ℂ := fun χ => ft q χ / ((‖ft q χ‖ : ℝ) : ℂ) with ha
  have hnorma : ∀ χ ∈ Λ, ‖a χ‖ = 1 := by
    intro χ hχ
    simp only [ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (norm_ne_zero_iff.2 (hne χ hχ))
  have haconj : ∀ χ ∈ Λ, a χ * conj (ft q χ) = ((‖ft q χ‖ : ℝ) : ℂ) := by
    intro χ hχ
    have hn : ((‖ft q χ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hne χ hχ)
    simp only [ha]
    rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff hn]
    push_cast; ring
  set c : AddChar G ℂ → G → ℝ := fun χ x => (a χ * χ x).re
  have hc1 : ∀ χ ∈ Λ, ∀ x, |c χ x| ≤ 1 := by
    intro χ hχ x
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, hnorma χ hχ, AddChar.norm_apply, one_mul]
  have hEc : ∀ χ ∈ Λ, ε₂ ≤ 𝔼 x, q x * c χ x := by
    intro χ hχ
    have h1 : 𝔼 x, q x * c χ x = (a χ * conj (ft q χ)).re := by
      rw [conj_ft, Finset.mul_expect, Complex.re_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [show a χ * ((q x : ℂ) * χ x) = (q x : ℂ) * (a χ * χ x) by ring, Complex.re_ofReal_mul]
    rw [h1, haconj χ hχ, Complex.ofReal_re]
    exact hΛq χ hχ
  set d : ℝ := (Λ.card : ℝ)
  set l : ℝ := ε₂
  set Fs : G → ℝ := fun x => ∑ χ ∈ Λ, c χ x
  -- Step A: `e^{l d ε₂} ≤ 𝔼 q e^{l F}`
  have hA : Real.exp (l * (d * ε₂)) ≤ 𝔼 x, q x * Real.exp (l * Fs x) := by
    refine le_trans ?_ (exp_expect_mul_le hq (fun x => l * Fs x))
    apply Real.exp_le_exp.2
    have : 𝔼 x, q x * (l * Fs x) = l * ∑ χ ∈ Λ, 𝔼 x, q x * c χ x := by
      calc 𝔼 x, q x * (l * Fs x) = 𝔼 x, ∑ χ ∈ Λ, l * (q x * c χ x) :=
            Finset.expect_congr rfl fun x _ => by
              simp only [Fs, mul_sum]; exact sum_congr rfl fun χ _ => by ring
        _ = ∑ χ ∈ Λ, 𝔼 x, l * (q x * c χ x) := Finset.expect_sum_comm _ _ _
        _ = l * ∑ χ ∈ Λ, 𝔼 x, q x * c χ x := by
            rw [mul_sum]; exact sum_congr rfl fun χ _ => (Finset.mul_expect _ _ _).symm
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hε.le
    calc d * ε₂ = ∑ _χ ∈ Λ, ε₂ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ χ ∈ Λ, 𝔼 x, q x * c χ x := sum_le_sum hEc
  -- Step B: `𝔼 q e^{lF} ≤ (N/|T|) 𝔼 e^{lF}`
  have hB : 𝔼 x, q x * Real.exp (l * Fs x) ≤ (Fintype.card G / T.card) * 𝔼 x, Real.exp (l * Fs x) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (mu_le T x).trans (le_of_eq ?_)
    unfold beta; field_simp
  -- Step C: `e^{lF} ≤ (cosh l)^d ∏ (1 + s c)`, `s = sinh l / cosh l`
  have hcosh : 0 < Real.cosh l := Real.cosh_pos l
  set s : ℝ := Real.sinh l / Real.cosh l
  have hs0 : 0 ≤ s := div_nonneg (Real.sinh_nonneg_iff.2 hε.le) hcosh.le
  have hC : ∀ x, Real.exp (l * Fs x) ≤ Real.cosh l ^ Λ.card * ∏ χ ∈ Λ, (1 + s * c χ x) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun χ _ => (Real.exp_pos _).le) fun χ hχ => ?_
    refine (exp_mul_le_cosh_add l (hc1 χ hχ x)).trans (le_of_eq ?_)
    simp only [s]; field_simp
    try ring
  have hD := expect_riesz_le_one hdis a hnorma hs0
  have hCD : 𝔼 x, Real.exp (l * Fs x) ≤ Real.cosh l ^ Λ.card := by
    calc 𝔼 x, Real.exp (l * Fs x) ≤ 𝔼 x, Real.cosh l ^ Λ.card * ∏ χ ∈ Λ, (1 + s * c χ x) :=
          Finset.expect_le_expect fun x _ => hC x
      _ = Real.cosh l ^ Λ.card * 𝔼 x, ∏ χ ∈ Λ, (1 + s * c χ x) := by rw [Finset.mul_expect]
      _ ≤ Real.cosh l ^ Λ.card * 1 := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = Real.cosh l ^ Λ.card := mul_one _
  have hcoshexp : Real.cosh l ^ Λ.card ≤ Real.exp (d * (l ^ 2 / 2)) := by
    rw [show d * (l ^ 2 / 2) = Λ.card * (l ^ 2 / 2) from rfl, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hcosh.le (Real.cosh_le_exp_half_sq l) _
  have hall : Real.exp (l * (d * ε₂)) ≤ (Fintype.card G / T.card) * Real.exp (d * (l ^ 2 / 2)) :=
    hA.trans (hB.trans (mul_le_mul_of_nonneg_left (hCD.trans hcoshexp) (by positivity)))
  -- logs
  have hratio : 0 < (Fintype.card G : ℝ) / T.card := by positivity
  have hlog := Real.log_le_log (Real.exp_pos _) hall
  rw [Real.log_exp, Real.log_mul hratio.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkey : d * ε₂ ^ 2 / 2 ≤ Real.log ((Fintype.card G : ℝ) / T.card) := by
    simp only [l] at hlog; nlinarith
  rw [Real.logb, div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith

end LeanProofs.Standalone.NonuniformCrootSisask
