import LeanProofs.E142.RepeatedSmoothing.Section6Balanced
import LeanProofs.E142.RepeatedSmoothing.SiftWeight
import LeanProofs.Common.FourierPositivity

/-!
# repeated-smoothing, Section 6, node T1d: the Hölder step and spectral positivity (lines 910-928)

"Choose an even `p ≥ 4`, `p = O(L)` with `γ^{-1/p} ≤ 3/2`. The failed count test and Hölder yield
`(E μ_{B_dbl}|βF_P*F_P|^p)^{1/p} ≥ (1/2-σ)2/3`. Choose `V ≺_{c_loc/d} B_dbl`. The density `ρ = μ_V∘μ_V` has
nonnegative transform and support in `(B_dbl)_{2c_loc/d} ⊂ (B_end)_{c_loc/d}`, so (27) holds throughout that
support. Inclusion and regularity give `μ_{B_dbl} ≤ 2μ_{(B_dbl)_{1+2c_loc/d}}*ρ`. For any translate
`ρ_y = ρ(·-y)`, Fourier expansion and taking absolute values yield `E ρ_y(βF_P*F_P)^p ≤ E ρ(βF_P∘F_P)^p`.
Consequently `(E ρ(βF_P∘F_P)^p)^{1/p} ≥ 2^{-1/p}(1/2-σ)2/3 > 1/4`."

The conclusion is stated in the equivalent `p`-th power form `(1/4)^p < E ρ(βF_P∘F_P)^p`, and
`γ^{-1/p} ≤ 3/2` as `(2/3)^p ≤ γ`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `μ_C ≤ γ^{-1} μ_B` for `C ⊆ B`, `γ = |C|/|B|`. -/
theorem mu_le_mu_div {C B : Finset G} (hC : C.Nonempty) (hCB : C ⊆ B) (x : G) :
    mu C x ≤ ((C.card : ℝ) / B.card)⁻¹ * mu B x := by
  classical
  have hB : B.Nonempty := hC.mono hCB
  have hCc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  rw [mu_apply C, mu_apply B]
  by_cases hx : x ∈ C
  · rw [if_pos hx, if_pos (hCB hx)]; unfold beta
    apply le_of_eq; rw [inv_div]; field_simp
  · rw [if_neg hx]; split_ifs
    · exact mul_nonneg (inv_nonneg.2 (by positivity)) (inv_nonneg.2 (beta_nonneg _))
    · simp

/-- "Inclusion and regularity give `μ_{B_dbl} ≤ 2 μ_{B'} * ρ`": if `x - z ∈ B'` whenever `x ∈ B`,
`ρ(z) ≠ 0`, and `|B'| ≤ 2|B|`, then `μ_B ≤ 2 μ_{B'} * ρ` for a density `ρ`. -/
theorem mu_le_two_conv {B Bp : Finset G} {ρ : G → ℝ} (hρ : IsDensity ρ) (hB : B.Nonempty)
    (hsupp : ∀ x ∈ B, ∀ z, ρ z ≠ 0 → x - z ∈ Bp) (hcard : (Bp.card : ℝ) ≤ 2 * B.card) (x : G) :
    mu B x ≤ 2 * conv (mu Bp) ρ x := by
  classical
  by_cases hx : x ∈ B
  · have hBp : Bp.Nonempty := by
      obtain ⟨z, hz⟩ : ∃ z, ρ z ≠ 0 := by
        by_contra h; push Not at h
        have := hρ.2; simp [h] at this
      exact ⟨_, hsupp x hx z hz⟩
    have hval : conv (mu Bp) ρ x = (beta Bp)⁻¹ := by
      rw [conv_comm]; unfold conv
      have : ∀ z, ρ z * mu Bp (x - z) = ρ z * (beta Bp)⁻¹ := by
        intro z
        by_cases hz : ρ z = 0
        · rw [hz, zero_mul, zero_mul]
        · rw [mu_apply Bp, if_pos (hsupp x hx z hz)]
      simp_rw [this]; rw [← Finset.expect_mul, hρ.2, one_mul]
    rw [hval, mu_apply B, if_pos hx]
    have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    have hBpc : (0 : ℝ) < Bp.card := by exact_mod_cast hBp.card_pos
    unfold beta
    rw [inv_div, inv_div, ← mul_div_assoc, le_div_iff₀ hBpc, div_mul_eq_mul_div, div_le_iff₀ hBc]
    nlinarith [card_pos_real (G := G)]
  · rw [mu_apply B, if_neg hx]
    exact mul_nonneg (by norm_num) (conv_nonneg (mu_nonneg _) hρ.1 x)

/-- The averaging step: `E (μ_{B'} * ρ) h = E_y μ_{B'}(y) E_x ρ(x - y) h(x)`. -/
theorem expect_conv_mul (f ρ h : G → ℝ) :
    𝔼 x, conv f ρ x * h x = 𝔼 y, f y * 𝔼 x, ρ (x - y) * h x := by
  unfold conv
  simp_rw [Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun x _ => by ring

/-- The numerical end of T1d: `2(1/4)^p < ((1/2-σ)(2/3))^p` for `p ≥ 4` (line 927). -/
theorem holder_numeric {p : ℕ} (hp : 4 ≤ p) : 2 * ((1 : ℝ) / 4) ^ p < ((1 / 2 - sig) * (2 / 3)) ^ p := by
  set q : ℝ := (1 / 2 - sig) * (2 / 3) * 4 with hq
  have hq1 : 1 ≤ q := by rw [hq]; have := sig_le; nlinarith
  have hq4 : 2 < q ^ 4 := by
    have : q ^ 4 = 256 * ((1 / 2 - sig) * (2 / 3)) ^ 4 := by rw [hq]; ring
    rw [this]
    have hu : 2 * ((1 : ℝ) / 4) ^ 4 < ((1 / 2 - sig) * (2 / 3)) ^ 4 := unbalancing_start
    have e4 : (2 : ℝ) * (1 / 4) ^ 4 = 2 / 256 := by norm_num
    rw [e4] at hu
    linarith
  have hqp : q ^ 4 ≤ q ^ p := pow_le_pow_right₀ hq1 hp
  have e : ((1 / 2 - sig) * (2 / 3)) ^ p = q ^ p * ((1 : ℝ) / 4) ^ p := by
    rw [← mul_pow, hq]; congr 1; ring
  rw [e]
  have h4 : (0 : ℝ) < (1 / 4) ^ p := by positivity
  nlinarith

/-- **Node T1d** (lines 910-928), with the paper's objects as parameters: `β > 0`, `κ ≥ 1 - σ`;
`C ⊆ B_dbl` nonempty with `γ = |C|/|B_dbl| ≥ (2/3)^p`; the failed test `β E(μ_P*μ_P)μ_C < 1/2`; the first
inequality of (27) on `C`; `ρ = μ_V∘μ_V` with `μ_{B_dbl} ≤ 2μ_{B'}*ρ` ensured by the support condition and
`|B'| ≤ 2|B_dbl|`; `p ≥ 4` even. Then `(1/4)^p < E ρ (βF∘F)^p`. -/
theorem holder_positivity {P C Bd Bp V : Finset G} {F : G → ℝ} {β κ : ℝ} (hβ : 0 < β)
    (hκ : 1 - sig ≤ κ) (hCne : C.Nonempty) (hCB : C ⊆ Bd) {p : ℕ} (hp : 4 ≤ p) (hpe : Even p)
    (hγ : (2 / 3 : ℝ) ^ p ≤ (C.card : ℝ) / Bd.card)
    (htest : β * 𝔼 x, conv (mu P) (mu P) x * mu C x < 1 / 2)
    (h27 : ∀ x ∈ C, β * conv F F x ≤ β * conv (mu P) (mu P) x - κ)
    (hVne : V.Nonempty)
    (hsupp : ∀ x ∈ Bd, ∀ z, corr (mu V) (mu V) z ≠ 0 → x - z ∈ Bp)
    (hcard : (Bp.card : ℝ) ≤ 2 * Bd.card) :
    ((1 : ℝ) / 4) ^ p < 𝔼 x, corr (mu V) (mu V) x * (β * corr F F x) ^ p := by
  have hBd : Bd.Nonempty := hCne.mono hCB
  set g : G → ℝ := fun x => β * conv F F x with hg
  have hdC := isDensity_mu hCne
  have hdBd := isDensity_mu hBd
  have hρ : IsDensity (corr (mu V) (mu V)) := isDensity_corr (isDensity_mu hVne) (isDensity_mu hVne)
  have hγpos : 0 < (C.card : ℝ) / Bd.card := by
    have : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
    have : (0 : ℝ) < Bd.card := by exact_mod_cast hBd.card_pos
    positivity
  -- (a) the failed test and (27)
  have ha : 𝔼 x, mu C x * g x ≤ β * 𝔼 x, conv (mu P) (mu P) x * mu C x - κ := by
    have : ∀ x, mu C x * g x ≤ mu C x * (β * conv (mu P) (mu P) x - κ) := by
      intro x
      classical
      by_cases hx : x ∈ C
      · exact mul_le_mul_of_nonneg_left (h27 x hx) (mu_nonneg _ _)
      · rw [mu_apply C, if_neg hx, zero_mul, zero_mul]
    calc 𝔼 x, mu C x * g x ≤ 𝔼 x, mu C x * (β * conv (mu P) (mu P) x - κ) :=
          Finset.expect_le_expect fun x _ => this x
      _ = β * 𝔼 x, conv (mu P) (mu P) x * mu C x - κ * 𝔼 x, mu C x := by
          rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_sub_distrib]
          refine Finset.expect_congr rfl fun x _ => by ring
      _ = _ := by rw [hdC.2, mul_one]
  have hsig : 1 / 2 - sig < 𝔼 x, mu C x * |g x| := by
    have h1 : -(𝔼 x, mu C x * g x) ≤ 𝔼 x, mu C x * |g x| := by
      rw [← Finset.expect_neg_distrib]
      exact Finset.expect_le_expect fun x _ => by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (mu_nonneg _ _)
    linarith
  -- (b) Jensen
  have hb : (1 / 2 - sig) ^ p < 𝔼 x, mu C x * |g x| ^ p := by
    have h0 : 0 ≤ 1 / 2 - sig := by have := sig_le; linarith
    calc (1 / 2 - sig) ^ p < (𝔼 x, mu C x * |g x|) ^ p := pow_lt_pow_left₀ hsig h0 (by omega)
      _ ≤ _ := pow_expect_mul_le hdC (fun x => abs_nonneg _) (by omega)
  -- (c) `μ_C ≤ γ^{-1} μ_{B_dbl}`
  have hc : 𝔼 x, mu C x * |g x| ^ p ≤ ((C.card : ℝ) / Bd.card)⁻¹ * 𝔼 x, mu Bd x * |g x| ^ p := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mu_le_mu_div hCne hCB x) (by positivity)
  -- (d) `μ_{B_dbl} ≤ 2 μ_{B'} * ρ` and spectral positivity
  have hd : 𝔼 x, mu Bd x * |g x| ^ p ≤ 2 * 𝔼 x, corr (mu V) (mu V) x * (β * corr F F x) ^ p := by
    have hpow : ∀ x, |g x| ^ p = (β * conv F F x) ^ p := fun x => by rw [hpe.pow_abs]
    calc 𝔼 x, mu Bd x * |g x| ^ p ≤ 𝔼 x, (2 * conv (mu Bp) (corr (mu V) (mu V)) x) * |g x| ^ p :=
          Finset.expect_le_expect fun x _ =>
            mul_le_mul_of_nonneg_right (mu_le_two_conv hρ hBd hsupp hcard x) (by positivity)
      _ = 2 * 𝔼 y, mu Bp y * 𝔼 x, corr (mu V) (mu V) (x - y) * (β * conv F F x) ^ p := by
          simp_rw [mul_assoc, ← Finset.mul_expect, hpow]; rw [expect_conv_mul]
      _ ≤ 2 * 𝔼 y, mu Bp y * 𝔼 x, corr (mu V) (mu V) x * (β * corr F F x) ^ p := by
          refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun y _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (spectral_positivity_mu V F y p hβ.le) (mu_nonneg _ _)
      _ ≤ 2 * 𝔼 x, corr (mu V) (mu V) x * (β * corr F F x) ^ p := by
          rw [← Finset.expect_mul]
          classical
          by_cases hBp : Bp.Nonempty
          · rw [expect_mu hBp, one_mul]
          · rw [not_nonempty_iff_eq_empty] at hBp
            have : ∀ y, mu Bp y = 0 := fun y => by rw [mu_apply, hBp]; simp
            simp only [this, Finset.expect_const_zero, zero_mul, mul_zero]
            exact mul_nonneg (by norm_num) (moments_corr_nonneg_mu V F p hβ.le)
  -- (e) combine
  have hE := moments_corr_nonneg_mu V F p hβ.le
  set E := 𝔼 x, corr (mu V) (mu V) x * (β * corr F F x) ^ p
  have h1 : (1 / 2 - sig) ^ p < ((C.card : ℝ) / Bd.card)⁻¹ * (2 * E) := by
    calc (1 / 2 - sig) ^ p < _ := hb
      _ ≤ _ := hc
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hγpos.le)
  rw [inv_mul_eq_div, lt_div_iff₀ hγpos] at h1
  have h2 : (2 / 3 : ℝ) ^ p * (1 / 2 - sig) ^ p ≤ (C.card / Bd.card) * (1 / 2 - sig) ^ p :=
    mul_le_mul_of_nonneg_right hγ (pow_nonneg (by have := sig_le; linarith) p)
  have h3 := holder_numeric hp
  have e : ((1 / 2 - sig) * (2 / 3)) ^ p = (2 / 3 : ℝ) ^ p * (1 / 2 - sig) ^ p := by
    rw [mul_pow, mul_comm]
  linarith

end LeanProofs.E142.RepeatedSmoothing
