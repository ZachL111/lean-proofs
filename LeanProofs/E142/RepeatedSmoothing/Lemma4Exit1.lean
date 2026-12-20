import LeanProofs.Common.Fourier
import LeanProofs.Common.LocalSpectrum
import LeanProofs.E142.RepeatedSmoothing.Lemma4Energy

/-!
# repeated-smoothing, Lemma 4: the first exit (node L4a)

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 392-398. "Fix a large constant `T`. If
`t ≤ T`, apply Lemma 2 to `q` with `δ = e^{-T/2}/10`, `ν = 1/10`. The omitted part of `β ∑ |f̂|²|q̂|²` is at
most `δ² e^a ≤ e^v/100`, since `f` has mean at most one. Thus `β‖f*μ_C‖₂² ≥ e^v/2`, dropping `|q̂|² ≤ 1` on
the retained characters. This costs `O_T(m)` added rank."

* `l4_norm_one_sub_ft_mu_le`: `|1 - μ̂_C(χ)| ≤ ν` if `|1 - χ(x)| ≤ ν` on `C`.
* `l4_l2sq_conv_le_spectral`: `‖f*q‖₂² ≤ δ²‖f‖₂² + (100/81)‖f*μ_C‖₂²` (Parseval, character by character).
* `exit1_energy`: `β‖f*μ_C‖₂² ≥ e^v/2` when `t = a - v ≤ T`.
* `exit1`: the exit with the set `C` from `local_spectrum`: rank `< d + 65·100 e^T m`, the radius bounds.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- If every `x ∈ C` has `|1 - χ(x)| ≤ ν` then `|1 - μ̂_C(χ)| ≤ ν`. -/
theorem l4_norm_one_sub_ft_mu_le {C : Finset G} (hC : C.Nonempty) (χ : AddChar G ℂ) {ν : ℝ}
    (h : ∀ x ∈ C, ‖1 - χ x‖ ≤ ν) : ‖1 - ft (mu C) χ‖ ≤ ν := by
  have h1 : (1 : ℂ) - ft (mu C) χ = 𝔼 x, (mu C x : ℂ) * (1 - conj (χ x)) := by
    unfold ft
    have h0 : (1 : ℂ) = 𝔼 x, (mu C x : ℂ) := by
      rw [← Complex.ofReal_expect, expect_mu hC]; simp
    conv_lhs => rw [h0]
    rw [← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun x _ => by ring
  rw [h1]
  refine (RCLike.norm_expect_le (K := ℝ)).trans ?_
  calc 𝔼 x, ‖(mu C x : ℂ) * (1 - conj (χ x))‖ ≤ 𝔼 x, mu C x * ν :=
        Finset.expect_le_expect fun x _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mu_nonneg C x)]
          by_cases hx : x ∈ C
          · have e : ‖(1 : ℂ) - conj (χ x)‖ = ‖1 - χ x‖ := by
              rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj]
            rw [e]; exact mul_le_mul_of_nonneg_left (h x hx) (mu_nonneg C x)
          · have e : mu C x = 0 := by classical rw [mu_apply, if_neg hx]
            rw [e]; simp
    _ = ν := by rw [← Finset.expect_mul, expect_mu hC, one_mul]

/-- Parseval, character by character: the characters with `|q̂| < δ` contribute at most `δ²‖f‖₂²`; on the
others `|μ̂_C| ≥ 9/10` and `|q̂| ≤ 1`. -/
theorem l4_l2sq_conv_le_spectral (f : G → ℝ) {q : G → ℝ} (hq : IsDensity q) {C : Finset G}
    (hC : C.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsp : ∀ x ∈ C, ∀ χ : AddChar G ℂ, δ ≤ ‖ft q χ‖ → ‖1 - χ x‖ ≤ 1 / 10) :
    l2sq (conv f q) ≤ δ ^ 2 * l2sq f + 100 / 81 * l2sq (conv f (mu C)) := by
  rw [parseval, parseval f, parseval (conv f (mu C)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun χ _ => ?_
  rw [ft_conv, ft_conv, norm_mul, norm_mul, mul_pow, mul_pow]
  have hf := sq_nonneg ‖ft f χ‖
  have hq0 := norm_nonneg (ft q χ)
  by_cases hχ : δ ≤ ‖ft q χ‖
  · have h1 := l4_norm_one_sub_ft_mu_le hC χ (fun x hx => hsp x hx χ hχ)
    have h2 : 9 / 10 ≤ ‖ft (mu C) χ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (ft (mu C) χ)
      rw [norm_one] at this; linarith
    have h3 : ‖ft q χ‖ ≤ 1 := norm_ft_le_one hq χ
    have h4 : ‖ft q χ‖ ^ 2 ≤ 1 := by nlinarith
    have h5 : 81 / 100 ≤ ‖ft (mu C) χ‖ ^ 2 := by nlinarith
    nlinarith [mul_nonneg hf (sq_nonneg δ), mul_le_mul_of_nonneg_left h4 hf,
      mul_le_mul_of_nonneg_left h5 hf]
  · rw [not_le] at hχ
    have h4 : ‖ft q χ‖ ^ 2 ≤ δ ^ 2 := by nlinarith
    nlinarith [mul_nonneg hf (sq_nonneg ‖ft (mu C) χ‖), mul_le_mul_of_nonneg_left h4 hf]

/-- The energy at the first exit: with `δ = e^{-T/2}/10`, `ν = 1/10` and `t = a - v ≤ T`,
`β‖f*μ_C‖₂² ≥ e^v/2`. -/
theorem exit1_energy {β a T : ℝ} {f q : G → ℝ} (hβ : 0 < β) (hf : IsSubdensity f)
    (hcap : ∀ x, β * f x ≤ Real.exp a) (hq : IsDensity q) {C : Finset G} (hC : C.Nonempty)
    (hsp : ∀ x ∈ C, ∀ χ : AddChar G ℂ, Real.exp (-T / 2) / 10 ≤ ‖ft q χ‖ → ‖1 - χ x‖ ≤ 1 / 10)
    (hpos : 0 < β * l2sq (conv f q)) (ht : a - Real.log (β * l2sq (conv f q)) ≤ T) :
    β * l2sq (conv f q) / 2 ≤ β * l2sq (conv f (mu C)) := by
  have h1 := l4_l2sq_conv_le_spectral f hq hC (by positivity : 0 ≤ Real.exp (-T / 2) / 10) hsp
  have h2 : β * l2sq f ≤ Real.exp a := l4_mul_l2sq_le_exp hf hcap
  have h3 : (Real.exp (-T / 2) / 10) ^ 2 = Real.exp (-T) / 100 := by
    rw [div_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
  have h4 : Real.exp (-T) * Real.exp a ≤ β * l2sq (conv f q) := by
    rw [← Real.exp_add]
    calc Real.exp (-T + a) ≤ Real.exp (Real.log (β * l2sq (conv f q))) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := Real.exp_log hpos
  rw [h3] at h1
  have h5 := mul_le_mul_of_nonneg_left h1 hβ.le
  have h6 : Real.exp (-T) * (β * l2sq f) ≤ Real.exp (-T) * Real.exp a :=
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  nlinarith

/-- `ι ω ≤ 1/(10^4 d)` when `ι ≤ L` and `L ≥ 1`. -/
theorem l4_idx_mul_omega_le {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 1 ≤ L) {ι : ℕ} (hι : (ι : ℝ) ≤ L) :
    (ι : ℝ) * omega d L ≤ 1 / (10 ^ 4 * (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hι0 : (0 : ℝ) ≤ ι := Nat.cast_nonneg _
  unfold omega
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (ι : ℝ) ≤ L ^ 2 := by nlinarith
  have h2 : (ι : ℝ) * (10 ^ 4 * (d : ℝ)) ≤ L ^ 2 * (10 ^ 4 * (d : ℝ)) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

/-- **The first exit** (lines 392-398). At a state with `t = a - v ≤ T`, Lemma 2 (in the form
`local_spectrum`, with `δ = e^{-T/2}/10`, `ν = 1/10`) gives a regular `C` whose frequency set contains that of
`V`, with fewer than `65·100 e^T m` new frequencies, radius between `r(V)/(10·41600000 d² ·100 e^T m)` and
`r(V)`, and `β‖f*μ_C‖₂² ≥ e^v/2`. -/
theorem exit1 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ)
    {q : G → ℝ} {m L : ℝ} {ι : ℕ} (hq : IsDensity q) (hcost : HasPointCost q Γ ρ L m ι) (hm : 1 ≤ m)
    (hL : 1 ≤ L) (hι : (ι : ℝ) ≤ L) {β a T : ℝ} {f : G → ℝ} (hβ : 0 < β) (hf : IsSubdensity f)
    (hcap : ∀ x, β * f x ≤ Real.exp a) (hT : 0 ≤ T) (hpos : 0 < β * l2sq (conv f q))
    (ht : a - Real.log (β * l2sq (conv f q)) ≤ T) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), Γ ⊆ Γ' ∧
      (Γ'.card : ℝ) ≤ Γ.card + 6500 * Real.exp T * m ∧
      IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧
      ρ / (41600000000 * Real.exp T * ((Γ.card : ℝ) ^ 2 * m)) ≤ ρ' ∧ ρ' ≤ ρ ∧
      β * l2sq (conv f q) / 2 ≤ β * l2sq (conv f (mu (bohr Γ' ρ'))) := by
  have hd : 0 < Γ.card := hV.1.card_pos
  have hd' : (0 : ℝ) < Γ.card := by exact_mod_cast hd
  have hδ0 : 0 < Real.exp (-T / 2) / 10 := by positivity
  have hδ1 : Real.exp (-T / 2) / 10 ≤ 1 := by
    have : Real.exp (-T / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hinv : (Real.exp (-T / 2) / 10)⁻¹ ^ 2 = 100 * Real.exp T := by
    rw [inv_div, div_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (-T / 2) = -T := by push_cast; ring
    rw [this, Real.exp_neg, div_inv_eq_mul]; norm_num
  have hsupp : ∀ x, q x ≠ 0 → x ∈ bohr Γ ((1 + 1 / (200 * (Γ.card : ℝ))) * ρ) := by
    intro x hx
    refine bohr_mono Γ ?_ (hcost.1 x hx)
    refine mul_le_mul_of_nonneg_right ?_ hV.2.1.le
    have h1 := l4_idx_mul_omega_le hd hL hι
    have h2 : 1 / (10 ^ 4 * (Γ.card : ℝ)) ≤ 1 / (200 * (Γ.card : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  classical
  obtain ⟨Γ₁, ρ', hcard, hV', hreg', hlo, hhi, hsp⟩ :=
    local_spectrum hV hreg hq hm hsupp hcost.2 hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  rw [hinv] at hcard hlo
  have hC : (bohr (Γ ∪ Γ₁) ρ').Nonempty := bohr_nonempty _ hV'.2.1.le
  have hR : 1 ≤ 100 * Real.exp T * m := by
    have : 1 ≤ Real.exp T := Real.one_le_exp hT
    nlinarith
  refine ⟨Γ ∪ Γ₁, ρ', Finset.subset_union_left, ?_, hV', hreg', ?_, hhi,
    exit1_energy hβ hf hcap hq hC hsp hpos ht⟩
  · have h1 : (⌈64 * (100 * Real.exp T * m)⌉₊ : ℝ) < 64 * (100 * Real.exp T * m) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : ((Γ ∪ Γ₁).card : ℝ) ≤ (Γ.card : ℝ) + (Γ₁.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Γ Γ₁
    have h3 : (Γ₁.card : ℝ) < (⌈64 * (100 * Real.exp T * m)⌉₊ : ℝ) := by exact_mod_cast hcard
    linarith
  · refine le_trans (le_of_eq ?_) hlo
    field_simp
    ring

end LeanProofs.E142.RepeatedSmoothing
