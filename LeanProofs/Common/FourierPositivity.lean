import LeanProofs.Common.Fourier
import Mathlib.Analysis.Complex.Order


open Finset
open scoped BigOperators ComplexConjugate ComplexOrder

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem complex_eq_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : z = (z.re : ℂ) := by
  obtain ⟨_, him⟩ := Complex.nonneg_iff.1 h
  exact Complex.ext (by simp) (by simp [← him])

/-- `(f ∘ f)^ = |f̂|^2` for real `f`. -/
theorem ft_corr_self (f : G → ℝ) (χ : AddChar G ℂ) : ft (corr f f) χ = ((‖ft f χ‖ ^ 2 : ℝ) : ℂ) := by
  rw [ft_corr, Complex.conj_mul']; push_cast; rfl

/-- `f ∘ f` has nonnegative Fourier transform. -/
theorem ft_corr_self_nonneg (f : G → ℝ) (χ : AddChar G ℂ) : 0 ≤ ft (corr f f) χ := by
  rw [ft_corr_self]; exact Complex.zero_le_real.2 (by positivity)

/-- `𝔼_x ρ(x - y) ψ(x) = ψ(y) conj(ρ̂(ψ))` for real `ρ`. -/
theorem expect_translate_mul_char (ρ : G → ℝ) (ψ : AddChar G ℂ) (y : G) :
    𝔼 x, (ρ (x - y) : ℂ) * ψ x = ψ y * conj (ft ρ ψ) := by
  rw [conj_ft, Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.subRight y) _ _ fun x => ?_
  simp only [Equiv.subRight_apply]
  have : ψ x = ψ y * ψ (x - y) := by rw [← AddChar.map_add_eq_mul, add_sub_cancel]
  rw [this]; ring

/-- Expansion of a weighted moment of a trigonometric polynomial `∑_χ a(χ) χ`. -/
theorem expect_translate_mul_pow_expand (ρ : G → ℝ) (a : AddChar G ℂ → ℂ) (p : ℕ) (y : G) :
    𝔼 x, (ρ (x - y) : ℂ) * (∑ χ : AddChar G ℂ, a χ * χ x) ^ p =
      ∑ c : Fin p → AddChar G ℂ,
        (∏ i, a (c i)) * ((∏ i, c i) y * conj (ft ρ (∏ i, c i))) := by
  have hpow : ∀ x, (∑ χ : AddChar G ℂ, a χ * χ x) ^ p =
      ∑ c : Fin p → AddChar G ℂ, (∏ i, a (c i)) * (∏ i, c i) x := by
    intro x
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib, AddChar.prod_apply]
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← expect_translate_mul_char, Finset.mul_expect]
  exact Finset.expect_congr rfl fun x _ => by ring

/-- `(f * g)(x) = ∑_χ f̂(χ) ĝ(χ) χ(x)`. -/
theorem conv_eq_sum (f g : G → ℝ) (x : G) :
    (conv f g x : ℂ) = ∑ χ : AddChar G ℂ, (ft f χ * ft g χ) * χ x := by
  rw [ft_inversion]; simp_rw [ft_conv]

/-- `(f ∘ g)(x) = ∑_χ conj(f̂(χ)) ĝ(χ) χ(x)` for real `f, g`. -/
theorem corr_eq_sum (f g : G → ℝ) (x : G) :
    (corr f g x : ℂ) = ∑ χ : AddChar G ℂ, (conj (ft f χ) * ft g χ) * χ x := by
  rw [ft_inversion]; simp_rw [ft_corr]

/-- The `p`-th moment of `F ∘ F` under `ρ`, expanded: a sum of nonnegative terms when `ρ̂ ≥ 0`. -/
theorem expect_mul_corr_pow_eq (F ρ : G → ℝ) (hρ : ∀ χ, 0 ≤ ft ρ χ) (p : ℕ) :
    𝔼 x, ρ x * corr F F x ^ p =
      ∑ c : Fin p → AddChar G ℂ, (∏ i, ‖ft F (c i)‖ ^ 2) * (ft ρ (∏ i, c i)).re := by
  have h : ((𝔼 x, ρ x * corr F F x ^ p : ℝ) : ℂ) =
      ((∑ c : Fin p → AddChar G ℂ, (∏ i, ‖ft F (c i)‖ ^ 2) * (ft ρ (∏ i, c i)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    have e : ∀ x, ((ρ x * corr F F x ^ p : ℝ) : ℂ) = (ρ (x - 0) : ℂ) *
        (∑ χ : AddChar G ℂ, (conj (ft F χ) * ft F χ) * χ x) ^ p := by
      intro x; rw [← corr_eq_sum, sub_zero]; push_cast; rfl
    simp_rw [e]
    rw [expect_translate_mul_pow_expand]
    simp only [AddChar.map_zero_eq_one, one_mul]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← complex_eq_re_of_nonneg (hρ _)]
    have hc : conj (ft ρ (∏ i, c i)) = ft ρ (∏ i, c i) := by
      rw [complex_eq_re_of_nonneg (hρ (∏ i, c i)), Complex.conj_ofReal]
    rw [hc]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.conj_mul']
  exact_mod_cast h

/-- All integer moments of `F ∘ F` under a weight `ρ` with nonnegative transform are nonnegative
("All integer moments of `β F_P ∘ F_P` under `ρ` are nonnegative by Fourier positivity",
`repeated-smoothing` line 926). -/
theorem expect_mul_corr_pow_nonneg (F ρ : G → ℝ) (hρ : ∀ χ, 0 ≤ ft ρ χ) (p : ℕ) :
    0 ≤ 𝔼 x, ρ x * corr F F x ^ p := by
  rw [expect_mul_corr_pow_eq F ρ hρ p]
  refine Finset.sum_nonneg fun c _ => mul_nonneg (Finset.prod_nonneg fun i _ => by positivity) ?_
  exact (Complex.nonneg_iff.1 (hρ _)).1

/-- **Spectral positivity** (`repeated-smoothing` lines 918-924, map node F4): for real `F`, a real
weight `ρ` with nonnegative Fourier transform, any translate `ρ_y = ρ(· - y)` and any `p ∈ ℕ`,
`𝔼 ρ_y (F * F)^p ≤ 𝔼 ρ (F ∘ F)^p`. -/
theorem expect_translate_conv_pow_le (F ρ : G → ℝ) (hρ : ∀ χ, 0 ≤ ft ρ χ) (y : G) (p : ℕ) :
    𝔼 x, ρ (x - y) * conv F F x ^ p ≤ 𝔼 x, ρ x * corr F F x ^ p := by
  rw [expect_mul_corr_pow_eq F ρ hρ p]
  set L := 𝔼 x, ρ (x - y) * conv F F x ^ p
  have hL : (L : ℂ) = ∑ c : Fin p → AddChar G ℂ,
      (∏ i, (ft F (c i) * ft F (c i))) * ((∏ i, c i) y * conj (ft ρ (∏ i, c i))) := by
    simp only [L]
    rw [Complex.ofReal_expect]
    have e : ∀ x, ((ρ (x - y) * conv F F x ^ p : ℝ) : ℂ) = (ρ (x - y) : ℂ) *
        (∑ χ : AddChar G ℂ, (ft F χ * ft F χ) * χ x) ^ p := by
      intro x; rw [← conv_eq_sum]; push_cast; rfl
    simp_rw [e]
    exact expect_translate_mul_pow_expand ρ _ p y
  calc L ≤ ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self L
    _ ≤ ∑ c : Fin p → AddChar G ℂ,
          ‖(∏ i, (ft F (c i) * ft F (c i))) * ((∏ i, c i) y * conj (ft ρ (∏ i, c i)))‖ := by
        rw [hL]; exact norm_sum_le _ _
    _ = ∑ c : Fin p → AddChar G ℂ, (∏ i, ‖ft F (c i)‖ ^ 2) * (ft ρ (∏ i, c i)).re := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [norm_mul, norm_mul, norm_prod, AddChar.norm_apply, Complex.norm_conj, one_mul]
        congr 1
        · exact Finset.prod_congr rfl fun i _ => by rw [norm_mul, sq]
        · conv_lhs => rw [complex_eq_re_of_nonneg (hρ (∏ i, c i))]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.nonneg_iff.1 (hρ _)).1]

/-- Spectral positivity with a nonnegative scalar `c`, the form used at `repeated-smoothing` line 920
(`c = β`): `𝔼 ρ_y (c F * F)^p ≤ 𝔼 ρ (c F ∘ F)^p`. -/
theorem expect_translate_smul_conv_pow_le (F ρ : G → ℝ) (hρ : ∀ χ, 0 ≤ ft ρ χ) (y : G) (p : ℕ)
    {c : ℝ} (hc : 0 ≤ c) :
    𝔼 x, ρ (x - y) * (c * conv F F x) ^ p ≤ 𝔼 x, ρ x * (c * corr F F x) ^ p := by
  simp_rw [mul_pow, mul_left_comm _ (c ^ p)]
  rw [← Finset.mul_expect, ← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (expect_translate_conv_pow_le F ρ hρ y p) (pow_nonneg hc p)

/-- The weight of `repeated-smoothing` line 917: `ρ = μ_V ∘ μ_V` has nonnegative transform. -/
theorem ft_corr_mu_mu_nonneg (V : Finset G) (χ : AddChar G ℂ) : 0 ≤ ft (corr (mu V) (mu V)) χ :=
  ft_corr_self_nonneg _ χ

/-- Node F4 exactly as used at `repeated-smoothing` lines 917-924: for `ρ = μ_V ∘ μ_V`, any translate
`ρ_y`, real `F`, `c ≥ 0` and `p ∈ ℕ`: `𝔼 ρ_y (c F * F)^p ≤ 𝔼 ρ (c F ∘ F)^p`. -/
theorem spectral_positivity_mu (V : Finset G) (F : G → ℝ) (y : G) (p : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    𝔼 x, corr (mu V) (mu V) (x - y) * (c * conv F F x) ^ p ≤
      𝔼 x, corr (mu V) (mu V) x * (c * corr F F x) ^ p :=
  expect_translate_smul_conv_pow_le F _ (ft_corr_mu_mu_nonneg V) y p hc

/-- `repeated-smoothing` line 926 for `ρ = μ_V ∘ μ_V`: `𝔼 ρ (c F ∘ F)^k ≥ 0` for every `k ∈ ℕ`, `c ≥ 0`. -/
theorem moments_corr_nonneg_mu (V : Finset G) (F : G → ℝ) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ 𝔼 x, corr (mu V) (mu V) x * (c * corr F F x) ^ k := by
  simp_rw [mul_pow, mul_left_comm _ (c ^ k)]
  rw [← Finset.mul_expect]
  exact mul_nonneg (pow_nonneg hc k)
    (expect_mul_corr_pow_nonneg F _ (ft_corr_mu_mu_nonneg V) k)

end LeanProofs.FinAnalysis
