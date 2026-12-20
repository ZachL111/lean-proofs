import LeanProofs.Common.BoundedPartSpectral

/-!
# Bounded part of the second moment: the end of the proof (RS lines 634-642, RP lines 698-706)

`spectral_finish`: given the almost periods (L5c) on `kU - kU` and a set `C` on which the spectrum
`{|μ̂_U| ≥ 1/2}` is `ν`-close to `1`, with `(ν + 2·4^{-k}) Q/T ≤ ξ` and `2ξ ≤ η₀ Q/T`,
`β ‖f * μ_C * q‖_2^2 ≥ (1-2η₀)^2 Q`. The chain is the paper's:
`(1-2η₀)Q/T ≤ Φ(0) - 2ξ ≤ E_{w∼Ω, z∼μ_C} Φ(w+z) = 𝔼 φ (g * μ_C * Ω) ≤ ‖φ‖_2 ‖g * μ_C‖_2`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem expect_conv_isDensity_le {f q : G → ℝ} (hf : IsSubdensity f) (hq : IsDensity q) :
    𝔼 x, conv f q x ≤ 1 := by
  rw [expect_conv, hq.2, mul_one]; exact hf.2

/-- **L5d, the spectral finish.** -/
theorem spectral_finish {f q : G → ℝ} {β T η₀ ξ ν : ℝ} {U C : Finset G} {k : ℕ}
    (hβ : 0 < β) (hf : IsSubdensity f) (hq : IsDensity q) (hT : 0 < T)
    (htail : 𝔼 x, conv f q x * (β * conv f q x) * (if T ≤ β * conv f q x then (1 : ℝ) else 0) <
      η₀ * (β * l2sq (conv f q)))
    (hη : 2 * η₀ ≤ 1) (hU : U.Nonempty) (hC : C.Nonempty) (hk : 1 ≤ k) (hν : 0 ≤ ν)
    (hper : ∀ t ∈ kDiff U k, |corr (conv f q) (capFn β T (conv f q)) t -
      corr (conv f q) (capFn β T (conv f q)) 0| ≤ ξ)
    (hspec : ∀ x ∈ C, ∀ χ : AddChar G ℂ, 1 / 2 ≤ ‖ft (mu U) χ‖ → ‖1 - χ x‖ ≤ ν)
    (hνk : (ν + 2 * (1 / 4) ^ k) * (β * l2sq (conv f q) / T) ≤ ξ)
    (hξ : 2 * ξ ≤ η₀ * (β * l2sq (conv f q)) / T) :
    (1 - 2 * η₀) ^ 2 * (β * l2sq (conv f q)) ≤ β * l2sq (conv (conv f (mu C)) q) := by
  set g := conv f q with hg
  set Q := β * l2sq g with hQ
  set φ := capFn β T g with hφ
  set Φ := corr g φ with hΦ
  have hg0 : ∀ x, 0 ≤ g x := conv_nonneg hf.1 hq.1
  obtain ⟨-, hΦ0, -, hφ2⟩ := l5a_bounds hβ hT hg0 (expect_conv_isDensity_le hf hq) htail
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set Ω := convPow (corr (mu U) (mu U)) j with hΩ
  have hΩd : IsDensity Ω :=
    isDensity_convPow (isDensity_corr (isDensity_mu hU) (isDensity_mu hU)) j
  have hQ0 : 0 ≤ Q := mul_nonneg hβ.le (Finset.expect_nonneg (fun x _ => sq_nonneg _))
  -- (i) the loss from `Φ(0)` to `E_{w∼Ω} Φ(w)` is at most `ξ`
  have h1 : Φ 0 - ξ ≤ 𝔼 y, Ω y * Φ y := by
    have e : 𝔼 y, Ω y * Φ y - Φ 0 = 𝔼 y, Ω y * (Φ y - Φ 0) := by
      simp_rw [mul_sub]
      rw [Finset.expect_sub_distrib, ← Finset.expect_mul, hΩd.2, one_mul]
    have hpt : ∀ y, -(ξ * Ω y) ≤ Ω y * (Φ y - Φ 0) := by
      intro y
      by_cases hy : Ω y = 0
      · simp [hy]
      · have habs := hper y (mem_kDiff_of_convPow_ne_zero j y hy)
        have hΩy := hΩd.1 y
        have := (abs_le.1 habs).1
        nlinarith
    have h : 𝔼 y, -(ξ * Ω y) ≤ 𝔼 y, Ω y * (Φ y - Φ 0) := Finset.expect_le_expect (fun y _ => hpt y)
    rw [Finset.expect_neg_distrib, ← Finset.mul_expect, hΩd.2, mul_one] at h
    linarith
  -- (ii) smoothing by `μ_C` costs at most `ξ`
  have hsumΦ : ∑ χ : AddChar G ℂ, ‖ft Φ χ‖ ≤ Q / T := by
    refine (sum_norm_ft_corr_le g φ).trans ?_
    rw [← Real.sqrt_mul (l2sq_nonneg g)]
    have hl : l2sq g * l2sq φ ≤ (Q / T) ^ 2 := by
      have hlg : l2sq g = Q / β := by rw [hQ]; field_simp
      calc l2sq g * l2sq φ ≤ Q / β * (β * Q / T ^ 2) := by
            rw [hlg]; exact mul_le_mul_of_nonneg_left hφ2 (by positivity)
        _ = (Q / T) ^ 2 := by field_simp
    calc Real.sqrt (l2sq g * l2sq φ) ≤ Real.sqrt ((Q / T) ^ 2) := Real.sqrt_le_sqrt hl
      _ = Q / T := Real.sqrt_sq (by positivity)
  have h2 := abs_expect_smooth_sub_le hU hC hν j hspec Φ
  have h3 : 𝔼 y, Ω y * Φ y - ξ ≤ 𝔼 y, conv Ω (mu C) y * Φ y := by
    have e : 𝔼 y, (conv Ω (mu C) y - Ω y) * Φ y = 𝔼 y, conv Ω (mu C) y * Φ y - 𝔼 y, Ω y * Φ y := by
      simp_rw [sub_mul]; rw [Finset.expect_sub_distrib]
    have hb : (ν + 2 * (1 / 4) ^ (j + 1)) * ∑ χ : AddChar G ℂ, ‖ft Φ χ‖ ≤ ξ :=
      (mul_le_mul_of_nonneg_left hsumΦ (by positivity)).trans hνk
    have := (abs_le.1 (h2.trans hb)).1
    rw [e] at this; linarith
  -- (iii) Cauchy-Schwarz and Young
  have h4 : 𝔼 y, conv Ω (mu C) y * Φ y = 𝔼 u, φ u * conv g (conv Ω (mu C)) u :=
    expect_mul_corr_eq g φ _
  have h5 := expect_mul_le_sqrt φ (conv g (conv Ω (mu C)))
  have h6 : l2sq (conv g (conv Ω (mu C))) ≤ l2sq (conv (conv f (mu C)) q) := by
    have e1 : conv g (conv Ω (mu C)) = conv (conv g (mu C)) Ω := by
      funext x; rw [← conv_assoc, conv_right_comm]
    have e2 : conv g (mu C) = conv (conv f (mu C)) q := by
      funext x; rw [hg, conv_right_comm]
    rw [e1]
    calc l2sq (conv (conv g (mu C)) Ω) ≤ l2sq (conv g (mu C)) := l2sq_conv_le _ hΩd
      _ = l2sq (conv (conv f (mu C)) q) := by rw [e2]
  -- combine
  set X := l2sq (conv (conv f (mu C)) q) with hX
  have hX0 : 0 ≤ X := Finset.expect_nonneg (fun x _ => sq_nonneg _)
  have hA : (1 - 2 * η₀) * Q / T ≤ Real.sqrt (β * Q / T ^ 2) * Real.sqrt X := by
    have hφs : Real.sqrt (l2sq φ) ≤ Real.sqrt (β * Q / T ^ 2) := Real.sqrt_le_sqrt hφ2
    have hXs : Real.sqrt (l2sq (conv g (conv Ω (mu C)))) ≤ Real.sqrt X := Real.sqrt_le_sqrt h6
    have hmain : (1 - 2 * η₀) * Q / T ≤ 𝔼 u, φ u * conv g (conv Ω (mu C)) u := by
      have : (1 - 2 * η₀) * Q / T ≤ Φ 0 - 2 * ξ := by
        have e : (1 - 2 * η₀) * Q / T = (1 - η₀) * Q / T - η₀ * Q / T := by ring
        rw [e]; linarith
      linarith
    calc (1 - 2 * η₀) * Q / T ≤ 𝔼 u, φ u * conv g (conv Ω (mu C)) u := hmain
      _ ≤ Real.sqrt (l2sq φ) * Real.sqrt (l2sq (conv g (conv Ω (mu C)))) := h5
      _ ≤ Real.sqrt (β * Q / T ^ 2) * Real.sqrt X :=
          mul_le_mul hφs hXs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hA0 : 0 ≤ (1 - 2 * η₀) * Q / T := div_nonneg (mul_nonneg (by linarith) hQ0) hT.le
  have hsq := pow_le_pow_left₀ hA0 hA 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hX0] at hsq
  -- `(1-2η₀)² Q² / T² ≤ (β Q / T²) X`
  have hsq' : (1 - 2 * η₀) ^ 2 * Q * Q ≤ β * X * Q := by
    have hT2 : (0 : ℝ) < T ^ 2 := by positivity
    have : ((1 - 2 * η₀) * Q / T) ^ 2 = (1 - 2 * η₀) ^ 2 * Q * Q / T ^ 2 := by ring
    rw [this, show β * Q / T ^ 2 * X = β * X * Q / T ^ 2 by ring, div_le_div_iff_of_pos_right hT2] at hsq
    exact hsq
  rcases hQ0.lt_or_eq with hQpos | hQzero
  · exact le_of_mul_le_mul_right hsq' hQpos
  · rw [← hQzero, mul_zero]; exact mul_nonneg hβ.le hX0

end LeanProofs.FinAnalysis
