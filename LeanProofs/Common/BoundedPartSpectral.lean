import LeanProofs.Common.BoundedPartAP
import LeanProofs.Common.Fourier
import LeanProofs.Common.FourierPositivity

/-!
# Bounded part of the second moment, step L5d: the spectral finish

`repeated-smoothing` Lemma 5, RS lines 623-642, and `replica-permutation` / `coupled-skipping`
Lemma 2.5, RP lines 695-706. With `Ω = (μ_U ∘ μ_U)^{*k}` (supported on `kU - kU`, `Ω̂ = |μ̂_U|^{2k}`) and a
Bohr set `C` on which every character of the spectrum `{|μ̂_U| ≥ 1/2}` is within `ν` of `1`:
`|E_{w∼Ω, z∼μ_C}(Φ(w+z) - Φ(w))| ≤ (ν + 2·4^{-k}) ∑ |Φ̂|`, `∑ |Φ̂| ≤ ‖g‖_2 ‖φ‖_2`, and the loss from
`Φ(0)` is at most `2ξ`; Cauchy-Schwarz and Young give (16).

`convPow D j` is the `(j+1)`-fold convolution power `D^{*(j+1)}`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `convPow D j = D * D * ⋯ * D` (`j + 1` factors). -/
noncomputable def convPow (D : G → ℝ) : ℕ → G → ℝ
  | 0 => D
  | j + 1 => conv (convPow D j) D

theorem isDensity_convPow {D : G → ℝ} (hD : IsDensity D) : ∀ j, IsDensity (convPow D j)
  | 0 => hD
  | j + 1 => (isDensity_convPow hD j).conv hD

theorem ft_convPow (D : G → ℝ) (χ : AddChar G ℂ) : ∀ j, ft (convPow D j) χ = ft D χ ^ (j + 1)
  | 0 => by simp [convPow]
  | j + 1 => by rw [convPow, ft_conv, ft_convPow D χ j]; ring

theorem expect_corr_eq (f g : G → ℝ) : 𝔼 z, corr f g z = (𝔼 x, f x) * 𝔼 x, g x := by
  unfold corr
  rw [Finset.expect_comm, Finset.expect_mul]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [← Finset.mul_expect]
  congr 1
  exact Fintype.expect_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)

theorem isDensity_corr {f g : G → ℝ} (hf : IsDensity f) (hg : IsDensity g) : IsDensity (corr f g) :=
  ⟨fun z => Finset.expect_nonneg (fun y _ => mul_nonneg (hf.1 y) (hg.1 _)),
    by rw [expect_corr_eq, hf.2, hg.2, one_mul]⟩

/-! ### The support of `Ω` lies in `kU - kU` -/

theorem exists_of_corr_mu_ne_zero {U : Finset G} {t : G} (h : corr (mu U) (mu U) t ≠ 0) :
    ∃ y ∈ U, y + t ∈ U := by
  by_contra hc
  push Not at hc
  apply h
  unfold corr
  refine Finset.expect_eq_zero (fun y _ => ?_)
  by_cases hy : y ∈ U
  · have : mu U (y + t) = 0 := by
      unfold mu; exact Set.indicator_of_notMem (by simpa using hc y hy) _
    rw [this, mul_zero]
  · have : mu U y = 0 := by
      unfold mu; exact Set.indicator_of_notMem (by simpa using hy) _
    rw [this, zero_mul]

theorem mem_kDiff_one {U : Finset G} {y t : G} (hy : y ∈ U) (hyt : y + t ∈ U) : t ∈ kDiff U 1 :=
  ⟨fun _ => y + t, fun _ => y, fun _ => hyt, fun _ => hy, by simp⟩

theorem add_mem_kDiff_succ {U : Finset G} {s t : G} {j : ℕ} (hs : s ∈ kDiff U j)
    (ht : t ∈ kDiff U 1) : s + t ∈ kDiff U (j + 1) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hs
  obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := ht
  refine ⟨Fin.cons (u₁ 0) u, Fin.cons (v₁ 0) v, ?_, ?_, ?_⟩
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu₁ 0
    · simpa using hu i
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hv₁ 0
    · simpa using hv i
  · rw [Fin.sum_cons, Fin.sum_cons]; simp only [Fin.sum_univ_one]; abel

theorem exists_of_conv_ne_zero {A B : G → ℝ} {t : G} (h : conv A B t ≠ 0) :
    ∃ s, A s ≠ 0 ∧ B (t - s) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold conv
  refine Finset.expect_eq_zero (fun s _ => ?_)
  by_cases hs : A s = 0
  · rw [hs, zero_mul]
  · rw [hc s hs, mul_zero]

theorem mem_kDiff_of_convPow_ne_zero {U : Finset G} :
    ∀ j, ∀ t, convPow (corr (mu U) (mu U)) j t ≠ 0 → t ∈ kDiff U (j + 1)
  | 0 => fun t h => by
      obtain ⟨y, hy, hyt⟩ := exists_of_corr_mu_ne_zero h
      exact mem_kDiff_one hy hyt
  | j + 1 => fun t h => by
      obtain ⟨s, hs, hts⟩ := exists_of_conv_ne_zero h
      have h1 := mem_kDiff_of_convPow_ne_zero j s hs
      obtain ⟨y, hy, hyt⟩ := exists_of_corr_mu_ne_zero hts
      have h2 := add_mem_kDiff_succ h1 (mem_kDiff_one hy hyt)
      rwa [add_sub_cancel] at h2

/-! ### The Fourier estimate (RS lines 627-633, RP lines 695-697) -/

theorem norm_ft_mu_sub_one_le {C : Finset G} (hC : C.Nonempty) {ν : ℝ} {χ : AddChar G ℂ}
    (h : ∀ x ∈ C, ‖1 - χ x‖ ≤ ν) : ‖ft (mu C) χ - 1‖ ≤ ν := by
  have h1 : ft (mu C) (0 : AddChar G ℂ) = 1 := by
    rw [ft_zero_char, expect_mu hC]; simp
  have e : ft (mu C) χ - ft (mu C) (0 : AddChar G ℂ) = 𝔼 x, ((mu C x : ℝ) : ℂ) * (conj (χ x) - 1) := by
    unfold ft
    rw [← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl (fun x _ => ?_)
    simp [mul_sub]
  rw [h1] at e
  rw [e]
  refine (RCLike.norm_expect_le (K := ℝ)).trans ?_
  calc 𝔼 x, ‖((mu C x : ℝ) : ℂ) * (conj (χ x) - 1)‖ ≤ 𝔼 x, mu C x * ν := by
        refine Finset.expect_le_expect (fun x _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mu_nonneg C x)]
        have hn : ‖conj (χ x) - 1‖ = ‖1 - χ x‖ := by
          have hc : conj (χ x) - 1 = conj (χ x - 1) := by rw [map_sub, map_one]
          rw [hc, RCLike.norm_conj, norm_sub_rev]
        rw [hn]
        by_cases hx : x ∈ C
        · exact mul_le_mul_of_nonneg_left (h x hx) (mu_nonneg C x)
        · have : mu C x = 0 := by
            unfold mu; exact Set.indicator_of_notMem (by simpa using hx) _
          rw [this, zero_mul, zero_mul]
    _ = ν := by rw [← Finset.expect_mul, expect_mu hC, one_mul]

/-- `|E_{w∼Ω, z∼μ_C} (Φ(w+z) - Φ(w))| ≤ (ν + 2·4^{-(j+1)}) ∑ |Φ̂|`, written as
`𝔼_y ((Ω * μ_C)(y) - Ω(y)) Φ(y)` with `Ω = (μ_U ∘ μ_U)^{*(j+1)}`. -/
theorem abs_expect_smooth_sub_le {U C : Finset G} (hU : U.Nonempty) (hC : C.Nonempty) {ν : ℝ}
    (hν : 0 ≤ ν) (j : ℕ)
    (hspec : ∀ x ∈ C, ∀ χ : AddChar G ℂ, 1 / 2 ≤ ‖ft (mu U) χ‖ → ‖1 - χ x‖ ≤ ν) (Φ : G → ℝ) :
    |𝔼 y, (conv (convPow (corr (mu U) (mu U)) j) (mu C) y - convPow (corr (mu U) (mu U)) j y) * Φ y| ≤
      (ν + 2 * (1 / 4) ^ (j + 1)) * ∑ χ : AddChar G ℂ, ‖ft Φ χ‖ := by
  set Ω := convPow (corr (mu U) (mu U)) j with hΩ
  have hΩd : IsDensity Ω := isDensity_convPow (isDensity_corr (isDensity_mu hU) (isDensity_mu hU)) j
  set F : G → ℝ := conv Ω (mu C) - Ω with hF
  have hFt : ∀ χ, ft F χ = ft Ω χ * (ft (mu C) χ - 1) := by
    intro χ; rw [hF, ft_sub, ft_conv]; ring
  have hper : ∀ χ : AddChar G ℂ, ‖ft Ω χ‖ * ‖ft (mu C) χ - 1‖ ≤ ν + 2 * (1 / 4) ^ (j + 1) := by
    intro χ
    have hΩχ : ‖ft Ω χ‖ = (‖ft (mu U) χ‖ ^ 2) ^ (j + 1) := by
      rw [hΩ, ft_convPow, ft_corr_self, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have hμU : ‖ft (mu U) χ‖ ≤ 1 := norm_ft_le_one (isDensity_mu hU) χ
    have hμC : ‖ft (mu C) χ - 1‖ ≤ 2 := by
      calc ‖ft (mu C) χ - 1‖ ≤ ‖ft (mu C) χ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; gcongr; exact norm_ft_le_one (isDensity_mu hC) χ
        _ = 2 := by norm_num
    have h4 : (0 : ℝ) ≤ 2 * (1 / 4) ^ (j + 1) := by positivity
    by_cases hbig : 1 / 2 ≤ ‖ft (mu U) χ‖
    · have hΩ1 : ‖ft Ω χ‖ ≤ 1 := norm_ft_le_one hΩd χ
      have hc := norm_ft_mu_sub_one_le hC (fun x hx => hspec x hx χ hbig)
      calc ‖ft Ω χ‖ * ‖ft (mu C) χ - 1‖ ≤ 1 * ν :=
            mul_le_mul hΩ1 hc (norm_nonneg _) zero_le_one
        _ ≤ ν + 2 * (1 / 4) ^ (j + 1) := by linarith
    · push Not at hbig
      have hsq : ‖ft (mu U) χ‖ ^ 2 ≤ 1 / 4 := by
        have := norm_nonneg (ft (mu U) χ); nlinarith
      have hΩs : ‖ft Ω χ‖ ≤ (1 / 4) ^ (j + 1) := by
        rw [hΩχ]; exact pow_le_pow_left₀ (by positivity) hsq _
      calc ‖ft Ω χ‖ * ‖ft (mu C) χ - 1‖ ≤ (1 / 4) ^ (j + 1) * 2 :=
            mul_le_mul hΩs hμC (norm_nonneg _) (by positivity)
        _ ≤ ν + 2 * (1 / 4) ^ (j + 1) := by linarith
  have hexp : 𝔼 y, (conv Ω (mu C) y - Ω y) * Φ y = 𝔼 y, F y * Φ y := rfl
  rw [hexp, ← Real.norm_eq_abs, ← Complex.norm_real, expect_mul_eq_sum_ft]
  calc ‖∑ χ : AddChar G ℂ, ft F χ * conj (ft Φ χ)‖ ≤ ∑ χ : AddChar G ℂ, ‖ft F χ * conj (ft Φ χ)‖ :=
        norm_sum_le _ _
    _ = ∑ χ : AddChar G ℂ, ‖ft Ω χ‖ * ‖ft (mu C) χ - 1‖ * ‖ft Φ χ‖ := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [hFt, norm_mul, norm_mul, RCLike.norm_conj]
    _ ≤ ∑ χ : AddChar G ℂ, (ν + 2 * (1 / 4) ^ (j + 1)) * ‖ft Φ χ‖ :=
        Finset.sum_le_sum (fun χ _ => mul_le_mul_of_nonneg_right (hper χ) (norm_nonneg _))
    _ = (ν + 2 * (1 / 4) ^ (j + 1)) * ∑ χ : AddChar G ℂ, ‖ft Φ χ‖ := by rw [Finset.mul_sum]

/-- `∑ |Φ̂| ≤ ‖g‖_2 ‖φ‖_2` for `Φ = g ∘ φ` (RS line 626, RP line 695). -/
theorem sum_norm_ft_corr_le (g φ : G → ℝ) :
    ∑ χ : AddChar G ℂ, ‖ft (corr g φ) χ‖ ≤ Real.sqrt (l2sq g) * Real.sqrt (l2sq φ) := by
  have e : ∀ χ, ‖ft (corr g φ) χ‖ = ‖ft g χ‖ * ‖ft φ χ‖ := by
    intro χ; rw [ft_corr, norm_mul, RCLike.norm_conj]
  simp_rw [e]
  rw [parseval g, parseval φ]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- `𝔼_y H(y) Φ(y) = 𝔼 φ (g * H)` for `Φ = g ∘ φ` (RS line 637, RP line 703). -/
theorem expect_mul_corr_eq (g φ H : G → ℝ) :
    𝔼 y, H y * corr g φ y = 𝔼 u, φ u * conv g H u := by
  unfold corr conv
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm, Finset.expect_comm (s := univ) (t := univ) (fun u x => φ u * (g x * H (u - x)))]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [← expect_comp_add (fun u => φ u * (g x * H (u - x))) x]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [add_sub_cancel_right, add_comm y x]; ring

/-- Cauchy-Schwarz under the uniform measure. -/
theorem expect_mul_le_sqrt (a b : G → ℝ) :
    𝔼 x, a x * b x ≤ Real.sqrt (l2sq a) * Real.sqrt (l2sq b) := by
  have h := holder a b Real.HolderConjugate.two_two
  have ha : lpNorm 2 a = Real.sqrt (l2sq a) := by
    rw [l2sq_eq_lpNorm_two, Real.sqrt_sq (lpNorm_nonneg 2 a)]
  have hb : lpNorm 2 b = Real.sqrt (l2sq b) := by
    rw [l2sq_eq_lpNorm_two, Real.sqrt_sq (lpNorm_nonneg 2 b)]
  rw [ha, hb] at h
  calc 𝔼 x, a x * b x ≤ 𝔼 x, |a x * b x| := Finset.expect_le_expect (fun x _ => le_abs_self _)
    _ ≤ _ := h

/-- Young for `L^2`: `‖F * Ω‖_2^2 ≤ ‖F‖_2^2` for a density `Ω`. -/
theorem l2sq_conv_le (F : G → ℝ) {Ω : G → ℝ} (hΩ : IsDensity Ω) : l2sq (conv F Ω) ≤ l2sq F := by
  rw [l2sq_eq_lpNorm_two, l2sq_eq_lpNorm_two]
  exact pow_le_pow_left₀ (lpNorm_nonneg _ _) (lpNorm_conv_le F hΩ (by norm_num)) 2

end LeanProofs.FinAnalysis
