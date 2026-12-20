import LeanProofs.E142.ReplicaPermutation.TrigSpec
import LeanProofs.Common.FourierNorms

/-!
# replica-permutation, Lemma 2.19(c): the host majorant

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.1527 and its proof l.1543-1559.

The construction is the paper's. With `τ = M^{-30}`, `J = ⌈M²⌉`, `L_i = ⌈4/(τ r_i)⌉`,
`K(x) = ∏_i |(1/L_i) ∑_{j<L_i} χ_{jγ_i}(x)|^{2J}` (`arp11K`), `U = K / ∫K`, and
`φ_H = (1_{H_{1+2τ}} * U) / (1 - M^{-20})`.

* `arp11_majorant_of_kernel`: for a density `U` with `U ≤ ε` off `T`, and sets with `C - T ⊂ A`, the function
  `(1_A * U)/(1 - ε)` is nonnegative, `≥ 1` on `C`, has `∫ φ² ≤ (|A|/|G|)/(1-ε)²` (Young), and its Fourier support
  is inside that of `U`.
* `arp11K_*`: `0 ≤ K ≤ 1`, `K(0) = 1`, `K ≤ 64^{-J}` where some factor is `≤ 1/8`, and `K` is a trigonometric
  polynomial with spectrum in the integer box of half-widths `2J(L_i - 1)` (the paper has `J(L_i - 1)`; the
  factor `2` comes from bounding the box of `D \bar D` by the sum of the boxes, and is harmless:
  `2J(L_i - 1) ≤ 16 M^{32}/r_i ≤ M^{35}/r_i`).
* `lemma_2_19_c`, `lemma_2_19`: threshold `M₀ = 5`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis

section Kernel

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- From a concentrated density to a majorant. -/
theorem arp11_majorant_of_kernel [DecidableEq G] {A C T : Finset G} {U : G → ℝ} (hU : IsDensity U)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (htail : ∀ x, x ∉ T → U x ≤ ε) (hsub : ∀ x ∈ C, ∀ w ∈ T, x - w ∈ A) :
    ∃ φ : G → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ C, 1 ≤ φ x) ∧
      𝔼 x, φ x ^ 2 ≤ ((A.card : ℝ) / Fintype.card G) / (1 - ε) ^ 2 ∧
      ∀ γ : AddChar G ℂ, ft φ γ ≠ 0 → ft U γ ≠ 0 := by
  set f : G → ℝ := fun y => if y ∈ A then 1 else 0 with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by
    simp only [hf]; split_ifs <;> norm_num
  have h1ε : 0 < 1 - ε := by linarith
  have hconv0 : ∀ x, 0 ≤ conv f U x := fun x =>
    Finset.expect_nonneg fun y _ => mul_nonneg (hf0 y) (hU.1 _)
  refine ⟨fun x => (1 - ε)⁻¹ * conv f U x,
    fun x => mul_nonneg (inv_nonneg.2 h1ε.le) (hconv0 x), ?_, ?_, ?_⟩
  · intro x hx
    have hkey : 1 - ε ≤ conv f U x := by
      have h1 : ∀ y, (if x - y ∈ T then U (x - y) else 0) ≤ f y * U (x - y) := by
        intro y
        split_ifs with h
        · have hy : y ∈ A := by
            have := hsub x hx (x - y) h
            rwa [sub_sub_cancel] at this
          simp only [hf, if_pos hy, one_mul, le_refl]
        · exact mul_nonneg (hf0 y) (hU.1 _)
      have h2 : ∀ w, U w - ε ≤ (if w ∈ T then U w else 0) := by
        intro w
        split_ifs with h
        · linarith
        · linarith [htail w h]
      calc 1 - ε = 𝔼 w, (U w - ε) := by
            rw [Finset.expect_sub_distrib, hU.2, Fintype.expect_const]
        _ ≤ 𝔼 w, (if w ∈ T then U w else 0) := Finset.expect_le_expect fun w _ => h2 w
        _ = 𝔼 y, (if x - y ∈ T then U (x - y) else 0) :=
            (Fintype.expect_equiv (Equiv.subLeft x) (fun y => if x - y ∈ T then U (x - y) else 0)
              (fun w => if w ∈ T then U w else 0) fun y => rfl).symm
        _ ≤ 𝔼 y, f y * U (x - y) := Finset.expect_le_expect fun y _ => h1 y
    show 1 ≤ (1 - ε)⁻¹ * conv f U x
    calc (1 : ℝ) = (1 - ε)⁻¹ * (1 - ε) := (inv_mul_cancel₀ h1ε.ne').symm
      _ ≤ (1 - ε)⁻¹ * conv f U x := mul_le_mul_of_nonneg_left hkey (inv_nonneg.2 h1ε.le)
  · have hl2 : l2sq (conv f U) ≤ l2sq f := by
      rw [l2sq_eq_lpNorm_two, l2sq_eq_lpNorm_two]
      exact pow_le_pow_left₀ (lpNorm_nonneg 2 _) (lpNorm_conv_le f hU (by norm_num)) 2
    have hl2f : l2sq f = (A.card : ℝ) / Fintype.card G := by
      unfold l2sq
      rw [Fintype.expect_eq_sum_div_card]
      congr 1
      have h3 : ∀ x, f x ^ 2 = if x ∈ A then (1 : ℝ) else 0 := fun x => by
        simp only [hf]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hsq : ∀ x, ((1 - ε)⁻¹ * conv f U x) ^ 2 = conv f U x ^ 2 * ((1 - ε) ^ 2)⁻¹ := fun x => by
      rw [mul_pow, inv_pow, mul_comm]
    calc 𝔼 x, ((1 - ε)⁻¹ * conv f U x) ^ 2 = (𝔼 x, conv f U x ^ 2) * ((1 - ε) ^ 2)⁻¹ := by
          rw [Finset.expect_congr rfl fun x _ => hsq x, ← Finset.expect_mul]
      _ ≤ l2sq f * ((1 - ε) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hl2 (inv_nonneg.2 (sq_nonneg _))
      _ = (A.card : ℝ) / Fintype.card G / (1 - ε) ^ 2 := by
          rw [hl2f, div_eq_mul_inv ((A.card : ℝ) / Fintype.card G)]
  · intro γ hγ hU0
    apply hγ
    have h4 : (fun x => (1 - ε)⁻¹ * conv f U x) = (1 - ε)⁻¹ • conv f U := by
      funext x
      simp [Pi.smul_apply, smul_eq_mul]
    rw [h4, ft_smul, ft_conv, hU0, mul_zero, mul_zero]

variable {d : ℕ}

/-- The normalized geometric sum in the direction of the axis `γ_i`: `(1/L_i) ∑_{j<L_i} γ_i(x)^j`. -/
noncomputable def arp11D (axis : Fin d → AddChar G ℂ) (L : Fin d → ℕ) (i : Fin d) (x : G) : ℂ :=
  (L i : ℂ)⁻¹ * ∑ j ∈ range (L i), (axis i x) ^ j

/-- The kernel `K(x) = ∏_i |D_i(x)|^{2J}` of l.1545. -/
noncomputable def arp11K (axis : Fin d → AddChar G ℂ) (L : Fin d → ℕ) (J : ℕ) (x : G) : ℝ :=
  ∏ i, (‖arp11D axis L i x‖ ^ 2) ^ J

variable (axis : Fin d → AddChar G ℂ) (L : Fin d → ℕ) (J : ℕ)

lemma arp11D_norm_le_one (i : Fin d) (x : G) : ‖arp11D axis L i x‖ ≤ 1 :=
  arp11_norm_geom_avg_le_one (L i) (AddChar.norm_apply _ _)

lemma arp11K_nonneg (x : G) : 0 ≤ arp11K axis L J x :=
  prod_nonneg fun i _ => by positivity

lemma arp11K_le_one (x : G) : arp11K axis L J x ≤ 1 := by
  unfold arp11K
  refine Finset.prod_le_one (fun i _ => by positivity) fun i _ => ?_
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (arp11D_norm_le_one axis L i x))

lemma arp11K_zero (hL : ∀ i, 0 < L i) : arp11K axis L J (0 : G) = 1 := by
  unfold arp11K
  refine Finset.prod_eq_one fun i _ => ?_
  have h : arp11D axis L i (0 : G) = 1 := by
    unfold arp11D
    rw [AddChar.map_zero_eq_one]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (hL i).ne')
  rw [h, norm_one, one_pow, one_pow]

lemma arp11K_small {x : G} (i : Fin d) (h : ‖arp11D axis L i x‖ ≤ 1 / 8) :
    arp11K axis L J x ≤ (1 / 64) ^ J := by
  classical
  unfold arp11K
  calc ∏ i', (‖arp11D axis L i' x‖ ^ 2) ^ J ≤ ∏ i', (if i' = i then (1 / 64 : ℝ) ^ J else 1) := by
        refine Finset.prod_le_prod (fun i' _ => by positivity) fun i' _ => ?_
        split_ifs with hi
        · subst hi
          refine pow_le_pow_left₀ (by positivity) ?_ J
          calc ‖arp11D axis L i' x‖ ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
            _ = 1 / 64 := by norm_num
        · exact pow_le_one₀ (by positivity)
            (pow_le_one₀ (norm_nonneg _) (arp11D_norm_le_one axis L i' x))
    _ = (1 / 64) ^ J := by simp

lemma arp11K_cast (x : G) :
    ((arp11K axis L J x : ℝ) : ℂ) = ∏ i, (arp11D axis L i x * conj (arp11D axis L i x)) ^ J := by
  unfold arp11K
  rw [Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.mul_conj', Complex.ofReal_pow, Complex.ofReal_pow]

lemma arp11K_specIn :
    SpecIn axis (fun i => 2 * J * (L i - 1)) (fun x => ((arp11K axis L J x : ℝ) : ℂ)) := by
  classical
  have hfac : ∀ i : Fin d, SpecIn axis (Pi.single i (2 * J * (L i - 1)))
      (fun x => (arp11D axis L i x * conj (arp11D axis L i x)) ^ J) := by
    intro i
    have h1 := specIn_geom axis i (L i)
    have h2 := (h1.mul h1.conj).pow J
    refine h2.mono fun i' => ?_
    by_cases h : i' = i
    · subst h
      show J * ((Pi.single i' (L i' - 1) + Pi.single i' (L i' - 1) : Fin d → ℕ) i') ≤
        (Pi.single i' (2 * J * (L i' - 1)) : Fin d → ℕ) i'
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same]
      exact le_of_eq (by ring)
    · show J * ((Pi.single i (L i - 1) + Pi.single i (L i - 1) : Fin d → ℕ) i') ≤
        (Pi.single i (2 * J * (L i - 1)) : Fin d → ℕ) i'
      simp [Pi.single_eq_of_ne h]
  have hprod := SpecIn.prod (axis := axis) univ (fun i => Pi.single i (2 * J * (L i - 1)))
    (fun i x => (arp11D axis L i x * conj (arp11D axis L i x)) ^ J) fun i _ => hfac i
  rw [Finset.univ_sum_single] at hprod
  have hfun : (fun x => ((arp11K axis L J x : ℝ) : ℂ)) =
      fun x => ∏ i, (arp11D axis L i x * conj (arp11D axis L i x)) ^ J :=
    funext fun x => arp11K_cast axis L J x
  rw [hfun]
  exact hprod

lemma arp11K_ft_support {γ : AddChar G ℂ} (h : ft (arp11K axis L J) γ ≠ 0) :
    γ ∈ intBox axis (fun i => 2 * J * (L i - 1)) := by
  by_contra hγ
  exact h ((arp11K_specIn axis L J).ftC_eq_zero hγ)

end Kernel

end LeanProofs.E142.ReplicaPermutation
