import LeanProofs.E142.ReplicaPermutation.Majorant

/-!
# replica-permutation, Lemma 2.19(c) and Lemma 2.19 in full

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.1522-1562. The majorant is assembled from
`Majorant.lean` (kernel, Young, spectrum) and the scaling from `Lemma219a.lean`. Threshold `M₀ = 5`.

Numerical facts used, all for `M ≥ 5`: `|G| 64^{-⌈M²⌉} ≤ M^{-20}` (`arp11_tail_numeric`);
`(1 + M^{-20}) ≤ (1 + M^{-10})(1 - M^{-20})²`; `2⌈M²⌉(L_i - 1) ≤ 8(M² + 1)M^{30}/r_i ≤ M^{35}/r_i`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis LeanProofs.Entropy

/-- `N · 64^{-⌈M²⌉} ≤ M^{-20}` when `N < 2^{⌈M⌉ + 1}` and `M ≥ 5`. -/
lemma arp11_tail_numeric {M : ℝ} (hM : 5 ≤ M) {N : ℝ} (hN : N < 2 ^ (⌈M⌉₊ + 1)) :
    N * (1 / 64 : ℝ) ^ ⌈M ^ 2⌉₊ ≤ M ^ (-20 : ℝ) := by
  have hMpos : (0 : ℝ) < M := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈M⌉₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈M ^ 2⌉₊ := ⟨_, rfl⟩
  rw [← hm] at hN
  rw [← hJ]
  have hmM : M ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil M
  have hmM' : (m : ℝ) < M + 1 := by rw [hm]; exact Nat.ceil_lt_add_one hMpos.le
  have hJM : M ^ 2 ≤ (J : ℝ) := by rw [hJ]; exact Nat.le_ceil _
  have hnat : 21 * m + 1 ≤ 6 * J := by
    have h : ((21 * m + 1 : ℕ) : ℝ) ≤ ((6 * J : ℕ) : ℝ) := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hM) (by linarith : (0 : ℝ) ≤ 6 * M + 9)]
    exact_mod_cast h
  have h2m : M ≤ (2 : ℝ) ^ m := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) m
    norm_num at h
    linarith
  have hM20 : M ^ 20 ≤ (2 : ℝ) ^ (m * 20) := by
    calc M ^ 20 ≤ ((2 : ℝ) ^ m) ^ 20 := pow_le_pow_left₀ hMpos.le h2m 20
      _ = 2 ^ (m * 20) := (pow_mul 2 m 20).symm
  have h64 : (1 / 64 : ℝ) ^ J = ((2 : ℝ) ^ (6 * J))⁻¹ := by
    rw [show (1 / 64 : ℝ) = ((2 : ℝ) ^ 6)⁻¹ by norm_num, inv_pow, ← pow_mul]
  have hkey : M ^ 20 * (2 : ℝ) ^ (m + 1) ≤ 2 ^ (6 * J) := by
    calc M ^ 20 * (2 : ℝ) ^ (m + 1) ≤ 2 ^ (m * 20) * 2 ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hM20 (by positivity)
      _ = 2 ^ (m * 20 + (m + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (6 * J) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp20 : (0 : ℝ) < M ^ 20 := pow_pos hMpos 20
  have hp6 : (0 : ℝ) < (2 : ℝ) ^ (6 * J) := by positivity
  have h1 : N * M ^ 20 ≤ 2 ^ (6 * J) := by
    calc N * M ^ 20 ≤ 2 ^ (m + 1) * M ^ 20 := mul_le_mul_of_nonneg_right hN.le hp20.le
      _ = M ^ 20 * 2 ^ (m + 1) := mul_comm _ _
      _ ≤ 2 ^ (6 * J) := hkey
  have e1 : N * M ^ 20 * (((2 : ℝ) ^ (6 * J))⁻¹ * (M ^ 20)⁻¹) = N * ((2 : ℝ) ^ (6 * J))⁻¹ := by
    have h := mul_inv_cancel₀ hp20.ne'
    calc N * M ^ 20 * (((2 : ℝ) ^ (6 * J))⁻¹ * (M ^ 20)⁻¹)
        = N * ((2 : ℝ) ^ (6 * J))⁻¹ * (M ^ 20 * (M ^ 20)⁻¹) := by ring
      _ = N * ((2 : ℝ) ^ (6 * J))⁻¹ := by rw [h, mul_one]
  have e2 : (2 : ℝ) ^ (6 * J) * (((2 : ℝ) ^ (6 * J))⁻¹ * (M ^ 20)⁻¹) = (M ^ 20)⁻¹ := by
    calc (2 : ℝ) ^ (6 * J) * (((2 : ℝ) ^ (6 * J))⁻¹ * (M ^ 20)⁻¹)
        = (2 : ℝ) ^ (6 * J) * ((2 : ℝ) ^ (6 * J))⁻¹ * (M ^ 20)⁻¹ := by ring
      _ = (M ^ 20)⁻¹ := by rw [mul_inv_cancel₀ hp6.ne', one_mul]
  rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hMpos.le, Real.rpow_natCast, h64]
  calc N * ((2 : ℝ) ^ (6 * J))⁻¹ = N * M ^ 20 * (((2 : ℝ) ^ (6 * J))⁻¹ * (M ^ 20)⁻¹) := e1.symm
    _ ≤ 2 ^ (6 * J) * (((2 : ℝ) ^ (6 * J))⁻¹ * (M ^ 20)⁻¹) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (M ^ 20)⁻¹ := e2

section

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma AngularHost.dilate_mono (H : AngularHost G) (hr : ∀ i, 0 ≤ H.radius i) {u v : ℝ} (huv : u ≤ v) :
    H.dilate u ⊆ H.dilate v := by
  intro x hx
  rw [AngularHost.mem_dilate] at hx ⊢
  intro i
  exact (hx i).trans (mul_le_mul_of_nonneg_right huv (hr i))

/-- The majorant half of **Lemma 2.19(c)**: a valid regular host on a group with `log_2 |G| ≤ M`, `M ≥ 5`, has
a majorant (Definition 2.18(d)). -/
theorem AngularHost.exists_majorant {M : ℝ} (hM : 5 ≤ M) (hlog : Real.logb 2 (Fintype.card G) ≤ M)
    (H : AngularHost G) (hval : H.IsValid M) (hreg : H.IsRegular M) : ∃ φ : G → ℝ, H.IsMajorant M φ := by
  classical
  have hMpos : (0 : ℝ) < M := by linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hr : ∀ i, 0 < H.radius i := fun i => (hval.2 i).1
  set τ : ℝ := M ^ (-30 : ℝ) with hτdef
  set ε : ℝ := M ^ (-20 : ℝ) with hεdef
  set δ : ℝ := M ^ (-10 : ℝ) with hδdef
  have hτpos : 0 < τ := Real.rpow_pos_of_pos hMpos _
  have hεpos : 0 < ε := Real.rpow_pos_of_pos hMpos _
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hMpos _
  have hτM : τ * M ^ 30 = 1 := by
    rw [hτdef, show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hMpos.le, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_pos hMpos 30).ne'
  have hεδ : ε = δ ^ 2 := by
    rw [hεdef, hδdef, ← Real.rpow_natCast (M ^ (-10 : ℝ)) 2, ← Real.rpow_mul hMpos.le]
    norm_num
  have hδ4 : δ ≤ 1 / 4 := by
    have h1 : δ ≤ M ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have h2 : M ^ (-1 : ℝ) = M⁻¹ := Real.rpow_neg_one M
    have h4 := mul_le_mul_of_nonneg_left hM (inv_nonneg.2 hMpos.le)
    rw [inv_mul_cancel₀ hMpos.ne'] at h4
    linarith
  have hε1 : ε < 1 := by
    rw [hεδ]
    nlinarith [mul_nonneg hδpos.le (sub_nonneg.2 hδ4)]
  -- the kernel
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈M ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Fin H.d → ℕ, L = fun i => ⌈4 / (τ * H.radius i)⌉₊ := ⟨_, rfl⟩
  have hLi : ∀ i, L i = ⌈4 / (τ * H.radius i)⌉₊ := fun i => by rw [hL]
  have hLpos : ∀ i, 0 < L i := fun i => by
    rw [hLi]; exact Nat.ceil_pos.2 (div_pos (by norm_num) (mul_pos hτpos (hr i)))
  obtain ⟨K, hK⟩ : ∃ K : G → ℝ, K = arp11K H.axis L J := ⟨_, rfl⟩
  have hK0 : ∀ x, 0 ≤ K x := fun x => by rw [hK]; exact arp11K_nonneg H.axis L J x
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hEK : (Fintype.card G : ℝ)⁻¹ ≤ 𝔼 x, K x := by
    rw [Fintype.expect_eq_sum_div_card, inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hN.le
    calc (1 : ℝ) = K 0 := by rw [hK]; exact (arp11K_zero H.axis L J hLpos).symm
      _ ≤ ∑ x, K x := Finset.single_le_sum (fun x _ => hK0 x) (mem_univ 0)
  have hEKpos : 0 < 𝔼 x, K x := lt_of_lt_of_le (inv_pos.2 hN) hEK
  obtain ⟨U, hUdef⟩ : ∃ U : G → ℝ, U = fun x => K x / 𝔼 y, K y := ⟨_, rfl⟩
  have hUx : ∀ x, U x = K x / 𝔼 y, K y := fun x => by rw [hUdef]
  have hU : IsDensity U := by
    refine ⟨fun x => by rw [hUx]; exact div_nonneg (hK0 x) hEKpos.le, ?_⟩
    rw [Finset.expect_congr rfl fun x _ => hUx x, ← Finset.expect_div, div_self hEKpos.ne']
  have htail : ∀ x, x ∉ H.dilate τ → U x ≤ ε := by
    intro x hx
    rw [AngularHost.mem_dilate] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have h2 : 0 < τ * H.radius i := mul_pos hτpos (hr i)
    have hsmall : ‖arp11D H.axis L i x‖ ≤ 1 / 8 := by
      refine arp11_geom_avg_small (AddChar.norm_apply _ _) h2 hi ?_
      have h1 : 4 / (τ * H.radius i) ≤ (L i : ℝ) := by rw [hLi]; exact Nat.le_ceil _
      calc (4 : ℝ) = 4 / (τ * H.radius i) * (τ * H.radius i) := (div_mul_cancel₀ (4 : ℝ) h2.ne').symm
        _ ≤ (L i : ℝ) * (τ * H.radius i) := mul_le_mul_of_nonneg_right h1 h2.le
        _ = τ * H.radius i * (L i : ℝ) := mul_comm _ _
    have hKx : K x ≤ (1 / 64) ^ J := by rw [hK]; exact arp11K_small H.axis L J i hsmall
    have hnum : (Fintype.card G : ℝ) * (1 / 64 : ℝ) ^ J ≤ ε := by
      rw [hJ]; exact arp11_tail_numeric hM (arp11_card_lt_two_pow hlog)
    have h4 : 1 ≤ (Fintype.card G : ℝ) * 𝔼 y, K y := by
      calc (1 : ℝ) = (Fintype.card G : ℝ) * (Fintype.card G : ℝ)⁻¹ := (mul_inv_cancel₀ hN.ne').symm
        _ ≤ (Fintype.card G : ℝ) * 𝔼 y, K y := mul_le_mul_of_nonneg_left hEK hN.le
    have h3 : U x ≤ K x * (Fintype.card G : ℝ) := by
      rw [hUx, div_le_iff₀ hEKpos]
      calc K x = K x * 1 := (mul_one _).symm
        _ ≤ K x * ((Fintype.card G : ℝ) * 𝔼 y, K y) := mul_le_mul_of_nonneg_left h4 (hK0 x)
        _ = K x * (Fintype.card G : ℝ) * 𝔼 y, K y := by ring
    calc U x ≤ K x * (Fintype.card G : ℝ) := h3
      _ ≤ (1 / 64) ^ J * (Fintype.card G : ℝ) := mul_le_mul_of_nonneg_right hKx hN.le
      _ = (Fintype.card G : ℝ) * (1 / 64) ^ J := mul_comm _ _
      _ ≤ ε := hnum
  have hsub : ∀ x ∈ H.dilate (1 + τ), ∀ w ∈ H.dilate τ, x - w ∈ H.dilate (1 + 2 * τ) := by
    intro x hx w hw
    rw [AngularHost.mem_dilate] at hx hw ⊢
    intro i
    have h1 := phaseDist_sub_le (H.axis i) x w
    have h2 := hx i
    have h3 := hw i
    have h4 : (1 + 2 * τ) * H.radius i = (1 + τ) * H.radius i + τ * H.radius i := by ring
    rw [h4]
    linarith
  obtain ⟨φ, hφ0, hφ1, hφ2, hφ3⟩ := arp11_majorant_of_kernel (A := H.dilate (1 + 2 * τ))
    (C := H.dilate (1 + τ)) (T := H.dilate τ) hU hεpos.le hε1 htail hsub
  refine ⟨φ, ?_⟩
  unfold AngularHost.IsMajorant
  refine ⟨hφ0, hφ1, ?_, ?_⟩
  · have hA : ((H.dilate (1 + 2 * τ)).card : ℝ) ≤ (1 + ε) * ((H.dilate 1).card : ℝ) := by
      have h1 : (H.dilate (1 + 2 * τ)).card ≤ (H.dilate (1 + 4 * τ)).card :=
        Finset.card_le_card (H.dilate_mono (fun i => (hr i).le) (by linarith))
      have h2 : ((H.dilate (1 + 4 * τ)).card : ℝ) ≤ (1 + ε) * ((H.dilate 1).card : ℝ) := hreg
      have h3 : ((H.dilate (1 + 2 * τ)).card : ℝ) ≤ ((H.dilate (1 + 4 * τ)).card : ℝ) := by
        exact_mod_cast h1
      exact h3.trans h2
    have hvol : H.volume = ((H.dilate 1).card : ℝ) / (Fintype.card G : ℝ) := rfl
    have hvol0 : 0 ≤ H.volume := by rw [hvol]; exact div_nonneg (Nat.cast_nonneg _) hN.le
    have hδ0 := hδpos.le
    have h1' : 0 ≤ 1 - 3 * δ - 2 * δ ^ 2 := by nlinarith [mul_nonneg hδ0 (sub_nonneg.2 hδ4)]
    have hkey : 1 + δ ^ 2 ≤ (1 + δ) * (1 - δ ^ 2) ^ 2 := by
      have e : (1 + δ) * (1 - δ ^ 2) ^ 2 - (1 + δ ^ 2) = δ * (1 - 3 * δ - 2 * δ ^ 2) + δ ^ 4 + δ ^ 5 := by
        ring
      have e3 : 0 ≤ δ * (1 - 3 * δ - 2 * δ ^ 2) := mul_nonneg hδ0 h1'
      have e4 : 0 ≤ δ ^ 4 := pow_nonneg hδ0 4
      have e5 : 0 ≤ δ ^ 5 := pow_nonneg hδ0 5
      linarith
    have h1ε : 0 < (1 - ε) ^ 2 := pow_pos (by linarith) 2
    calc 𝔼 x, φ x ^ 2 ≤ ((H.dilate (1 + 2 * τ)).card : ℝ) / Fintype.card G / (1 - ε) ^ 2 := hφ2
      _ ≤ (1 + ε) * ((H.dilate 1).card : ℝ) / Fintype.card G / (1 - ε) ^ 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hA hN.le) h1ε.le
      _ = (1 + ε) / (1 - ε) ^ 2 * H.volume := by rw [hvol]; ring
      _ ≤ (1 + δ) * H.volume := by
          refine mul_le_mul_of_nonneg_right ?_ hvol0
          rw [div_le_iff₀ h1ε, hεδ]
          exact hkey
  · intro γ hγ
    have h1 : ft U γ ≠ 0 := hφ3 γ hγ
    have h2 : ft (arp11K H.axis L J) γ ≠ 0 := by
      intro h0
      apply h1
      have hUK : U = (𝔼 y, K y)⁻¹ • K := by
        funext x
        show U x = (𝔼 y, K y)⁻¹ * K x
        rw [hUx, div_eq_inv_mul]
      rw [hUK, ft_smul, hK, h0, mul_zero]
    have h3 := arp11K_ft_support H.axis L J h2
    refine intBox_subset_dualBox H.axis (fun i => ?_) h3
    show ((2 * J * (L i - 1) : ℕ) : ℝ) ≤ M ^ (35 : ℝ) / H.radius i
    have hri := hr i
    have h35 : M ^ (35 : ℝ) = M ^ 35 := by
      rw [show (35 : ℝ) = ((35 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have ha : 4 / (τ * H.radius i) = 4 * M ^ 30 / H.radius i := by
      rw [div_eq_div_iff (mul_pos hτpos hri).ne' hri.ne']
      calc 4 * H.radius i = 4 * H.radius i * (τ * M ^ 30) := by rw [hτM, mul_one]
        _ = 4 * M ^ 30 * (τ * H.radius i) := by ring
    have hL1 : ((L i - 1 : ℕ) : ℝ) ≤ 4 * M ^ 30 / H.radius i := by
      have h5 : (L i : ℝ) < 4 / (τ * H.radius i) + 1 := by
        rw [hLi]; exact Nat.ceil_lt_add_one (div_pos (by norm_num) (mul_pos hτpos hri)).le
      have h6 : ((L i - 1 : ℕ) : ℝ) = (L i : ℝ) - 1 := by
        rw [Nat.cast_sub (hLpos i), Nat.cast_one]
      rw [h6, ← ha]
      linarith
    have hJ1 : (J : ℝ) ≤ M ^ 2 + 1 := by
      rw [hJ]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hM3 : (125 : ℝ) ≤ M ^ 3 := by
      calc (125 : ℝ) = 5 ^ 3 := by norm_num
        _ ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM 3
    have hM2 : (25 : ℝ) ≤ M ^ 2 := by
      calc (25 : ℝ) = 5 ^ 2 := by norm_num
        _ ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hM 2
    have hM30 : (0 : ℝ) < M ^ 30 := pow_pos hMpos 30
    have h7 : 8 * (M ^ 2 + 1) ≤ M ^ 5 := by
      have h8 : M ^ 2 * 125 ≤ M ^ 2 * M ^ 3 := mul_le_mul_of_nonneg_left hM3 (by positivity)
      have h9 : M ^ 5 = M ^ 2 * M ^ 3 := by ring
      rw [h9]
      linarith
    have hcast : ((2 * J * (L i - 1) : ℕ) : ℝ) = 2 * (J : ℝ) * ((L i - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [h35, hcast]
    calc 2 * (J : ℝ) * ((L i - 1 : ℕ) : ℝ) ≤ 2 * (M ^ 2 + 1) * (4 * M ^ 30 / H.radius i) :=
          mul_le_mul (by linarith) hL1 (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (M ^ 2 + 1) * M ^ 30 / H.radius i := by ring
      _ ≤ M ^ 35 / H.radius i := by
          refine div_le_div_of_nonneg_right ?_ hri.le
          calc 8 * (M ^ 2 + 1) * M ^ 30 ≤ M ^ 5 * M ^ 30 := mul_le_mul_of_nonneg_right h7 hM30.le
            _ = M ^ 35 := by ring

end

/-- **Lemma 2.19(c)** (l.1527), proved. Threshold `M₀ = 5`. -/
theorem lemma_2_19_c : Lemma_2_19_c := by
  refine ⟨5, ?_⟩
  intro G _ _ M hM hlog H hval hreg
  exact ⟨H.exists_majorant hM hlog hval hreg, H.exists_admissibleScaling (by linarith) hlog hval,
    fun c hc => H.sBox_subset_omegaSet (by linarith) (fun i => (hval.2 i).1) hc⟩

/-- **Lemma 2.19** (`lem:sec2-bohr-constructions`, l.1522-1529), parts (a), (b), (c), proved. -/
theorem lemma_2_19 : Lemma_2_19 := ⟨lemma_2_19_a, lemma_2_19_b, lemma_2_19_c⟩


theorem arp11_scaling_core : ∃ M₀ : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℝ), M₀ ≤ M →
    Real.logb 2 (Fintype.card G) ≤ M → ∀ H : AngularHost G, H.IsValid M → H.IsRegular M →
      ∃ c : ℝ, H.IsAdmissibleScaling M c :=
  ⟨2, fun G _ _ M hM hlog H hval _ => H.exists_admissibleScaling hM hlog hval⟩

end LeanProofs.E142.ReplicaPermutation
