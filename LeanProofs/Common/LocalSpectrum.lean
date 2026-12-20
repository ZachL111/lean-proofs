import LeanProofs.Common.LocalSpectrumRiesz
import LeanProofs.Common.Bohr

/-!
# The local spectrum lemma (RS Lemma 2, RP Lemma 2.2)

`repeated-smoothing` lines 201-235. The proof is the paper's, step by step:

* `ℓ = ⌈64 R⌉`, `U ≺_{1/(200 d ℓ)} V` (`exists_isRegular_dilate`), `V^♯ = V_{1+1/(100 d)}`,
  `Π = μ_{V^♯} * μ_U^{*ℓ}` (`smoothPow`); on the support of `q`, `Π = 1/β_{V^♯} ≥ e^{-m} q/2`
  (`smoothPow_eq_of_mem`, regularity for `|V^♯| ≤ 2|V|`);
* `Q = {|μ̂_U| ≥ 1/2}`; a maximal family `S` of desired characters dissociated modulo `Q` has fewer than `ℓ`
  members (`riesz_product_false`);
* every desired character is a member of `Q` times a signed product of members of `S`
  (`exists_eq_mul_sprod_of_not_dissocMod`), characters of `Q` are within `ν/2` of one on `U_{ν/(800d)}` (eq. (3)
  and `norm_one_sub_char_mul_norm_ft_le`), and the selected ones within `ν/(2ℓ)` on the new Bohr set;
* the new Bohr set has frequencies `Γ ∪ S`, radius `min(ν s_U ρ/(800 d), ν/(2ℓ))`, regularised by
  `exists_isRegular_dilate`.

Constants: `c_sp = 1/41600000`; the new frequency set is `Γ ∪ Γ₁` with `|Γ₁| < ⌈64 R⌉`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### The smoothing `Π = μ_W * μ_U^{*ℓ}` -/

/-- `smoothPow U W k = μ_U^{*k} * μ_W` (RS line 211 with `W = V^♯`): `Φ_0 = μ_W`, `Φ_{k+1} = μ_U * Φ_k`. -/
noncomputable def smoothPow (U W : Finset G) : ℕ → G → ℝ
  | 0 => mu W
  | k + 1 => conv (mu U) (smoothPow U W k)

theorem smoothPow_nonneg (U W : Finset G) (k : ℕ) (x : G) : 0 ≤ smoothPow U W k x := by
  induction k generalizing x with
  | zero => exact mu_nonneg W x
  | succ k ih => simp only [smoothPow]; exact conv_nonneg (mu_nonneg U) ih x

theorem isDensity_smoothPow {U W : Finset G} (hU : U.Nonempty) (hW : W.Nonempty) (k : ℕ) :
    IsDensity (smoothPow U W k) := by
  induction k with
  | zero => exact isDensity_mu hW
  | succ k ih => simp only [smoothPow]; exact (isDensity_mu hU).conv ih

theorem ft_smoothPow (U W : Finset G) (χ : AddChar G ℂ) (k : ℕ) :
    ft (smoothPow U W k) χ = ft (mu U) χ ^ k * ft (mu W) χ := by
  induction k with
  | zero => simp [smoothPow]
  | succ k ih => rw [smoothPow, ft_conv, ih, pow_succ]; ring

/-- `Π = 1/β_W` on `V(Γ, R - k s)` when `W = V(Γ, R)` and `U = V(Γ, s)` (RS line 212: "On the support of
`q` we have `Π = 1/β_{V^♯}`"). -/
theorem smoothPow_eq_of_mem {Γ : Finset (AddChar G ℂ)} {R s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    ∀ x ∈ bohr Γ (R - k * s), smoothPow (bohr Γ s) (bohr Γ R) k x = (beta (bohr Γ R))⁻¹ := by
  classical
  induction k with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hx
    simp only [smoothPow]
    rw [mu_apply]
    exact if_pos hx
  | succ k ih =>
    intro x hx
    simp only [smoothPow]
    rw [conv]
    have h : ∀ y, mu (bohr Γ s) y * smoothPow (bohr Γ s) (bohr Γ R) k (x - y) =
        mu (bohr Γ s) y * (beta (bohr Γ R))⁻¹ := by
      intro y
      by_cases hy : y ∈ bohr Γ s
      · congr 1
        refine ih (x - y) ?_
        have := sub_mem_bohr hx hy
        convert this using 2; push_cast; ring
      · rw [mu_apply, if_neg hy, zero_mul, zero_mul]
    rw [Finset.expect_congr rfl (fun y _ => h y), ← Finset.expect_mul,
      expect_mu (bohr_nonempty Γ hs), one_mul]

/-! ### The local spectrum lemma -/

/-- RS Lemma 2 (local spectrum, lines 201-235), in the form with retained axes of RP Lemma 2.2
(`lem:sec2-local-spectrum`): the new frequency set is `Γ ∪ Γ₁` with `|Γ₁| < ⌈64 R⌉`, and
`c_sp = 1/41600000`. Odd order is not needed. -/
theorem local_spectrum {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hV : IsBohrPresentation Γ ρ)
    (hreg : IsRegular Γ ρ) {q : G → ℝ} {m : ℝ} (hq : IsDensity q) (hm : 1 ≤ m)
    (hsupp : ∀ x, q x ≠ 0 → x ∈ bohr Γ ((1 + 1 / (200 * (Γ.card : ℝ))) * ρ))
    (hpt : ∀ x, q x / (Fintype.card G : ℝ) ≤ Real.exp m / ((bohr Γ ρ).card : ℝ))
    {δ ν : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ (Γ₁ : Finset (AddChar G ℂ)) (ρ' : ℝ), Γ₁.card < ⌈64 * (δ⁻¹ ^ 2 * m)⌉₊ ∧
      IsBohrPresentation (Γ ∪ Γ₁) ρ' ∧ IsRegular (Γ ∪ Γ₁) ρ' ∧
      ρ * ν / (41600000 * (Γ.card : ℝ) ^ 2 * (δ⁻¹ ^ 2 * m)) ≤ ρ' ∧ ρ' ≤ ρ ∧
      ∀ x ∈ bohr (Γ ∪ Γ₁) ρ', ∀ χ : AddChar G ℂ, δ ≤ ‖ft q χ‖ → ‖1 - χ x‖ ≤ ν := by
  classical
  obtain ⟨hΓne, hρ0, hρ1⟩ := hV
  set d : ℝ := (Γ.card : ℝ) with hd
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast hΓne.card_pos
  have hdpos : (0 : ℝ) < d := by linarith
  set R : ℝ := δ⁻¹ ^ 2 * m with hR
  have hδinv : 1 ≤ δ⁻¹ := one_le_inv_iff₀.2 ⟨hδ, hδ1⟩
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith [one_le_pow₀ (n := 2) hδinv]
  have hRδ : R * δ ^ 2 = m := by rw [hR]; field_simp
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ⌈64 * R⌉₊ := ⟨_, rfl⟩
  have hℓ1 : 64 * R ≤ ℓ := by rw [hℓ]; exact Nat.le_ceil _
  have hℓ2 : (ℓ : ℝ) < 64 * R + 1 := by rw [hℓ]; exact Nat.ceil_lt_add_one (by positivity)
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hℓδ : 64 * m ≤ ℓ * δ ^ 2 := by rw [← hRδ]; nlinarith [sq_nonneg δ]
  -- the regular dilate `U ≺_{1/(200 d ℓ)} V`
  set t : ℝ := 1 / (200 * d * ℓ) with ht
  have htpos : 0 < t := by positivity
  obtain ⟨sU, hsU1, hsU2, hregU⟩ := exists_isRegular_dilate (Γ := Γ) hρ0 htpos
  have hsUpos : 0 < sU := by linarith
  set U := bohr Γ (sU * ρ) with hU
  set W := bohr Γ ((1 + 1 / (100 * d)) * ρ) with hW
  have hUne : U.Nonempty := bohr_nonempty Γ (by positivity)
  have hWne : W.Nonempty := bohr_nonempty Γ (by positivity)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : G → ℝ, Φ = smoothPow U W ℓ := ⟨_, rfl⟩
  have hΦ0 : ∀ x, 0 ≤ Φ x := by rw [hΦ]; exact smoothPow_nonneg U W ℓ
  have hΦ1 : ∀ ψ, ‖ft Φ ψ‖ ≤ 1 := by rw [hΦ]; exact norm_ft_le_one (isDensity_smoothPow hUne hWne ℓ)
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (AddChar G ℂ), Q = {ψ | 1 / 2 ≤ ‖ft (mu U) ψ‖} := ⟨_, rfl⟩
  have hΦQ : ∀ ψ, ψ ∉ Q → ‖ft Φ ψ‖ ≤ (1 / 2) ^ ℓ := by
    intro ψ hψ
    simp only [hQ, Set.mem_ofPred_eq, not_le] at hψ
    rw [hΦ, ft_smoothPow, norm_mul, norm_pow]
    have h1 := norm_ft_le_one (isDensity_mu hWne) ψ
    calc ‖ft (mu U) ψ‖ ^ ℓ * ‖ft (mu W) ψ‖ ≤ (1 / 2) ^ ℓ * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hψ.le ℓ) h1 (norm_nonneg _) (by positivity)
      _ = (1 / 2) ^ ℓ := mul_one _
  have hQsymm : ∀ ψ ∈ Q, ψ⁻¹ ∈ Q := by
    intro ψ hψ
    simp only [hQ, Set.mem_ofPred_eq] at hψ ⊢
    rwa [ft_inv_char, Complex.norm_conj]
  -- `|V^♯| ≤ 2 |V|`
  have hVpos : (0 : ℝ) < (bohr Γ ρ).card := card_bohr_pos Γ hρ0.le
  have hW2 : (W.card : ℝ) ≤ 2 * (bohr Γ ρ).card := by
    have h := hreg (1 / (100 * d)) (by rw [abs_of_pos (by positivity)])
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (100 * d))] at h
    have h2 := (abs_le.1 h).2
    have e : 100 * d * (1 / (100 * d)) = 1 := by field_simp
    rw [e, div_sub_one hVpos.ne', div_le_one hVpos] at h2
    rw [hW]; linarith
  have hΦq : ∀ x, q x ≠ 0 → Real.exp (-m) * q x / 2 ≤ Φ x := by
    intro x hx
    have hx1 := hsupp x hx
    have hrad : (1 + 1 / (200 * d)) * ρ ≤ (1 + 1 / (100 * d)) * ρ - (ℓ : ℝ) * (sU * ρ) := by
      have h1 : (ℓ : ℝ) * sU ≤ 1 / (200 * d) := by
        calc (ℓ : ℝ) * sU ≤ ℓ * t := mul_le_mul_of_nonneg_left hsU2 hℓpos.le
          _ = 1 / (200 * d) := by rw [ht]; field_simp
      have h2 : 1 / (100 * d) = 2 * (1 / (200 * d)) := by field_simp; ring
      nlinarith
    have hval := smoothPow_eq_of_mem (Γ := Γ) (R := (1 + 1 / (100 * d)) * ρ) (s := sU * ρ)
      (by positivity) ℓ x (bohr_mono Γ hrad hx1)
    rw [hΦ, hval]
    have hqx := hpt x
    have hM := card_pos_real (G := G)
    rw [div_le_div_iff₀ hM hVpos] at hqx
    unfold beta
    rw [inv_div, le_div_iff₀ (by exact_mod_cast hWne.card_pos)]
    have hem : Real.exp (-m) * Real.exp m = 1 := by rw [← Real.exp_add]; simp
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hWne.card_pos
    -- `e^{-m} q(x) |W| / 2 ≤ e^{-m} q(x) |V| ≤ e^{-m} e^m M = M`
    have h1 : Real.exp (-m) * q x / 2 * W.card ≤ Real.exp (-m) * (q x * (bohr Γ ρ).card) := by
      have := mul_le_mul_of_nonneg_left hW2 (mul_nonneg (Real.exp_pos (-m)).le (hq.1 x))
      nlinarith
    have h2 : Real.exp (-m) * (q x * (bohr Γ ρ).card) ≤ Fintype.card G :=
      calc Real.exp (-m) * (q x * (bohr Γ ρ).card) ≤ Real.exp (-m) * (Real.exp m * Fintype.card G) :=
            mul_le_mul_of_nonneg_left hqx (Real.exp_pos _).le
        _ = Fintype.card G := by rw [← mul_assoc, hem, one_mul]
    linarith
  -- the desired characters and a maximal dissociated family
  clear_value d R t U W
  obtain ⟨D, hD⟩ : ∃ D : Finset (AddChar G ℂ), D = univ.filter fun χ => δ ≤ ‖ft q χ‖ := ⟨_, rfl⟩
  have hsmall : ∀ T ⊆ D, DissocMod Q T → T.card < ℓ := by
    intro T hTD hT
    by_contra hcon
    push Not at hcon
    obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq hcon
    exact riesz_product_false hq hm hδ hδ1 hℓδ hΦ0 hΦq Q hΦ1 hΦQ T'
      (fun χ hχ => by have := hTD (hT'T hχ); rw [hD, mem_filter] at this; exact this.2)
      (hT.mono hT'T) hT'c
  have hfam : ((D.powerset.filter fun T => DissocMod Q T)).Nonempty := by
    refine ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, ?_⟩⟩
    intro ε hε hne
    exact absurd (funext fun χ => hε χ (Finset.notMem_empty χ)) hne
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image _ Finset.card hfam
  obtain ⟨hSD, hSdis⟩ := mem_filter.1 hSmem
  rw [mem_powerset] at hSD
  have hSc : S.card < ℓ := hsmall S hSD hSdis
  have hdecomp : ∀ χ ∈ D, χ ∉ S →
      ∃ ψ ∈ Q, ∃ ε : AddChar G ℂ → Fin 3, (∀ χ', χ' ∉ S → ε χ' = 0) ∧ χ = ψ * sprod ε := by
    intro χ hχD hχS
    refine exists_eq_mul_sprod_of_not_dissocMod hQsymm hSdis ?_
    intro hins
    have := hSmax (insert χ S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hχD hSD), hins⟩)
    rw [card_insert_of_notMem hχS] at this
    omega
  -- the new Bohr set
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ν / (800 * d) * (sU * ρ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ν / (2 * ℓ) := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; positivity
  have hBpos : 0 < B := by rw [hB]; positivity
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = min A B := ⟨_, rfl⟩
  have hρ₀pos : 0 < ρ₀ := by rw [hρ₀]; exact lt_min hApos hBpos
  have hρ₀A : ρ₀ ≤ A := by rw [hρ₀]; exact min_le_left _ _
  have hρ₀B : ρ₀ ≤ B := by rw [hρ₀]; exact min_le_right _ _
  obtain ⟨sC, hsC1, hsC2, hregC⟩ := exists_isRegular_dilate (Γ := Γ ∪ S) hρ₀pos one_pos
  have hρ'A : sC * ρ₀ ≤ A :=
    (mul_le_mul_of_nonneg_right (by linarith : sC ≤ 1) hρ₀pos.le).trans
      (by rw [one_mul]; exact hρ₀A)
  have hρ'B : sC * ρ₀ ≤ B :=
    (mul_le_mul_of_nonneg_right (by linarith : sC ≤ 1) hρ₀pos.le).trans
      (by rw [one_mul]; exact hρ₀B)
  have hAρ : A ≤ ρ := by
    have h1 : ν / (800 * d) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h2 : sU ≤ 1 := by
      have : t ≤ 1 := by
        rw [ht, div_le_one (by positivity)]; nlinarith
      linarith
    calc A = ν / (800 * d) * sU * ρ := by rw [hA]; ring
      _ ≤ 1 * 1 * ρ := by gcongr
      _ = ρ := by ring
  refine ⟨S, sC * ρ₀, ?_, ?_, hregC, ?_, hρ'A.trans hAρ, ?_⟩
  · rw [← hℓ]; exact hSc
  · exact ⟨hΓne.mono subset_union_left, by positivity, (hρ'A.trans hAρ).trans hρ1⟩
  · -- the radius lower bound
    have hsUt : 1 / (400 * d * ℓ) ≤ sU := by
      have : t / 2 = 1 / (400 * d * ℓ) := by rw [ht]; field_simp; ring
      linarith
    set L : ℝ := (ℓ : ℝ) with hL
    have hℓR : L ≤ 65 * R := by linarith
    have hd2 : (0 : ℝ) < d ^ 2 := by positivity
    have hkey : ρ * ν / (20800000 * d ^ 2 * R) ≤ ρ * ν / (320000 * d ^ 2 * L) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left hℓR (by positivity : (0 : ℝ) ≤ 320000 * d ^ 2)
      linarith
    have hmidA : ρ * ν / (320000 * d ^ 2 * L) ≤ A := by
      have e : ρ * ν / (320000 * d ^ 2 * L) = ν / (800 * d) * (1 / (400 * d * L) * ρ) := by
        field_simp; ring
      rw [e, hA]
      gcongr
    have hmidB : ρ * ν / (320000 * d ^ 2 * L) ≤ B := by
      have e : ρ * ν / (320000 * d ^ 2 * L) = (ρ / (160000 * d ^ 2)) * (ν / (2 * L)) := by
        field_simp; ring
      rw [e, hB]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd1
      linarith
    have hmid : ρ * ν / (20800000 * d ^ 2 * R) ≤ ρ₀ := by
      rw [hρ₀]; exact le_min (hkey.trans hmidA) (hkey.trans hmidB)
    have e : ρ * ν / (41600000 * d ^ 2 * R) = (ρ * ν / (20800000 * d ^ 2 * R)) / 2 := by
      field_simp; ring
    rw [e]
    have h1 : ρ₀ / 2 ≤ sC * ρ₀ := by
      rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right hsC1 hρ₀pos.le
    exact (div_le_div_of_nonneg_right hmid (by norm_num)).trans h1
  · -- the conclusion (4)
    intro x hx χ hχ
    have hxU : x ∈ bohr Γ (ν / (800 * d) * (sU * ρ)) := by
      rw [← hA]; exact bohr_mono Γ hρ'A (bohr_anti_freq subset_union_left _ hx)
    have hxS : ∀ χ' ∈ S, ‖1 - χ' x‖ ≤ B := by
      intro χ' hχ'
      exact ((mem_bohr.1 hx) χ' (mem_union_right _ hχ')).trans hρ'B
    have hQx : ∀ ψ ∈ Q, ‖1 - ψ x‖ ≤ ν / 2 := by
      intro ψ hψ
      simp only [hQ, Set.mem_ofPred_eq] at hψ
      have h1 := norm_one_sub_char_mul_norm_ft_le (mu U) x ψ
      have h800 : (0 : ℝ) < 800 * d := by linarith
      have h100 : (0 : ℝ) < 100 * d := by linarith
      have hu : ν / (800 * d) ≤ 1 / (100 * d) := by
        rw [div_le_div_iff₀ h800 h100]
        have := mul_le_mul_of_nonneg_right hν1 h100.le
        linarith
      have hsUρ : 0 ≤ sU * ρ := (mul_pos hsUpos hρ0).le
      have hu' : ν / (800 * d) ≤ 1 / (100 * (Γ.card : ℝ)) := by rw [← hd]; exact hu
      have h2 := expect_abs_mu_shift_sub_le (Γ := Γ) (ρ := sU * ρ) (u := ν / (800 * d))
        hsUρ hregU (div_pos hν h800) hu' hxU
      have h3 : 200 * d * (ν / (800 * d)) = ν / 4 := by field_simp; ring
      rw [← hd, h3, ← hU] at h2
      have h4 : ‖1 - ψ x‖ * (1 / 2) ≤ ν / 4 :=
        (mul_le_mul_of_nonneg_left hψ (norm_nonneg _)).trans (h1.trans h2)
      linarith
    have hχD : χ ∈ D := by rw [hD]; exact mem_filter.2 ⟨mem_univ _, hχ⟩
    have hBν : B ≤ ν / 2 := by
      rw [hB, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
        intro h; rw [h] at hℓpos; simp at hℓpos)
      have := mul_le_mul_of_nonneg_left h1 hν.le
      linarith
    by_cases hχS : χ ∈ S
    · exact (hxS χ hχS).trans (hBν.trans (by linarith only [hν]))
    · obtain ⟨ψ, hψQ, ε, hεS, rfl⟩ := hdecomp χ hχD hχS
      have h1 := norm_one_sub_mul_apply_le ψ (sprod ε) x
      have h2 := norm_one_sub_sprod_le hεS hxS hBpos.le
      have h3 : (S.card : ℝ) * B ≤ ν / 2 := by
        have : (S.card : ℝ) ≤ ℓ := by exact_mod_cast hSc.le
        calc (S.card : ℝ) * B ≤ ℓ * B := mul_le_mul_of_nonneg_right this hBpos.le
          _ = ν / 2 := by rw [hB]; field_simp
      linarith only [h1, h2, h3, hQx ψ hψQ]

end LeanProofs.FinAnalysis
