import LeanProofs.Common.BoundedPartFinish
import LeanProofs.Common.LocalSpectrum

/-!
# Bounded part of the second moment: the proof with its parameters

The proof of `repeated-smoothing` Lemma 5 and `replica-permutation` Lemma 2.5 with the parameters
`T, ξ, ν, k, n, ℓ` as hypotheses (`bounded_part_core`); the constants are chosen in `BoundedPart.lean`.
The host is `V = V(Γ, ρ)` regular of rank `d`, `q` satisfies (5) / (sec2-sift-state) at `V` with index
`j ≤ U` (`U` is the paper's `L`, resp. cap parameter `U`), `V_◇ = V_s ≺_ω V`, and Lemma 2 (`local_spectrum`)
is applied on `V_◇` to `μ_𝒰` with point cost `1 + log(|V_◇|/|𝒰|)`, threshold `1/2` and error `ν`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem omega_pos' {d : ℕ} (hd : 1 ≤ d) {U : ℝ} (hU : 1 ≤ U) : 0 < omega d U := by
  unfold omega
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact inv_pos.2 (by positivity)

theorem omega_le_one {d : ℕ} (hd : 1 ≤ d) {U : ℝ} (hU : 1 ≤ U) : omega d U ≤ 1 := by
  unfold omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply inv_le_one_of_one_le₀
  have : (1 : ℝ) ≤ U ^ 2 := one_le_pow₀ hU
  nlinarith

/-- `(j + 1) ω ≤ 1/(100 d)` for `j ≤ U`, `U ≥ 1` (RS line 248, RP line 385). -/
theorem succ_mul_omega_le_inv {d : ℕ} (hd : 1 ≤ d) {U : ℝ} (hU : 1 ≤ U) {j : ℕ} (hj : (j : ℝ) ≤ U) :
    ((j : ℝ) + 1) * omega d U ≤ 1 / (100 * (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold omega
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (j : ℝ) + 1 ≤ 100 * U ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hd'.le]

set_option maxHeartbeats 1000000 in
/-- **The bounded part, with its parameters.** -/
theorem bounded_part_core {T η₀ ξ ν : ℝ} {k n ℓ : ℕ}
    (hT : 1 ≤ T) (hη0 : 0 < η₀) (hη : 2 * η₀ ≤ 1) (hξ : 0 < ξ) (hξT : 2 * ξ * T ≤ η₀)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hk : 1 ≤ k) (hνk : ν + 2 * (1 / 4) ^ k ≤ ξ * (1 - η₀))
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hℓθ : 16 * Real.exp 1 * n ≤ ℓ * (ξ / (2 * k * Real.exp 1)) ^ 2)
    {U β a m : ℝ} {f q : G → ℝ} {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {j : ℕ}
    (hβ : 0 < β) (hf : IsSubdensity f) (hfa : ∀ x, β * f x ≤ Real.exp a) (hpa : a ≤ 2 * n)
    (hU : 1 ≤ U) (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) (hq : IsDensity q)
    (hpc : HasPointCost q Γ ρ U m j) (hj : (j : ℝ) ≤ U)
    (hQ : 1 ≤ β * l2sq (conv f q))
    (htail : 𝔼 x, conv f q x * (β * conv f q x) * (if T ≤ β * conv f q x then (1 : ℝ) else 0) <
      η₀ * (β * l2sq (conv f q))) :
    ∃ (Γ₁ : Finset (AddChar G ℂ)) (ρ' mU : ℝ), 1 ≤ mU ∧ mU ≤ 2 + ℓ * (1 + m) ∧
      Γ₁.card < ⌈64 * ((1 / 2 : ℝ)⁻¹ ^ 2 * mU)⌉₊ ∧
      IsBohrPresentation (Γ ∪ Γ₁) ρ' ∧ IsRegular (Γ ∪ Γ₁) ρ' ∧
      ρ * (omega Γ.card U / 2) * ν / (41600000 * (Γ.card : ℝ) ^ 2 * ((1 / 2 : ℝ)⁻¹ ^ 2 * mU)) ≤ ρ' ∧
      ρ' ≤ ρ ∧
      (1 - 2 * η₀) ^ 2 * (β * l2sq (conv f q)) ≤
        β * l2sq (conv (conv f (mu (bohr (Γ ∪ Γ₁) ρ'))) q) := by
  classical
  obtain ⟨hΓ, hρ0, hρ1⟩ := hV
  have hd : 1 ≤ Γ.card := Finset.card_pos.2 hΓ
  set d := Γ.card with hd_def
  set ω := omega d U with hω_def
  have hω0 : 0 < ω := omega_pos' hd hU
  have hω1 : ω ≤ 1 := omega_le_one hd hU
  -- the regular dilate `V_◇ = V_s ≺_ω V`
  obtain ⟨s, hs1, hs2, hsreg⟩ := exists_isRegular_dilate (Γ := Γ) hρ0 hω0
  have hs0 : 0 < s := by linarith
  set Z := bohr Γ (s * ρ) with hZ
  set S' := bohr Γ ((1 + ((j : ℝ) + 1) * ω) * ρ) with hS'
  set N : ℝ := ((bohr Γ ρ).card : ℝ) with hN
  have hN0 : 0 < N := card_bohr_pos Γ hρ0.le
  have hS'le : (S'.card : ℝ) ≤ 2 * N :=
    card_bohr_one_add_le_two hρ0.le hreg (by positivity) (succ_mul_omega_le_inv hd hU hj)
  have hsupp : ∀ y z, q y ≠ 0 → z ∈ Z → y + z ∈ S' := by
    intro y z hy hz
    have h := add_mem_bohr (hpc.1 y hy) hz
    refine bohr_mono Γ ?_ h
    nlinarith
  -- L5a
  set g := conv f q with hg
  set Q := β * l2sq g with hQdef
  set φ := capFn β T g with hφ
  have hT0 : 0 < T := by linarith
  have hg0 : ∀ x, 0 ≤ g x := conv_nonneg hf.1 hq.1
  obtain ⟨hQT, hΦ0, hEφT, -⟩ := l5a_bounds hβ hT0 hg0 (expect_conv_isDensity_le hf hq) htail
  have hφ0 : ∀ x, 0 ≤ φ x := capFn_nonneg hβ.le hT0 hg0
  have hEφ : 0 < 𝔼 x, φ x := by
    rcases (Finset.expect_nonneg (fun x _ => hφ0 x) : 0 ≤ 𝔼 x, φ x).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ x, φ x = 0 := fun x =>
        (Finset.expect_eq_zero_iff_of_nonneg (fun x _ => hφ0 x)).1 h.symm x (Finset.mem_univ x)
      have hc : corr g φ 0 = 0 := by unfold corr; simp [hz]
      have : 0 < (1 - η₀) * Q / T := by
        have : 0 < 1 - η₀ := by linarith
        positivity
      linarith
  -- L5c
  obtain ⟨𝒰, h𝒰Z, h𝒰card, hper⟩ := almost_periods_claim (Z := Z) (S' := S') hβ hf hfa hq hφ0
    (capFn_le_one β T g) hEφ hEφT hT hN0 hpc.2 hS'le hsupp hℓ hn hk hpa hξ hℓθ
  have hZpos : (0 : ℝ) < Z.card := card_bohr_pos Γ (by positivity)
  have h𝒰pos : (0 : ℝ) < 𝒰.card := lt_of_lt_of_le (by positivity) h𝒰card
  have h𝒰ne : 𝒰.Nonempty := Finset.card_pos.1 (by exact_mod_cast h𝒰pos)
  -- Lemma 2 on `V_◇` applied to `μ_𝒰`
  set mU : ℝ := 1 + Real.log ((Z.card : ℝ) / 𝒰.card) with hmU
  have hratio : 1 ≤ (Z.card : ℝ) / 𝒰.card := by
    rw [le_div_iff₀ h𝒰pos, one_mul]; exact_mod_cast Finset.card_le_card h𝒰Z
  have hmU1 : 1 ≤ mU := by
    have := Real.log_nonneg hratio; linarith
  have hVZ : IsBohrPresentation Γ (s * ρ) := ⟨hΓ, by positivity, by nlinarith⟩
  have hsuppU : ∀ x, mu 𝒰 x ≠ 0 → x ∈ bohr Γ ((1 + 1 / (200 * (Γ.card : ℝ))) * (s * ρ)) := by
    intro x hx
    have hx𝒰 : x ∈ 𝒰 := by
      by_contra hc
      exact hx (by unfold mu; exact Set.indicator_of_notMem (by simpa using hc) _)
    refine bohr_mono Γ ?_ (h𝒰Z hx𝒰)
    have : 0 ≤ 1 / (200 * (Γ.card : ℝ)) := by positivity
    nlinarith [mul_pos hs0 hρ0]
  have hptU : ∀ x, mu 𝒰 x / (Fintype.card G : ℝ) ≤ Real.exp mU / ((bohr Γ (s * ρ)).card : ℝ) := by
    intro x
    have h1 : mu 𝒰 x / (Fintype.card G : ℝ) ≤ 1 / 𝒰.card := by
      have hle := mu_le 𝒰 x
      unfold beta at hle
      rw [inv_div] at hle
      rw [div_le_iff₀ card_pos_real]
      calc mu 𝒰 x ≤ (Fintype.card G : ℝ) / 𝒰.card := hle
        _ = 1 / 𝒰.card * (Fintype.card G : ℝ) := by ring
    have h2 : Real.exp mU / (Z.card : ℝ) = Real.exp 1 / 𝒰.card := by
      rw [hmU, Real.exp_add, Real.exp_log (by positivity)]; field_simp
    rw [← hZ, h2]
    calc mu 𝒰 x / (Fintype.card G : ℝ) ≤ 1 / 𝒰.card := h1
      _ ≤ Real.exp 1 / 𝒰.card := by
          gcongr; exact Real.one_le_exp (by norm_num)
  obtain ⟨Γ₁, ρ', hcard, hV', hreg', hρ'lo, hρ'hi, hspec⟩ :=
    local_spectrum hVZ hsreg (isDensity_mu h𝒰ne) hmU1 hsuppU hptU (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hν0 hν1
  have hC : (bohr (Γ ∪ Γ₁) ρ').Nonempty := bohr_nonempty (Γ ∪ Γ₁) hV'.2.1.le
  -- L5d
  have hQT' : Q / T * (1 - η₀) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hT0]; linarith
  have hνk' : (ν + 2 * (1 / 4) ^ k) * (Q / T) ≤ ξ := by
    have hQT0 : 0 ≤ Q / T := by positivity
    calc (ν + 2 * (1 / 4) ^ k) * (Q / T) ≤ ξ * (1 - η₀) * (Q / T) :=
          mul_le_mul_of_nonneg_right hνk hQT0
      _ = ξ * (Q / T * (1 - η₀)) := by ring
      _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left hQT' hξ.le
      _ = ξ := mul_one ξ
  have hξ' : 2 * ξ ≤ η₀ * Q / T := by
    rw [le_div_iff₀ hT0]
    calc 2 * ξ * T ≤ η₀ := hξT
      _ = η₀ * 1 := (mul_one η₀).symm
      _ ≤ η₀ * Q := mul_le_mul_of_nonneg_left hQ hη0.le
  have hfin := spectral_finish hβ hf hq hT0 htail hη h𝒰ne hC hk hν0.le hper
    (fun x hx χ hχ => hspec x hx χ hχ) hνk' hξ'
  -- the bound on the point cost `mU`
  have hmUle : mU ≤ 2 + ℓ * (1 + m) := by
    have he : (Real.exp (-m) / 2) ^ ℓ * (2 * Real.exp m) ^ ℓ = 1 := by
      rw [← mul_pow, Real.exp_neg]; field_simp; simp
    have hZU : (Z.card : ℝ) / 𝒰.card ≤ 2 * (2 * Real.exp m) ^ ℓ := by
      rw [div_le_iff₀ h𝒰pos]
      calc (Z.card : ℝ) = (Z.card * (Real.exp (-m) / 2) ^ ℓ / 2) * (2 * (2 * Real.exp m) ^ ℓ) := by
            rw [show (Z.card : ℝ) * (Real.exp (-m) / 2) ^ ℓ / 2 * (2 * (2 * Real.exp m) ^ ℓ) =
              Z.card * ((Real.exp (-m) / 2) ^ ℓ * (2 * Real.exp m) ^ ℓ) by ring, he, mul_one]
        _ ≤ 𝒰.card * (2 * (2 * Real.exp m) ^ ℓ) :=
            mul_le_mul_of_nonneg_right h𝒰card (by positivity)
        _ = 2 * (2 * Real.exp m) ^ ℓ * 𝒰.card := by ring
    have hlog : Real.log ((Z.card : ℝ) / 𝒰.card) ≤ Real.log 2 + ℓ * (Real.log 2 + m) := by
      calc Real.log ((Z.card : ℝ) / 𝒰.card) ≤ Real.log (2 * (2 * Real.exp m) ^ ℓ) :=
            Real.log_le_log (by positivity) hZU
        _ = Real.log 2 + ℓ * (Real.log 2 + m) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
              Real.log_mul (by norm_num) (by positivity), Real.log_exp]
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; norm_num at this; linarith
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have hℓm : (ℓ : ℝ) * (Real.log 2 + m) ≤ ℓ * (1 + m) :=
      mul_le_mul_of_nonneg_left (by linarith) hℓ0
    rw [hmU]
    linarith
  refine ⟨Γ₁, ρ', mU, hmU1, hmUle, hcard, hV', hreg', ?_, ?_, hfin⟩
  · refine le_trans ?_ hρ'lo
    have hden : 0 < 41600000 * (Γ.card : ℝ) ^ 2 * ((1 / 2 : ℝ)⁻¹ ^ 2 * mU) := by positivity
    rw [div_le_div_iff_of_pos_right hden]
    have : ω / 2 ≤ s := hs1
    calc ρ * (ω / 2) * ν ≤ ρ * s * ν := by gcongr
      _ = s * ρ * ν := by ring
  · calc ρ' ≤ s * ρ := hρ'hi
      _ ≤ 1 * ρ := by gcongr; linarith
      _ = ρ := one_mul ρ

end LeanProofs.FinAnalysis
