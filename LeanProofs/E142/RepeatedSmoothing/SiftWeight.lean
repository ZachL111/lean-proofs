import LeanProofs.E142.RepeatedSmoothing.SiftBasic


open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem siftMoment_zero {w : G → ℝ} (J : G → ℝ) (hw1 : 𝔼 x, w x = 1) : siftMoment w J 0 = 1 := by
  simp [siftMoment, hw1]

omit [AddCommGroup G] in
theorem siftMoment_nonneg {w J : G → ℝ} (hw : ∀ x, 0 ≤ w x) (hJ : ∀ x, 0 ≤ J x) (p : ℕ) :
    0 ≤ siftMoment w J p :=
  Finset.expect_nonneg fun x _ => mul_nonneg (hw x) (pow_nonneg (hJ x) p)

/-- Jensen under the density `q`: `(𝔼 q J)^p ≤ 𝔼 q J^p` (line 268). -/
theorem pow_expect_mul_le {q J : G → ℝ} (hq : IsDensity q) (hJ : ∀ x, 0 ≤ J x) {p : ℕ} (hp : 1 ≤ p) :
    (𝔼 x, q x * J x) ^ p ≤ 𝔼 x, q x * J x ^ p := by
  have := rpow_expect_mul_le q J hq.1 hq.2 hJ (p := (p : ℝ)) (by exact_mod_cast hp)
  simpa only [Real.rpow_natCast] using this

omit [AddCommGroup G] in
/-- Cauchy-Schwarz under the weight: `M_{p+1}^2 ≤ M_p M_{p+2}` (the "Hölder" of line 267). -/
theorem siftMoment_sq_le {w J : G → ℝ} (hw : ∀ x, 0 ≤ w x) (hJ : ∀ x, 0 ≤ J x) (p : ℕ) :
    siftMoment w J (p + 1) ^ 2 ≤ siftMoment w J p * siftMoment w J (p + 2) := by
  unfold siftMoment
  simp only [Fintype.expect_eq_sum_div_card]
  rw [div_pow, div_mul_div_comm, sq (Fintype.card G : ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hw x) (pow_nonneg (hJ x) _))
    (fun x _ => mul_nonneg (hw x) (pow_nonneg (hJ x) _)) (fun x _ => le_of_eq (by ring))

/-- Equation (6) from its three inputs: a density weight `w` dominating `q/(2e^m)`, `J ≥ 0`, and
`e^b ≤ 𝔼 q J`. -/
theorem eq6_core {w J q : G → ℝ} {m b : ℝ} (hw : ∀ z, 0 ≤ w z) (hw1 : 𝔼 z, w z = 1)
    (hJ : ∀ z, 0 ≤ J z) (hq : IsDensity q) (hqw : ∀ z, q z ≤ 2 * Real.exp m * w z)
    (hb : Real.exp b ≤ 𝔼 z, q z * J z) (hm : 1 ≤ m) :
    siftMoment w J 0 = 1 ∧ (∀ p : ℕ, 0 < siftMoment w J p) ∧ siftA w J b 0 = 0 ∧
    (∀ p : ℕ, 1 ≤ p → siftDelta w J b (p + 1) ≤ siftDelta w J b p) ∧
    (∀ p : ℕ, siftA w J b p ≤ m + Real.log 2) ∧
    (∀ p : ℕ, 1 ≤ p → siftDelta w J b p ≤ (m + Real.log 2) / p) := by
  have hM0 : siftMoment w J 0 = 1 := siftMoment_zero J hw1
  -- `e^{pb} ≤ 𝔼 q J^p ≤ 2 e^m M_p`
  have key : ∀ p : ℕ, 1 ≤ p → Real.exp (p * b) ≤ 2 * Real.exp m * siftMoment w J p := by
    intro p hp
    have h1 : Real.exp (p * b) = Real.exp b ^ p := by rw [← Real.exp_nat_mul]
    have h2 : Real.exp b ^ p ≤ (𝔼 z, q z * J z) ^ p := pow_le_pow_left₀ (Real.exp_pos b).le hb p
    have h3 := pow_expect_mul_le hq hJ hp
    have h4 : 𝔼 z, q z * J z ^ p ≤ 𝔼 z, 2 * Real.exp m * w z * J z ^ p :=
      Finset.expect_le_expect fun z _ => mul_le_mul_of_nonneg_right (hqw z) (pow_nonneg (hJ z) p)
    have h5 : 𝔼 z, 2 * Real.exp m * w z * J z ^ p = 2 * Real.exp m * siftMoment w J p := by
      unfold siftMoment; rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun z _ => by ring
    linarith
  have hMpos : ∀ p : ℕ, 0 < siftMoment w J p := by
    intro p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [hM0]; exact one_pos
    · have := key p hp
      have h2 : 0 < 2 * Real.exp m * siftMoment w J p := lt_of_lt_of_le (Real.exp_pos _) this
      exact pos_of_mul_pos_right h2 (by positivity)
  have hA0 : siftA w J b 0 = 0 := by simp [siftA, hM0]
  have hconc : ∀ p : ℕ, 1 ≤ p → siftDelta w J b (p + 1) ≤ siftDelta w J b p := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have hsq := siftMoment_sq_le hw hJ k
    have hlog : Real.log (siftMoment w J (k + 1) ^ 2) ≤
        Real.log (siftMoment w J k * siftMoment w J (k + 2)) :=
      Real.log_le_log (pow_pos (hMpos _) 2) hsq
    rw [Real.log_pow, Real.log_mul (hMpos k).ne' (hMpos (k + 2)).ne'] at hlog
    unfold siftDelta siftA
    simp only [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 from rfl]
    push_cast at hlog ⊢
    linarith
  have hA : ∀ p : ℕ, siftA w J b p ≤ m + Real.log 2 := by
    intro p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [hA0]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    · have h1 := Real.log_le_log (Real.exp_pos _) (key p hp)
      rw [Real.log_exp, Real.log_mul (by positivity) (hMpos p).ne',
        Real.log_mul (by norm_num) (Real.exp_pos m).ne', Real.log_exp] at h1
      unfold siftA; linarith
  -- `p Δ_p ≤ A_p`
  have hpd : ∀ p : ℕ, 1 ≤ p → (p : ℝ) * siftDelta w J b p ≤ siftA w J b p := by
    intro p hp
    induction p with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [siftDelta, hA0]
      · have h1 := ih hk
        have h2 := hconc k hk
        have h3 : siftDelta w J b (k + 1) = siftA w J b (k + 1) - siftA w J b k := by
          simp [siftDelta]
        push_cast
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
  refine ⟨hM0, hMpos, hA0, hconc, hA, fun p hp => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ hp0, mul_comm]
  exact (hpd p hp).trans (hA p)

/-! ### Bohr set facts of the setting -/

theorem omega_nonneg (d : ℕ) (L : ℝ) : 0 ≤ omega d L := by
  unfold omega; exact inv_nonneg.2 (by positivity)

/-- The only Bohr set fact Section 2 needs (line 248): for a regular `V` of rank `d` and
`0 ≤ u ≤ 1/(100d)`, `|V_{1+u}| ≤ 2|V|`. Proved here from the definition of regularity. -/
theorem card_bohr_dilate_le_two {Γ : Finset (AddChar G ℂ)} {ρ u : ℝ} (hρ : 0 ≤ ρ) (hreg : IsRegular Γ ρ)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / (100 * (Γ.card : ℝ))) :
    ((bohr Γ ((1 + u) * ρ)).card : ℝ) ≤ 2 * (bohr Γ ρ).card := by
  have hpos : (0 : ℝ) < (bohr Γ ρ).card := by exact_mod_cast (bohr_nonempty Γ hρ).card_pos
  have h1 := hreg u (by rwa [abs_of_nonneg hu0])
  rw [abs_of_nonneg hu0] at h1
  have h2 : 100 * (Γ.card : ℝ) * u ≤ 1 := by
    rcases Nat.eq_zero_or_pos Γ.card with hd | hd
    · rw [hd]; simp
    · have hd' : (0 : ℝ) < 100 * (Γ.card : ℝ) := by positivity
      rw [le_div_iff₀ hd'] at hu; linarith
  have h3 := (abs_le.1 h1).2
  have h4 : ((bohr Γ ((1 + u) * ρ)).card : ℝ) / (bohr Γ ρ).card ≤ 2 := by linarith
  rwa [div_le_iff₀ hpos] at h4

/-- `(ι + 1) ω ≤ 1/(100 d)` when `ι ≤ L` and `L ≥ 1` (line 248; any `L` with `ι + 1 ≤ 100 L^2` works). -/
theorem succ_mul_omega_le {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 1 ≤ L) {ι : ℕ} (hι : (ι : ℝ) ≤ L) :
    ((ι : ℝ) + 1) * omega d L ≤ 1 / (100 * (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold omega
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (ι : ℝ) + 1 ≤ 100 * L ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hd'.le]

/-- `z ∈ supp q`, `x ∈ V_*` give `x + z ∈ V_+` (line 261). -/
theorem add_mem_hostPlus {Γ : Finset (AddChar G ℂ)} {ρ L s : ℝ} {ι : ℕ} (hρ : 0 ≤ ρ)
    (hs : s ≤ omega Γ.card L) {x z : G} (hx : x ∈ bohr Γ (s * ρ))
    (hz : z ∈ bohr Γ ((1 + (ι : ℝ) * omega Γ.card L) * ρ)) : x + z ∈ hostPlus Γ ρ L ι := by
  have h := add_mem_bohr hx hz
  refine bohr_mono Γ ?_ h
  nlinarith

theorem hostPlus_nonempty {Γ : Finset (AddChar G ℂ)} {ρ L : ℝ} {ι : ℕ} (hρ : 0 ≤ ρ) :
    (hostPlus Γ ρ L ι).Nonempty :=
  bohr_nonempty Γ (mul_nonneg (by have := omega_nonneg Γ.card L; positivity) hρ)

theorem bohr_subset_hostPlus (Γ : Finset (AddChar G ℂ)) {ρ L : ℝ} {ι : ℕ} (hρ : 0 ≤ ρ) :
    bohr Γ ρ ⊆ hostPlus Γ ρ L ι := by
  refine bohr_mono Γ ?_
  have := omega_nonneg Γ.card L
  have : 0 ≤ ((ι : ℝ) + 1) * omega Γ.card L := by positivity
  nlinarith

/-- S1 (lines 260-262): in the setting, `q ≤ 2 e^m ρ`. -/
theorem le_two_exp_mul_siftWeight {Γ : Finset (AddChar G ℂ)} {ρ L m s : ℝ} {ι : ℕ} {q : G → ℝ}
    (hpres : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ)
    (hqc : HasPointCost q Γ ρ L m ι) (hL : 1 ≤ L) (hι : (ι : ℝ) ≤ L)
    (hs1 : omega Γ.card L / 2 ≤ s) (hs2 : s ≤ omega Γ.card L) (z : G) :
    q z ≤ 2 * Real.exp m * siftWeight Γ ρ L ι s z := by
  have hρ : 0 ≤ ρ := hpres.2.1.le
  have hs0 : 0 ≤ s := le_trans (by have := omega_nonneg Γ.card L; linarith) hs1
  have hSne : (bohr Γ (s * ρ)).Nonempty := bohr_nonempty Γ (mul_nonneg hs0 hρ)
  have hw0 : 0 ≤ siftWeight Γ ρ L ι s z := corr_nonneg (mu_nonneg _) (mu_nonneg _) z
  by_cases hz : q z = 0
  · rw [hz]; positivity
  have hw : siftWeight Γ ρ L ι s z = (beta (hostPlus Γ ρ L ι))⁻¹ :=
    corr_mu_of_add_mem hSne z fun x hx => add_mem_hostPlus hρ hs2 hx (hqc.1 z hz)
  have hN : (0 : ℝ) < Fintype.card G := card_pos_real
  have hV : (0 : ℝ) < (bohr Γ ρ).card := by exact_mod_cast (bohr_nonempty Γ hρ).card_pos
  have hT : ((hostPlus Γ ρ L ι).card : ℝ) ≤ 2 * (bohr Γ ρ).card := by
    have hd : 0 < Γ.card := Finset.card_pos.2 hpres.1
    have := card_bohr_dilate_le_two hρ hreg (by have := omega_nonneg Γ.card L; positivity)
      (succ_mul_omega_le hd hL hι)
    simpa [hostPlus] using this
  have hT0 : (0 : ℝ) < (hostPlus Γ ρ L ι).card := by
    exact_mod_cast (hostPlus_nonempty (L := L) (ι := ι) hρ).card_pos
  rw [hw, beta, inv_div]
  have h1 : q z ≤ Real.exp m / (bohr Γ ρ).card * Fintype.card G := by
    have := hqc.2 z; rwa [div_le_iff₀ hN] at this
  calc q z ≤ Real.exp m / (bohr Γ ρ).card * Fintype.card G := h1
    _ = 2 * Real.exp m * (Fintype.card G / (2 * (bohr Γ ρ).card)) := by field_simp
    _ ≤ 2 * Real.exp m * (Fintype.card G / (hostPlus Γ ρ L ι).card) := by
        gcongr

/-- Equation (6) of repeated-smoothing, with threshold `L₀ = 1`. -/
theorem equation_6 : Equation_6 := by
  refine ⟨1, fun L hL G _ _ _ Γ ρ hpres hreg q m ι hq hqc hm hι β a aₕ b f h hβ _ hf hh _ _ hb
    s hs1 hs2 _ => ?_⟩
  have hρ : 0 ≤ ρ := hpres.2.1.le
  have hs0 : 0 ≤ s := le_trans (by have := omega_nonneg Γ.card L; linarith) hs1
  have hSne : (bohr Γ (s * ρ)).Nonempty := bohr_nonempty Γ (mul_nonneg hs0 hρ)
  have hw1 : 𝔼 z, siftWeight Γ ρ L ι s z = 1 := by
    rw [siftWeight, expect_corr, expect_mu hSne, expect_mu (hostPlus_nonempty hρ), one_mul]
  have hqw := le_two_exp_mul_siftWeight hpres hreg hqc hL hι hs1 hs2
  have hJ := siftJ_nonneg hβ.le hf.1 hh.1
  have hb' : Real.exp b ≤ 𝔼 z, q z * siftJ β f h z := by rwa [expect_mul_siftJ]
  exact ⟨hqw, eq6_core (corr_nonneg (mu_nonneg _) (mu_nonneg _)) hw1 hJ hq hqw hb' hm⟩

end LeanProofs.E142.RepeatedSmoothing
