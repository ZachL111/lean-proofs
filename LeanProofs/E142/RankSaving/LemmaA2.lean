import LeanProofs.E142.RankSaving.Statements
import LeanProofs.Common.LocalSpectrum
import LeanProofs.Common.BohrBasic
import LeanProofs.Common.Bohr


namespace LeanProofs.E142.RankSaving

open LeanProofs.FinAnalysis

theorem lemma_A2 : Lemma_A2 := by
  refine ⟨Real.log 2 / 41600000, by positivity, 65 / Real.log 2, by positivity, ?_⟩
  intro G _ _ _ Γ r hV hreg Y hYB hY δ ν hδ hδ1 hν hν1
  classical
  intro ξ R
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hBpos : (0 : ℝ) < (bohr Γ r).card := card_bohr_pos Γ hV.2.1.le
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hξpos : 0 < ξ := div_pos hYpos hBpos
  have hξ1 : ξ ≤ 1 := by
    rw [div_le_one hBpos]; exact_mod_cast Finset.card_le_card hYB
  have hlogξ : Real.log 2 ≤ Real.log (2 / ξ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hξpos]; linarith)
  set m : ℝ := Real.log (2 / ξ) / Real.log 2 with hm_def
  have hm1 : 1 ≤ m := by rw [hm_def, le_div_iff₀ hl2]; linarith
  have hmlog : Real.log (2 / ξ) ≤ m := by
    rw [hm_def, le_div_iff₀ hl2]
    have h0 : 0 ≤ Real.log (2 / ξ) := le_trans hl2.le hlogξ
    nlinarith
  have hq : IsDensity (mu Y) := isDensity_mu hY
  have hsupp : ∀ x, mu Y x ≠ 0 → x ∈ bohr Γ ((1 + 1 / (200 * (Γ.card : ℝ))) * r) := by
    intro x hx
    have hxY : x ∈ Y := by
      by_contra hn; apply hx; rw [mu_apply]; simp [hn]
    have hle : r ≤ (1 + 1 / (200 * (Γ.card : ℝ))) * r := by
      have : 0 ≤ 1 / (200 * (Γ.card : ℝ)) := by positivity
      nlinarith [hV.2.1]
    exact bohr_mono Γ hle (hYB hxY)
  have hpt : ∀ x, mu Y x / (Fintype.card G : ℝ) ≤ Real.exp m / ((bohr Γ r).card : ℝ) := by
    intro x
    have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h1 : mu Y x / (Fintype.card G : ℝ) ≤ 1 / (Y.card : ℝ) := by
      have hle := mu_le Y x
      have hb : (beta Y)⁻¹ / (Fintype.card G : ℝ) = 1 / (Y.card : ℝ) := by
        unfold beta; field_simp
      rw [← hb]
      exact div_le_div_of_nonneg_right hle hN.le
    have h2 : 1 / (Y.card : ℝ) ≤ Real.exp m / ((bohr Γ r).card : ℝ) := by
      rw [div_le_div_iff₀ hYpos hBpos, one_mul]
      have he : 2 / ξ ≤ Real.exp m := by
        calc 2 / ξ = Real.exp (Real.log (2 / ξ)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp m := Real.exp_le_exp.2 hmlog
      have : (bohr Γ r).card / (Y.card : ℝ) ≤ Real.exp m := by
        have : (bohr Γ r).card / (Y.card : ℝ) = 1 / ξ := by simp only [ξ]; field_simp
        rw [this]
        calc 1 / ξ ≤ 2 / ξ := by gcongr; norm_num
          _ ≤ _ := he
      rwa [div_le_iff₀ hYpos] at this
    exact h1.trans h2
  obtain ⟨Γ₁, r', hcard, hV', hreg', hlow, hup, hconc⟩ :=
    local_spectrum hV hreg hq hm1 hsupp hpt hδ hδ1 hν hν1
  have hδinv : 1 ≤ δ⁻¹ := one_le_inv_iff₀.2 ⟨hδ, hδ1⟩
  have hRm : δ⁻¹ ^ 2 * m = R / Real.log 2 := by
    simp only [R, hm_def]; ring
  have hRpos : 0 < R := by
    simp only [R]; exact mul_pos (by positivity) (lt_of_lt_of_le hl2 hlogξ)
  refine ⟨Γ ∪ Γ₁, r', hV', hreg', ?_, ?_, hup, hconc⟩
  · have h1 : (⌈64 * (δ⁻¹ ^ 2 * m)⌉₊ : ℝ) < 64 * (δ⁻¹ ^ 2 * m) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : ((Γ ∪ Γ₁).card : ℝ) ≤ Γ.card + Γ₁.card := by exact_mod_cast Finset.card_union_le Γ Γ₁
    have h3 : (Γ₁.card : ℝ) < ⌈64 * (δ⁻¹ ^ 2 * m)⌉₊ := by exact_mod_cast hcard
    have hR1 : 1 ≤ δ⁻¹ ^ 2 * m := by nlinarith [one_le_pow₀ (n := 2) hδinv]
    have hR' : R = Real.log 2 * (δ⁻¹ ^ 2 * m) := by rw [hRm]; field_simp
    have h4 : 64 * (δ⁻¹ ^ 2 * m) + 1 ≤ 65 / Real.log 2 * R := by
      rw [hR', show 65 / Real.log 2 * (Real.log 2 * (δ⁻¹ ^ 2 * m)) = 65 * (δ⁻¹ ^ 2 * m) by field_simp]
      linarith
    linarith
  · have hd : (0 : ℝ) < Γ.card := by exact_mod_cast hV.1.card_pos
    have e : Real.log 2 / 41600000 * r * ν / ((Γ.card : ℝ) ^ 2 * R) =
        r * ν / (41600000 * (Γ.card : ℝ) ^ 2 * (δ⁻¹ ^ 2 * m)) := by
      rw [hRm]; field_simp
    rw [e]; exact hlow

end LeanProofs.E142.RankSaving
