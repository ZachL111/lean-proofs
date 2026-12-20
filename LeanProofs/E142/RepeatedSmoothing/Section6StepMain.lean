import LeanProofs.E142.RepeatedSmoothing.Section6StepFail

/-!
# repeated-smoothing, Section 6: one step (lines 867-964), assembled

`section6_step`: from Proposition 6, for each `0 < τ < 1/10` there are `L₀`, `K`, `K'` such that for all
`L ≥ L₀`, every finite abelian group of odd order, every regular Bohr set `B = V(Γ, r)` of rank `d ≥ 1` and
every nonempty `A ⊆ B` with `L ≥ 3 + log(2/α)`, `α = |A|/|B|`: either (26) holds or the increment (28) holds.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- **One step of Section 6** (lines 867-964): nodes T1a-T1g. -/
theorem section6_step (hP6 : Proposition_6) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 10) :
    ∃ L₀ K K' : ℝ, 0 < K ∧ 0 < K' ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], Odd (Fintype.card G) →
      ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
      ∀ A : Finset G, A ⊆ bohr Γ r → A.Nonempty →
        3 + Real.log (2 / ((A.card : ℝ) / (bohr Γ r).card)) ≤ L →
        StepCount Γ r A ∨ StepIncrement K K' τ L Γ r A := by
  obtain ⟨L₆, K₆, K₆', hK, hK', h⟩ := p6Body_of_proposition_6 hP6 hτ hτ' (C₀ := 401) (by norm_num)
  have hW := log_four_div_cloc_nonneg
  refine ⟨max L₆ 3, 3 * K₆, radK K₆', by positivity, by unfold radK; positivity, ?_⟩
  intro L hL G _ _ _ hG Γ r hB hreg A hA hAne hLα
  have h6 := h L (le_of_max_le_left hL) G hG
  have hL3 : 3 ≤ L := le_of_max_le_right hL
  obtain ⟨hΓ, hr, hr1⟩ := hB
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hΓ.card_pos
  have hd0 : (0 : ℝ) < Γ.card := by linarith
  have hc := cloc_pos
  have hcd := cloc_div_le hd1
  obtain ⟨s₁, hs₁, hs₁', hreg₁⟩ := exists_isRegular_dilate (Γ := Γ) hr (t := cloc / Γ.card) (by positivity)
  have hs₁0 : 0 < s₁ := lt_of_lt_of_le (by positivity) hs₁
  have hre0 : 0 < s₁ * r := mul_pos hs₁0 hr
  obtain ⟨s₂, hs₂, hs₂', hreg₂⟩ := exists_isRegular_dilate (Γ := Γ) hre0 (t := cloc / (2 * Γ.card))
    (by positivity)
  have hs₂0 : 0 < s₂ := lt_of_lt_of_le (by positivity) hs₂
  have hc2 : cloc / (2 * (Γ.card : ℝ)) ≤ cloc / Γ.card :=
    div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
  have hs₁1 : s₁ ≤ 1 := by linarith
  have hs₂1 : s₂ ≤ 1 := by linarith
  have hlogL : 1 ≤ Real.log L := le_trans one_le_log_three (Real.log_le_log (by norm_num) hL3)
  have hlog2 : 0 ≤ Real.log (2 * Γ.card * L) := Real.log_nonneg (by nlinarith)
  have hY : 0 ≤ Real.log L * Real.log (2 * Γ.card * L) := mul_nonneg (by linarith) hlog2
  obtain ⟨f1, -⟩ := dilate_factors (s := s₁) hd1
  obtain ⟨-, g2⟩ := dilate_factors (s := s₂) hd1
  have l1 := log_inv_dilate_le hd1 hL3 (f1 hs₁)
  have l2 := log_inv_dilate_le hd1 hL3 (g2 hs₂)
  have hBc : (0 : ℝ) < (bohr Γ r).card := by exact_mod_cast card_bohr_pos' Γ hr.le
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hα0 : 0 < (A.card : ℝ) / (bohr Γ r).card := div_pos hAc hBc
  have hr₁ : s₁ * r ≤ cloc / Γ.card * r := mul_le_mul_of_nonneg_right hs₁' hr.le
  have hr₂ : s₂ * (s₁ * r) ≤ cloc / Γ.card * r := by
    calc s₂ * (s₁ * r) ≤ 1 * (s₁ * r) := mul_le_mul_of_nonneg_right hs₂1 hre0.le
      _ ≤ _ := by rw [one_mul]; exact hr₁
  rcases two_scales ⟨hΓ, hr, hr1⟩ hreg hA hAne hre0.le hr₁ (mul_pos hs₂0 hre0).le hr₂ with
    ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, h₁, h₂⟩
  · -- density gain on a translate of `B_end`
    right
    refine step_elementary hK.le hK'.le hL3 hΓ hr hr1 hs₁0 hs₁1 hreg₁ ?_ ht
    have : 0 ≤ (Real.log (4 / cloc) + 1) * (Real.log L * Real.log (2 * Γ.card * L)) := by positivity
    linarith
  · -- density gain on a translate of `B_mid`
    right
    rw [← mul_assoc] at ht hreg₂
    refine step_elementary hK.le hK'.le hL3 hΓ hr hr1 (mul_pos hs₂0 hs₁0) (by nlinarith) hreg₂ ?_ ht
    have e : (1 : ℝ) / (s₂ * s₁) = (1 / s₂) * (1 / s₁) := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  · -- a common translate
    have hBec : (0 : ℝ) < (bohr Γ (s₁ * r)).card := by exact_mod_cast card_bohr_pos' Γ hre0.le
    have hBmc : (0 : ℝ) < (bohr Γ (s₂ * (s₁ * r))).card := by
      exact_mod_cast card_bohr_pos' Γ (mul_pos hs₂0 hre0).le
    have h4s : 0 < 1 - 4 * sig := by have := sig_le; linarith
    have hαP : (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) ≤
        (((A.image (· + t)) ∩ bohr Γ (s₁ * r)).card : ℝ) / (bohr Γ (s₁ * r)).card := by
      rw [le_div_iff₀ hBec]; exact h₁
    have hγ : (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) ≤
        (((A.image (· + t)) ∩ bohr Γ (s₂ * (s₁ * r))).card : ℝ) / (bohr Γ (s₂ * (s₁ * r))).card := by
      rw [le_div_iff₀ hBmc]; exact h₂
    have hpos : 0 < (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) := mul_pos h4s hα0
    have hPne : ((A.image (· + t)) ∩ bohr Γ (s₁ * r)).Nonempty := by
      have : (0 : ℝ) < ((A.image (· + t)) ∩ bohr Γ (s₁ * r)).card :=
        (div_pos_iff_of_pos_right hBec).1 (lt_of_lt_of_le hpos hαP)
      exact card_pos.1 (by exact_mod_cast this)
    have hQne : ((A.image (· + t)) ∩ bohr Γ (s₂ * (s₁ * r))).Nonempty := by
      have : (0 : ℝ) < ((A.image (· + t)) ∩ bohr Γ (s₂ * (s₁ * r))).card :=
        (div_pos_iff_of_pos_right hBmc).1 (lt_of_lt_of_le hpos hγ)
      exact card_pos.1 (by exact_mod_cast this)
    by_cases htest : 1 / 2 ≤ beta (bohr Γ (s₁ * r)) * 𝔼 x, conv (mu ((A.image (· + t)) ∩ bohr Γ (s₁ * r)))
        (mu ((A.image (· + t)) ∩ bohr Γ (s₁ * r))) x *
          mu (((A.image (· + t)) ∩ bohr Γ (s₂ * (s₁ * r))).image (2 • ·)) x
    · left
      exact step_count_branch hG hΓ hr hr1 hAne hs₁ hs₁' hs₂ hs₂' hαP hγ hPne hQne htest
    · right
      push Not at htest
      exact step_fail_branch hG h6 hK.le hK'.le hL3 hΓ hr hr1 hAne hLα hs₁ hs₁' hreg₁ hs₂ hs₂' hreg₂
        inter_subset_left inter_subset_right inter_subset_right hαP hγ hPne hQne htest

end LeanProofs.E142.RepeatedSmoothing
