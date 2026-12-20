import LeanProofs.E142.RepeatedSmoothing.Section6Step

/-!
# repeated-smoothing, Section 6: the branch where the count test fails, up to the increment (28)

Lines 899-964: T1c-T1f give (17) for `f_0 = μ_P`, `q_0 = μ_X` at the host `V ≺_{c_loc/d} B_dbl`, and
Proposition 6 (T1g) gives the increment.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 1000000 in
/-- The failure branch (lines 899-964). `P = A⁺ ∩ B_end`, `Q = A⁺ ∩ B_mid` with `A⁺ = A + t`. -/
theorem step_fail_branch (hG : Odd (Fintype.card G)) {τ K₆ K₆' L : ℝ} (h6 : P6Body τ 401 K₆ K₆' L G)
    (hK : 0 ≤ K₆) (hK' : 0 ≤ K₆') (hL : 3 ≤ L)
    {Γ : Finset (AddChar G ℂ)} (hΓ : Γ.Nonempty) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {A : Finset G} (hAne : A.Nonempty)
    (hLα : 3 + Real.log (2 / ((A.card : ℝ) / (bohr Γ r).card)) ≤ L)
    {s₁ s₂ : ℝ} (hs₁ : cloc / Γ.card / 2 ≤ s₁) (hs₁' : s₁ ≤ cloc / Γ.card) (hreg₁ : IsRegular Γ (s₁ * r))
    (hs₂ : cloc / (2 * Γ.card) / 2 ≤ s₂) (hs₂' : s₂ ≤ cloc / (2 * Γ.card))
    (hreg₂ : IsRegular Γ (s₂ * (s₁ * r))) {t : G} {P Q : Finset G}
    (hPA : P ⊆ A.image (· + t)) (hPB : P ⊆ bohr Γ (s₁ * r))
    (hQB : Q ⊆ bohr Γ (s₂ * (s₁ * r)))
    (hαP : (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) ≤ (P.card : ℝ) / (bohr Γ (s₁ * r)).card)
    (hγ : (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) ≤
      (Q.card : ℝ) / (bohr Γ (s₂ * (s₁ * r))).card)
    (hPne : P.Nonempty) (hQne : Q.Nonempty)
    (htest : beta (bohr Γ (s₁ * r)) * 𝔼 x, conv (mu P) (mu P) x * mu (Q.image (2 • ·)) x < 1 / 2) :
    StepIncrement (3 * K₆) (radK K₆') τ L Γ r A := by
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hΓ.card_pos
  have hc := cloc_pos
  have hcd := cloc_div_le hd1
  have hs₁0 : 0 < s₁ := lt_of_lt_of_le (by positivity) hs₁
  have hs₂0 : 0 < s₂ := lt_of_lt_of_le (by positivity) hs₂
  have hre0 : 0 < s₁ * r := mul_pos hs₁0 hr
  have hrm0 : 0 < s₂ * (s₁ * r) := mul_pos hs₂0 hre0
  have hBc : (0 : ℝ) < (bohr Γ r).card := by exact_mod_cast card_bohr_pos' Γ hr.le
  have hBec : (0 : ℝ) < (bohr Γ (s₁ * r)).card := by exact_mod_cast card_bohr_pos' Γ hre0.le
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hα0 : 0 < (A.card : ℝ) / (bohr Γ r).card := div_pos hAc hBc
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
  obtain ⟨hp4, hpe, hp23, hℓ⟩ := p_choice hL
  have hd₂ : (halfChars hG Γ).card = Γ.card := card_halfChars hG Γ
  obtain ⟨s₃, hs₃, hs₃', hreg₃⟩ := exists_isRegular_dilate (Γ := halfChars hG Γ) hrm0
    (t := cloc / Γ.card) (by positivity)
  have hs₃0 : 0 < s₃ := lt_of_lt_of_le (by positivity) hs₃
  have hγp := gamma_ge_pow hα0 hLα hp23 hγ
  obtain ⟨X, hXV, hXne, hXcard, henergy⟩ := failed_test_branch hG hΓ hre0 hreg₁ hs₂0 hs₂' hreg₂
    hs₃0 hs₃' hreg₃ hPne hPB hQne hQB hp4 hpe hγp htest
  -- the hypotheses (17) of Proposition 6
  have hβP : beta P / beta (bohr Γ (s₁ * r)) = (P.card : ℝ) / (bohr Γ (s₁ * r)).card := by
    unfold beta; field_simp
  have hαP' : ((bohr Γ (s₁ * r)).card : ℝ) / P.card ≤ Real.exp L :=
    inv_ratio_le hPc hBec hα0 hαP hLα
  have hXcard' : ((bohr (halfChars hG Γ) (s₃ * (s₂ * (s₁ * r)))).card : ℝ) ≤
      Real.exp (401 * L ^ 2) * X.card := by
    refine le_trans hXcard ?_
    rw [hβP, inv_div]
    have hXc : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
    exact mul_le_mul_of_nonneg_right (four_mul_pow_le hL (by positivity) hαP' hℓ) hXc.le
  have hVpres : IsBohrPresentation (halfChars hG Γ) (s₃ * (s₂ * (s₁ * r))) := by
    refine IsBohrPresentation.halfChars hG ⟨hΓ, mul_pos hs₃0 hrm0, ?_⟩
    have h1 : s₃ ≤ 1 := by linarith
    have h2 : s₂ * (s₁ * r) ≤ 1 := by
      have : cloc / (2 * (Γ.card : ℝ)) ≤ cloc / Γ.card :=
        div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
      have hs₂1 : s₂ ≤ 1 := by linarith
      have hs₁1 : s₁ ≤ 1 := by linarith
      have : s₁ * r ≤ 1 := by nlinarith
      nlinarith
    nlinarith
  obtain ⟨Γ', r', R, u, hC, hCreg, hr', hR, hdens, hrank, hrad⟩ :=
    increment_28 h6 hPA hPne hPB hVpres hreg₃ hXV hXne hXcard' hαP' henergy.le
  refine ⟨Γ', r', ((A.image (· + t)).image (· + u)) ∩ bohr Γ' r', t + u, R / 3, hC, hCreg,
    inter_subset_right, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_add_image_add]; exact inter_subset_left
  · have : (2 : ℝ)⁻¹ ^ 13 ≤ (2 : ℝ)⁻¹ ^ 10 / 3 := by norm_num
    linarith
  · refine le_trans ?_ hdens
    have hg : Real.exp (R / 3) ≤ Real.exp R * (1 - 4 * sig) := by
      have h := gain_after_loss hR
      have e4 : 1 - (2 : ℝ)⁻¹ ^ 11 = 1 - 4 * sig := by unfold sig; norm_num
      rw [e4] at h
      have h4s : 0 < 1 - 4 * sig := by have := sig_le; linarith
      calc Real.exp (R / 3) ≤ Real.exp (R + Real.log (1 - 4 * sig)) := Real.exp_le_exp.2 h
        _ = _ := by rw [Real.exp_add, Real.exp_log h4s]
    have h3 : Real.exp (R / 3) * ((A.card : ℝ) / (bohr Γ r).card) ≤
        Real.exp R * ((P.card : ℝ) / (bohr Γ (s₁ * r)).card) := by
      calc Real.exp (R / 3) * ((A.card : ℝ) / (bohr Γ r).card)
          ≤ Real.exp R * (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) :=
            mul_le_mul_of_nonneg_right hg hα0.le
        _ = Real.exp R * ((1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hαP (Real.exp_pos R).le
    exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
  · rw [hd₂] at hrank
    have e : 3 * K₆ * (R / 3 * L ^ (2 + 4 * τ)) = K₆ * (R * L ^ (2 + 4 * τ)) := by ring
    rw [e]; exact hrank
  · rw [hd₂] at hrad
    have hrV0 : 0 < s₃ * (s₂ * (s₁ * r)) := mul_pos hs₃0 hrm0
    have hr'0 : 0 < r' := hC.2.1
    have hsplit : Real.log (r / r') =
        Real.log (r / (s₃ * (s₂ * (s₁ * r)))) + Real.log (s₃ * (s₂ * (s₁ * r)) / r') := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [hsplit, log_div_three hr hs₁0 hs₂0 hs₃0]
    obtain ⟨f1, -⟩ := dilate_factors (s := s₁) hd1
    obtain ⟨-, g2⟩ := dilate_factors (s := s₂) hd1
    obtain ⟨k1, -⟩ := dilate_factors (s := s₃) hd1
    unfold radK
    exact radius_total (log_inv_dilate_le hd1 hL (f1 hs₁)) (log_inv_dilate_le hd1 hL (g2 hs₂))
      (log_inv_dilate_le hd1 hL (k1 hs₃)) hrad

end LeanProofs.E142.RepeatedSmoothing
