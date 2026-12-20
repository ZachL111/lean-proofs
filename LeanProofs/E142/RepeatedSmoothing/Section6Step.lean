import LeanProofs.E142.RepeatedSmoothing.Section6StepDefs
import LeanProofs.E142.RepeatedSmoothing.Section6Branch
import LeanProofs.E142.RepeatedSmoothing.Section6Increment

/-!
# repeated-smoothing, Section 6: one step of the density increment (lines 867-964)

`section6_step`: assuming Proposition 6, for every `τ ∈ (0, 1/10)` there are `L₀`, `K`, `K'` such that for
every `L ≥ L₀`, every group of odd order, every regular Bohr set `B = V(Γ, r)` and every nonempty `A ⊆ B` with
`L ≥ 3 + log(2/α)`, either the count (26) holds (`StepCount`) or the increment (28) holds (`StepIncrement`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The radius constant of (28) in terms of Proposition 6's `K'`. -/
noncomputable def radK (K₆' : ℝ) : ℝ := K₆' + 3 * (Real.log (4 / cloc) + 1)

theorem log_four_div_cloc_nonneg : 0 ≤ Real.log (4 / cloc) :=
  Real.log_nonneg (by rw [le_div_iff₀ cloc_pos]; have := cloc_le; linarith)

theorem log_one_add_two_sig : (2 : ℝ)⁻¹ ^ 13 ≤ Real.log (1 + 2 * sig) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + 2 * sig) (by have := sig_pos; linarith)
  have e : 1 - (1 + 2 * sig)⁻¹ = 2 * sig / (1 + 2 * sig) := by
    have : (1 + 2 * sig) ≠ 0 := by have := sig_pos; linarith
    field_simp; ring
  rw [e] at h
  refine le_trans ?_ h
  unfold sig; norm_num

/-- The elementary gain (line 875): a translate of `A` of relative density at least `(1+2σ)α` on a regular
dilate `V(Γ, s r)` with `log(1/s) ≤ 2(log(4/c)+1) log L log(2dL)` gives the increment with unchanged rank. -/
theorem step_elementary {K₆ K₆' τ L : ℝ} (hK : 0 ≤ K₆) (hK' : 0 ≤ K₆') (hL : 3 ≤ L)
    {Γ : Finset (AddChar G ℂ)} (hΓ : Γ.Nonempty) {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s)
    (hs1 : s ≤ 1) (hreg : IsRegular Γ (s * r))
    (hlog : Real.log (1 / s) ≤ 2 * (Real.log (4 / cloc) + 1) * (Real.log L * Real.log (2 * Γ.card * L)))
    {A : Finset G} {t : G}
    (hgain : (1 + 2 * sig) * ((A.card : ℝ) / (bohr Γ r).card) * (bohr Γ (s * r)).card ≤
      ((A.image (· + t)) ∩ bohr Γ (s * r)).card) :
    StepIncrement (3 * K₆) (radK K₆') τ L Γ r A := by
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hΓ.card_pos
  have hlogL : 1 ≤ Real.log L := le_trans one_le_log_three (Real.log_le_log (by norm_num) hL)
  have hlog2 : 0 ≤ Real.log (2 * Γ.card * L) := Real.log_nonneg (by nlinarith)
  refine ⟨Γ, s * r, (A.image (· + t)) ∩ bohr Γ (s * r), t, Real.log (1 + 2 * sig),
    ⟨hΓ, mul_pos hs hr, by nlinarith⟩, hreg, inter_subset_right, inter_subset_left,
    log_one_add_two_sig, ?_, ?_, ?_⟩
  · rw [Real.exp_log (by have := sig_pos; linarith)]; exact hgain
  · have : 0 ≤ 3 * K₆ * (Real.log (1 + 2 * sig) * L ^ (2 + 4 * τ)) :=
      mul_nonneg (by linarith) (mul_nonneg (le_trans (by norm_num) log_one_add_two_sig)
        (Real.rpow_nonneg (by linarith) _))
    linarith
  · have e : r / (s * r) = 1 / s := by field_simp
    rw [e]
    refine le_trans hlog ?_
    unfold radK
    have h0 : 0 ≤ Real.log L * Real.log (2 * Γ.card * L) := mul_nonneg (by linarith) hlog2
    have := log_four_div_cloc_nonneg
    nlinarith

theorem log_div_three {r s₁ s₂ s₃ : ℝ} (hr : 0 < r) (h1 : 0 < s₁) (h2 : 0 < s₂) (h3 : 0 < s₃) :
    Real.log (r / (s₃ * (s₂ * (s₁ * r)))) = Real.log (1 / s₁) + Real.log (1 / s₂) + Real.log (1 / s₃) := by
  have e : r / (s₃ * (s₂ * (s₁ * r))) = (1 / s₁) * (1 / s₂) * (1 / s₃) := by field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]

/-! ### Arithmetic used in the common-translate case -/

theorem exp_three_sub_le_half {α L : ℝ} (hα : 0 < α) (h : 3 + Real.log (2 / α) ≤ L) :
    Real.exp (3 - L) ≤ α / 2 := by
  have h1 := two_div_le_exp hα h
  have h2 : Real.exp (3 - L) = 1 / Real.exp (L - 3) := by
    rw [one_div, ← Real.exp_neg]; ring_nf
  rw [h2]
  calc 1 / Real.exp (L - 3) ≤ 1 / (2 / α) := one_div_le_one_div_of_le (by positivity) h1
    _ = α / 2 := by field_simp

theorem half_le_one_sub_four_sig_mul {α : ℝ} (hα : 0 ≤ α) : α / 2 ≤ (1 - 4 * sig) * α := by
  have := sig_le; nlinarith

theorem gamma_ge_pow {α L γ : ℝ} {p : ℕ} (hα : 0 < α) (h : 3 + Real.log (2 / α) ≤ L)
    (hp : (2 / 3 : ℝ) ^ p ≤ Real.exp (-L)) (hγ : (1 - 4 * sig) * α ≤ γ) : (2 / 3 : ℝ) ^ p ≤ γ := by
  have h1 := exp_three_sub_le_half hα h
  have h2 : Real.exp (-L) ≤ Real.exp (3 - L) := Real.exp_le_exp.2 (by linarith)
  have h3 := half_le_one_sub_four_sig_mul hα.le
  linarith

theorem inv_ratio_le {a b α L : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (h : (1 - 4 * sig) * α ≤ a / b) (hL : 3 + Real.log (2 / α) ≤ L) : b / a ≤ Real.exp L := by
  have h1 := two_div_le_exp hα hL
  have h3 := half_le_one_sub_four_sig_mul hα.le
  have h4 : α / 2 ≤ a / b := h3.trans h
  have h5 : b / a ≤ 2 / α := by
    rw [div_le_div_iff₀ ha hα]
    rw [div_le_div_iff₀ (by norm_num) hb] at h4
    linarith
  exact h5.trans (h1.trans (Real.exp_le_exp.2 (by linarith)))

theorem four_mul_pow_le {L x : ℝ} {ℓ : ℕ} (hL : 3 ≤ L) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp L)
    (hℓ : (ℓ : ℝ) ≤ 400 * L) : 4 * x ^ ℓ ≤ Real.exp (401 * L ^ 2) := by
  have h1 : x ^ ℓ ≤ Real.exp (400 * L ^ 2) := by
    calc x ^ ℓ ≤ Real.exp L ^ ℓ := pow_le_pow_left₀ hx0 hx ℓ
      _ = Real.exp (ℓ * L) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (400 * L ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : (4 : ℝ) ≤ Real.exp (L ^ 2) := by
    have := Real.add_one_le_exp (L ^ 2); nlinarith
  calc 4 * x ^ ℓ ≤ Real.exp (L ^ 2) * Real.exp (400 * L ^ 2) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = Real.exp (401 * L ^ 2) := by rw [← Real.exp_add]; ring_nf

theorem cloc_div_le {d : ℝ} (hd : 1 ≤ d) : cloc / d ≤ 1 / 200 := by
  have := cloc_le
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- The three dilation factors are at least `c_loc/(4d)`. -/
theorem dilate_factors {d s : ℝ} (hd : 1 ≤ d) :
    (cloc / d / 2 ≤ s → cloc / (4 * d) ≤ s) ∧ (cloc / (2 * d) / 2 ≤ s → cloc / (4 * d) ≤ s) := by
  have hc := cloc_pos
  have e1 : cloc / (2 * d) / 2 = cloc / (4 * d) := by field_simp; ring
  have e2 : cloc / (4 * d) ≤ cloc / d / 2 := by
    rw [div_div]; exact div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
  exact ⟨fun h => e2.trans h, fun h => by rw [e1] at h; exact h⟩

/-- The count branch (lines 885-898). -/
theorem step_count_branch (hG : Odd (Fintype.card G)) {Γ : Finset (AddChar G ℂ)} (hΓ : Γ.Nonempty)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {A : Finset G} (hAne : A.Nonempty)
    {s₁ s₂ : ℝ} (hs₁ : cloc / Γ.card / 2 ≤ s₁) (hs₁' : s₁ ≤ cloc / Γ.card)
    (hs₂ : cloc / (2 * Γ.card) / 2 ≤ s₂) (hs₂' : s₂ ≤ cloc / (2 * Γ.card)) {t : G}
    (hαP : (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) ≤
      (((A.image (· + t)) ∩ bohr Γ (s₁ * r)).card : ℝ) / (bohr Γ (s₁ * r)).card)
    (hγ : (1 - 4 * sig) * ((A.card : ℝ) / (bohr Γ r).card) ≤
      (((A.image (· + t)) ∩ bohr Γ (s₂ * (s₁ * r))).card : ℝ) / (bohr Γ (s₂ * (s₁ * r))).card)
    (hPne : ((A.image (· + t)) ∩ bohr Γ (s₁ * r)).Nonempty)
    (hQne : ((A.image (· + t)) ∩ bohr Γ (s₂ * (s₁ * r))).Nonempty)
    (htest : 1 / 2 ≤ beta (bohr Γ (s₁ * r)) * 𝔼 x, conv (mu ((A.image (· + t)) ∩ bohr Γ (s₁ * r)))
      (mu ((A.image (· + t)) ∩ bohr Γ (s₁ * r))) x *
        mu (((A.image (· + t)) ∩ bohr Γ (s₂ * (s₁ * r))).image (2 • ·)) x) :
    StepCount Γ r A := by
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hΓ.card_pos
  have hc := cloc_pos
  have hcd := cloc_div_le hd1
  have hs₁0 : 0 < s₁ := lt_of_lt_of_le (by positivity) hs₁
  have hs₂0 : 0 < s₂ := lt_of_lt_of_le (by positivity) hs₂
  have hBc : (0 : ℝ) < (bohr Γ r).card := by exact_mod_cast card_bohr_pos' Γ hr.le
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hα0 : 0 < (A.card : ℝ) / (bohr Γ r).card := div_pos hAc hBc
  have hcount := count_26 inter_subset_left inter_subset_left hPne hQne
    (bohr_nonempty Γ (mul_pos hs₁0 hr).le) (bohr_nonempty Γ (mul_pos hs₂0 (mul_pos hs₁0 hr)).le) htest
  rw [card_image_two_nsmul hG, threeAPCount_image_add] at hcount
  have hlow := count_26_lower hα0.le hαP hγ
  obtain ⟨f1, f2⟩ := dilate_factors (s := s₁) hd1
  obtain ⟨g1, g2⟩ := dilate_factors (s := s₂) hd1
  have hs₁c := f1 hs₁
  have hs₂c := g2 hs₂
  have hq0 : 0 ≤ cloc / (4 * (Γ.card : ℝ)) := by positivity
  have hq1 : cloc / (4 * (Γ.card : ℝ)) ≤ 1 := by
    have : cloc / (4 * (Γ.card : ℝ)) ≤ cloc / Γ.card :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
    linarith
  have hsq : (cloc / (4 * (Γ.card : ℝ))) ^ 2 ≤ cloc / (4 * Γ.card) := by nlinarith
  have hs₁1 : s₁ ≤ 1 := by linarith
  have hs₂1 : s₂ ≤ 1 := by
    have : cloc / (2 * (Γ.card : ℝ)) ≤ cloc / Γ.card :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
    linarith
  refine ⟨s₁ * r, s₂ * (s₁ * r), ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (hsq.trans hs₁c) hr.le
  · nlinarith
  · have : (cloc / (4 * (Γ.card : ℝ))) ^ 2 ≤ s₂ * s₁ := by
      rw [sq]; exact mul_le_mul hs₂c hs₁c hq0 hs₂0.le
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this hr.le
  · have : s₂ * s₁ ≤ 1 := by nlinarith
    rw [← mul_assoc]; nlinarith
  · refine le_trans ?_ hcount
    have h0 : 0 ≤ ((bohr Γ (s₁ * r)).card : ℝ) * (bohr Γ (s₂ * (s₁ * r))).card := by positivity
    have := mul_le_mul_of_nonneg_right hlow h0
    calc ((A.card : ℝ) / (bohr Γ r).card) ^ 3 * (bohr Γ (s₁ * r)).card * (bohr Γ (s₂ * (s₁ * r))).card / 4
        = ((A.card : ℝ) / (bohr Γ r).card) ^ 3 / 4 *
            (((bohr Γ (s₁ * r)).card : ℝ) * (bohr Γ (s₂ * (s₁ * r))).card) := by ring
      _ ≤ _ := this
      _ = _ := by ring

theorem radius_total {l1 l2 l3 l4 W Y K' : ℝ} (h1 : l1 ≤ W * Y) (h2 : l2 ≤ W * Y) (h3 : l3 ≤ W * Y)
    (h4 : l4 ≤ K' * Y) : l1 + l2 + l3 + l4 ≤ (K' + 3 * W) * Y := by
  have : (K' + 3 * W) * Y = K' * Y + W * Y + W * Y + W * Y := by ring
  rw [this]; linarith

end LeanProofs.E142.RepeatedSmoothing
