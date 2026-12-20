import LeanProofs.E142.RepeatedSmoothing.Prop6Hyp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# repeated-smoothing, Proposition 6: what "sufficiently large" means, proved

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 663-713 and 845-862. The elementary
facts behind the fields of `P6Hyp` that say "`B₀` sufficiently large" and "`L` sufficiently large":

* `p6_w_threshold`: `K' log(2 + b) ≤ s₀ b/100` for all `b ≥ B₀`, once `B₀ ≥ 1`, `B₀ ≥ (200K')⁴` and
  `B₀ ≥ s₀⁻⁴` (the first threshold depends on `η₀` only, the second on `s₀` only);
* `p6_six`: `C L^{2+τ} ≤ L⁴` once `L ≥ max(1, C)`;
* `p6_steps_large`: `A log L + c ≤ L log 2` for all large `L`;
* `p6_eta`: `η₀ = (1 - e^{-δ0/2})/2` has `0 < η₀ < 1/100` and `2|log(1 - 2η₀)| = δ0` for `0 < δ0 ≤ 1/512`;
* `p6_vstar`: `0 < log(1 + 2⁻⁷) ≤ 2⁻⁷`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

theorem p6_log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have h1 := Real.log_le_sub_one_of_pos hy
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.mul_self_sqrt hx0.le]
    rw [Real.log_mul hy.ne' hy.ne']; ring
  linarith

theorem p6_log_two_add_le {b : ℝ} (hb : 1 ≤ b) : Real.log (2 + b) ≤ 2 * Real.sqrt b := by
  have h1 : Real.log (2 + b) ≤ Real.log (3 * b) := Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have h2 := p6_log_le_two_sqrt hb
  linarith

theorem p6_w_threshold {K' s0 B0 : ℝ} (hK' : 0 ≤ K') (hs0 : 0 < s0) (hB1 : 1 ≤ B0)
    (hBK : (200 * K') ^ 4 ≤ B0) (hBs : s0⁻¹ ^ 4 ≤ B0) :
    ∀ b, B0 ≤ b → K' * Real.log (2 + b) ≤ s0 * b / 100 := by
  intro b hb
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 ≤ b := by linarith
  set y : ℝ := Real.sqrt b with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg b
  have hyy : y * y = b := Real.mul_self_sqrt hb0
  have hX0 : 0 ≤ 200 * K' := by positivity
  have hY0 : 0 ≤ s0⁻¹ := by positivity
  -- `y ≥ 200 K'/s₀`
  have hy4 : (200 * K' * s0⁻¹) ^ 4 ≤ y ^ 4 := by
    have e1 : y ^ 4 = b * b := by rw [← hyy]; ring
    have e2 : (200 * K' * s0⁻¹) ^ 4 = (200 * K') ^ 4 * s0⁻¹ ^ 4 := by ring
    rw [e1, e2]
    exact mul_le_mul (hBK.trans hb) (hBs.trans hb) (by positivity) hb0
  have hyge : 200 * K' * s0⁻¹ ≤ y :=
    (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 hy4
  have h1 : 200 * K' ≤ s0 * y := by
    have := mul_le_mul_of_nonneg_left hyge hs0.le
    have e : s0 * (200 * K' * s0⁻¹) = 200 * K' := by field_simp
    linarith
  have h2 := p6_log_two_add_le hb1
  have h3 : K' * Real.log (2 + b) ≤ K' * (2 * y) := mul_le_mul_of_nonneg_left h2 hK'
  have h4 : 200 * K' * y ≤ s0 * y * y := mul_le_mul_of_nonneg_right h1 hy0
  have h5 : s0 * y * y = s0 * b := by rw [mul_assoc, hyy]
  linarith

theorem p6_six {C τ L : ℝ} (hτ1 : τ ≤ 1) (hL1 : 1 ≤ L) (hC : C ≤ L) :
    C * L ^ (2 + τ) ≤ L ^ 4 := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (2 + τ) ≤ L ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h2 : L ^ (3 : ℝ) = L ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2] at h1
  have h3 : 0 ≤ L ^ (2 + τ) := Real.rpow_nonneg hL0.le _
  calc C * L ^ (2 + τ) ≤ L * L ^ (2 + τ) := mul_le_mul_of_nonneg_right hC h3
    _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left h1 hL0.le
    _ = L ^ 4 := by ring

theorem p6_steps_large (A c : ℝ) (hA : 0 ≤ A) :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L, L₁ ≤ L → A * Real.log L + c ≤ L * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T : ℝ := max 1 ((2 * A + |c|) / Real.log 2) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨T ^ 2, by nlinarith, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := by nlinarith
  set y : ℝ := Real.sqrt L with hy
  have hyy : y * y = L := Real.mul_self_sqrt (by linarith)
  have hyT : T ≤ y := Real.le_sqrt_of_sq_le hL
  have hy1 : 1 ≤ y := hT1.trans hyT
  have h1 := p6_log_le_two_sqrt hL1
  have h2 : (2 * A + |c|) ≤ y * Real.log 2 := by
    have : (2 * A + |c|) / Real.log 2 ≤ y := (le_max_right _ _).trans hyT
    rwa [div_le_iff₀ hl2] at this
  have h3 : A * Real.log L ≤ A * (2 * (y - 1)) := mul_le_mul_of_nonneg_left h1 hA
  have h4 : (2 * A + |c|) * y ≤ y * Real.log 2 * y := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h5 : y * Real.log 2 * y = L * Real.log 2 := by rw [← hyy]; ring
  have h6 : |c| ≤ |c| * y := le_mul_of_one_le_right (abs_nonneg c) hy1
  have h7 := le_abs_self c
  nlinarith

/-- `η₀` as a function of `δ0 = 2|log(1 - 2η₀)|`. -/
noncomputable def p6Eta (δ : ℝ) : ℝ := (1 - Real.exp (-(δ / 2))) / 2

theorem p6_eta {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 512) :
    0 < p6Eta δ ∧ p6Eta δ < 1 / 100 ∧ 1 - 2 * p6Eta δ = Real.exp (-(δ / 2)) := by
  unfold p6Eta
  have h1 : Real.exp (-(δ / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 := Real.add_one_le_exp (-(δ / 2))
  refine ⟨by linarith, by linarith, by ring⟩

theorem p6_vstar : 0 < Real.log (1 + (2 : ℝ)⁻¹ ^ 7) ∧ Real.log (1 + (2 : ℝ)⁻¹ ^ 7) ≤ (2 : ℝ)⁻¹ ^ 7 := by
  constructor
  · exact Real.log_pos (by norm_num)
  · have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + (2 : ℝ)⁻¹ ^ 7)
    linarith

/-- `Eq9At` only gets weaker when the constant of `v ≤ b + O(1)` grows. -/
theorem Eq9At.mono {G : Type} [AddCommGroup G] [Fintype G] {η₀ K K₂ K' B₀ : ℝ}
    (h : Eq9At G η₀ K K' B₀) (hK : K ≤ K₂) : Eq9At G η₀ K₂ K' B₀ := by
  intro β a v f q hβ hf hfa hq hv hv0 hyp
  obtain ⟨b, Sh, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h β a v f q hβ hf hfa hq hv hv0 hyp
  exact ⟨b, Sh, h1, h2, h3, h4, h5, h6, by linarith, h8⟩

end LeanProofs.E142.RepeatedSmoothing
