import LeanProofs.Common.LCTilt
import LeanProofs.Common.BohrBasic

/-!
# The local contraction claim, Step 4: the densities of the tilted experiment (RP lines 596-603)

For a history `T` of length `i` with `e^{-X_i} > 0`, `qf i T` is the normalised product-tilted density on `A`
(the text's `q_{fi}`, line 597): `qf(v) = 1_A(v) ∏_k φ(v+T_k) / (b_A e^{-X_i})`. Then

* `qf` is a density supported on `A` with `qf(v)/|G| ≤ e^{X_i}/|A|` (`isDensity_qf`, `qf_support`, `qf_le`);
* `lamf i T y = 𝔼_{v ∼ qf} φ(v + y)` (`lamf_eq`), i.e. with `φ = βf e^{-a}`,
  `e^{-(X_{i+1} - X_i)} = βe^{-a} (f * q̌f)(y)` (the text's `(f * q̌_{fi})(T_{i+1}) = 𝔼_{v ∼ q_{fi}} f(v + T_{i+1})`);
* `refl q (x) = q(-x)` is again a density, supported on `A` when `A` is symmetric (`isDensity_refl`,
  `conv_refl`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis.LC

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The reflection `q̌(x) = q(-x)`. -/
def refl (q : G → ℝ) : G → ℝ := fun x => q (-x)

theorem isDensity_refl {q : G → ℝ} (hq : IsDensity q) : IsDensity (refl q) :=
  ⟨fun x => hq.1 _, by rw [← hq.2]; exact Fintype.expect_equiv (Equiv.neg G) _ _ fun x => rfl⟩

/-- `(f * q̌)(y) = 𝔼_v q(v) f(v + y)`. -/
theorem conv_refl (f q : G → ℝ) (y : G) : conv f (refl q) y = 𝔼 v, q v * f (v + y) := by
  unfold conv refl
  refine Fintype.expect_equiv (Equiv.subRight y) _ _ fun z => ?_
  simp only [Equiv.subRight_apply]
  rw [show -(y - z) = z - y by abel, sub_add_cancel, mul_comm]

namespace Tilt

variable {τ : Tilt G}

open scoped Classical

/-- The product-tilted density on `A` after the history `T` (line 597). -/
noncomputable def qf (τ : Tilt G) (i : ℕ) (T : Fin i → G) : G → ℝ :=
  fun v => (if v ∈ τ.A then ∏ k, τ.φ (v + T k) else 0) / (beta τ.A * τ.Ff i T)

theorem expect_indicator_mul (A : Finset G) (F : G → ℝ) :
    𝔼 v, (if v ∈ A then F v else 0) = beta A * 𝔼 v ∈ A, F v := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.card_univ]
  have : Finset.univ.filter (fun v => v ∈ A) = A := by ext; simp
  rw [this]
  unfold beta
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA; simp
  · have : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    field_simp

theorem qf_nonneg (h : τ.Good) (i : ℕ) (T : Fin i → G) (hF : 0 < τ.Ff i T) (v : G) : 0 ≤ τ.qf i T v := by
  unfold qf
  apply div_nonneg _ (mul_nonneg (beta_nonneg _) hF.le)
  split_ifs
  · exact Finset.prod_nonneg fun k _ => h.φ_nonneg _
  · exact le_rfl

theorem isDensity_qf (h : τ.Good) (i : ℕ) (T : Fin i → G) (hF : 0 < τ.Ff i T) : IsDensity (τ.qf i T) := by
  refine ⟨qf_nonneg h i T hF, ?_⟩
  unfold qf
  rw [← Finset.expect_div, expect_indicator_mul]
  have hb := beta_pos h.A_ne
  unfold Ff at hF ⊢
  field_simp

theorem qf_support {i : ℕ} {T : Fin i → G} {v : G} (hv : τ.qf i T v ≠ 0) : v ∈ τ.A := by
  by_contra hA
  apply hv
  unfold qf; rw [if_neg hA, zero_div]

/-- `qf(v)/|G| ≤ e^{X_i}/|A|` (the budget `X_i` of line 598). -/
theorem qf_le (h : τ.Good) (i : ℕ) (T : Fin i → G) (hF : 0 < τ.Ff i T) (v : G) :
    τ.qf i T v / (Fintype.card G : ℝ) ≤ Real.exp (τ.X i T) / (τ.A.card : ℝ) := by
  have hb := beta_pos h.A_ne
  have hc := card_pos_real (G := G)
  have hA : (0:ℝ) < τ.A.card := by exact_mod_cast h.A_ne.card_pos
  have hexp : Real.exp (τ.X i T) = (τ.Ff i T)⁻¹ := by
    unfold X; rw [Real.exp_neg, Real.exp_log hF]
  rw [hexp]
  have hprod : (if v ∈ τ.A then ∏ k, τ.φ (v + T k) else 0) ≤ 1 := by
    split_ifs
    · exact Finset.prod_le_one (fun k _ => h.φ_nonneg _) (fun k _ => h.φ_le _)
    · exact zero_le_one
  unfold qf beta
  rw [div_div, div_le_div_iff₀ (by positivity) hA]
  have e : (τ.A.card : ℝ) / (Fintype.card G) * τ.Ff i T * (Fintype.card G) = τ.A.card * τ.Ff i T := by
    field_simp
  rw [e]
  calc (if v ∈ τ.A then ∏ k, τ.φ (v + T k) else 0) * (τ.A.card : ℝ)
      ≤ 1 * τ.A.card := mul_le_mul_of_nonneg_right hprod hA.le
    _ = (τ.Ff i T)⁻¹ * (τ.A.card * τ.Ff i T) := by field_simp

/-- `e^{-(X_{i+1} - X_i)}(y) = 𝔼_{v ∼ qf} φ(v + y)`. -/
theorem lamf_eq (h : τ.Good) (i : ℕ) (T : Fin i → G) (hF : 0 < τ.Ff i T) (y : G) :
    τ.lamf i T y = 𝔼 v, τ.qf i T v * τ.φ (v + y) := by
  have hb := beta_pos h.A_ne
  unfold lamf qf
  have e1 : ∀ v, (if v ∈ τ.A then ∏ k, τ.φ (v + T k) else 0) / (beta τ.A * τ.Ff i T) * τ.φ (v + y) =
      (if v ∈ τ.A then τ.φ (v + y) * ∏ k, τ.φ (v + T k) else 0) / (beta τ.A * τ.Ff i T) := by
    intro v; split_ifs <;> ring
  simp_rw [e1]
  rw [← Finset.expect_div, expect_indicator_mul]
  unfold Ff
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  field_simp

end Tilt

end LeanProofs.FinAnalysis.LC
