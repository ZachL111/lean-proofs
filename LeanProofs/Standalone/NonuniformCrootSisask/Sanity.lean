import LeanProofs.Standalone.NonuniformCrootSisask.Sharpness
import Mathlib.Data.ZMod.Defs

/-!
# Sanity lemmas for the definitions of nonuniform-croot-sisask, and the non-vacuity witness of Theorem 5
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

/-- `h₂(0) = 0`, `h₂(1) = 0`, `h₂(1/2) = 1` (bits). -/
theorem h2_zero : h2 0 = 0 := by simp [h2]
theorem h2_one : h2 1 = 0 := by simp [h2]
theorem h2_half : h2 (1 / 2) = 1 := by
  unfold h2
  have : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  norm_num [this]

section
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The Fourier transform at the trivial character is the total sum. -/
theorem fourier_zero (f : G → ℝ) : fourier f 0 = ((∑ x, f x : ℝ) : ℂ) := by
  simp [fourier]

/-- The uniform distribution is a probability distribution with deficiency `0`. -/
theorem uniform_isProbDist : IsProbDist (fun _ : G => 1 / (Fintype.card G : ℝ)) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem deficiency_uniform : deficiency (fun _ : G => 1 / (Fintype.card G : ℝ)) = 0 := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  unfold deficiency
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [mul_one_div_cancel hN, Real.logb_one, mul_zero]

/-- `Q_1 = δ₀`: the point mass, with deficiency `log₂ N`. -/
theorem Qeps_one [DecidableEq G] (x : G) : Qeps (G := G) 1 x = if x = 0 then 1 else 0 := by
  simp [Qeps]

end

/-- Non-vacuity of Theorem 5: its hypotheses hold for `G = ZMod 2`, `A = {0}`, `h = 1_{0}`, `ε = 1`. -/
theorem theorem_5_hypotheses_satisfiable :
    ∃ (A : Finset (ZMod 2)) (h : ZMod 2 → ℝ) (ε : ℝ),
      2 ≤ Fintype.card (ZMod 2) ∧ A.Nonempty ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, x ∉ A → h x = 0) ∧
      ∑ x, h x ^ 2 = 1 ∧ 0 < ε ∧ ε ≤ 1 := by
  refine ⟨{0}, fun x => if x = 0 then 1 else 0, 1, by simp, by simp, fun x => by dsimp only; split_ifs <;> norm_num,
    fun x hx => by simp at hx; simp [hx], ?_, by norm_num, le_rfl⟩
  simp

end LeanProofs.Standalone.NonuniformCrootSisask
