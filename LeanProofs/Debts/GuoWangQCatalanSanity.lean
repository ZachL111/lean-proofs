import LeanProofs.Debts.GuoWangQCatalan

/-!
# Sanity checks for `LeanProofs.Debts.GuoWangQCatalan`

`[2 brack 1] = 1 + q`, `B_{1,1}(q) = 1`, and at `n = 1, r = 0, s = 1, j = 0` (which satisfy the hypotheses) the
expression equals `q⁻¹`, a Laurent polynomial: the debt's conclusion holds there, so it is not refuted by the
smallest case, and the definitions compute as in the source.
-/

namespace LeanProofs.Debts.GuoWangQCatalan
open Polynomial

theorem q_eq : q = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := by
  simp [q, RatFunc.algebraMap_X]

theorem q_ne_zero : q ≠ 0 := by
  rw [q_eq]; exact (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr X_ne_zero

theorem one_sub_q_pow_ne_zero (i : ℕ) : (1 : RatFunc ℚ) - q ^ (i + 1) ≠ 0 := by
  rw [q_eq, ← map_pow, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  refine (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr ?_
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

theorem qPoch_ne_zero (n : ℕ) : qPoch n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => one_sub_q_pow_ne_zero i

theorem qbinom_two_one : qbinom 2 1 = 1 + q := by
  have h1 : (1 : RatFunc ℚ) - q ≠ 0 := by simpa using one_sub_q_pow_ne_zero 0
  simp only [qbinom, qPoch, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num
  rw [div_eq_iff (mul_ne_zero h1 h1)]
  ring

theorem B_one_one : B 1 1 = 1 := by
  have h := qPoch_ne_zero 2
  simp only [B, qint, qbinom, Finset.sum_range_one, pow_zero, div_one, one_mul]
  norm_num
  simp only [qPoch, Finset.prod_range_zero, one_mul] at h ⊢
  exact div_self h

theorem expr_1_0_1_0 : expr 1 0 1 0 = q⁻¹ := by
  have h1 := one_sub_q_pow_ne_zero 0
  have hq : (1 : RatFunc ℚ) + q ≠ 0 := by
    intro h; apply one_sub_q_pow_ne_zero 1
    have : (1 : RatFunc ℚ) - q ^ 2 = (1 - q) * (1 + q) := by ring
    simp [this, h]
  simp only [expr, Finset.Icc_self, Finset.sum_singleton, B_one_one]
  norm_num
  rw [qbinom_two_one]
  field_simp

theorem isIntLaurent_1_0_1_0 : IsIntLaurent (expr 1 0 1 0) := by
  refine ⟨1, 1, ?_⟩
  rw [expr_1_0_1_0, pow_one, mul_inv_cancel₀ q_ne_zero]
  simp

end LeanProofs.Debts.GuoWangQCatalan
