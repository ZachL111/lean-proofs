import LeanProofs.OCP.ChenWangBoolean.Basic

/-! Copied from open-conjectures-public problems/chen-wang-boolean/lean/Boolean/Count.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Arithmetic of the negative-set count. -/

namespace LeanProofs.OCP.ChenWangBoolean

lemma subset_count (m : ℕ) (hm : 0 < m) :
    (m : ℤ) * (m - 1 : ℤ) + 1 ≤ 2 ^ m - (1 : ℤ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm' : 0 < m
    · have h := ih hm'
      have key : 0 ≤ ((m : ℤ) - 1) * (m - 2 : ℤ) := by
        by_cases ht : m = 1
        · simp [ht]
        · exact mul_nonneg (by omega) (by omega)
      push_cast
      rw [pow_succ]
      nlinarith only [h, key]
    · have : m = 0 := by omega
      subst m
      norm_num

lemma enough {m p H : ℤ} (hm : 1 ≤ m) (hH : 1 ≤ H)
    (h : H ≤ m + p - 1) :
    m * H ≤ m * (m - 1) + 1 + p * min (H - 1) m := by
  rcases le_total m (H - 1) with h₁ | h₁
  · rw [min_eq_right h₁]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ m by omega)]
  rw [min_eq_left h₁]
  rcases le_total m p with h₂ | h₂
  · have ht : m ≤ m * (m - 1) + 1 := by nlinarith [sq_nonneg (m - 1)]
    nlinarith only [ht, mul_le_mul_of_nonneg_right h₂ (show 0 ≤ H - 1 by omega)]
  · nlinarith only [sq_nonneg (p - 1),
      mul_le_mul_of_nonneg_left h (show 0 ≤ m - p by omega)]

end LeanProofs.OCP.ChenWangBoolean
