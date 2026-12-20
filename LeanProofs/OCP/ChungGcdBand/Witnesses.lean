import LeanProofs.OCP.ChungGcdBand.Corollary
import LeanProofs.OCP.ChungGcdBand.Main

/-! Non-vacuity witnesses for chung-gcd-band: the hypotheses of Theorems 3 and 4 can be met
(`s = 14` and `r = 6`, the two cases named by the paper). -/

namespace LeanProofs.OCP.ChungGcdBand

theorem theorem_3_nonvacuous :
    ∃ s : ℕ, 2 ≤ s ∧ s % 4 = 2 ∧ IsPrimePow (3 ^ s + 2) ∧ ¬ IsPrimePow (3 ^ s + 4) :=
  ⟨14, by norm_num, by norm_num,
    (show (3 : ℕ) ^ 14 + 2 = 4782971 by norm_num) ▸ prime_4782971.isPrimePow,
    (show (3 : ℕ) ^ 14 + 4 = 4782973 by norm_num) ▸ not_isPrimePow_near (by norm_num) (by norm_num)⟩

theorem theorem_4_nonvacuous :
    ∃ r : ℕ, 6 ≤ r ∧ r % 84 = 6 ∧
      ∃ m : ℕ, 3 ^ (r + 15) < m ∧ m ≤ 3 ^ (r + 15) + 3 ^ r + 3 ∧ IsPrimePow m :=
  ⟨6, le_rfl, by norm_num, 10460353873, by norm_num, by norm_num,
    prime_10460353873.isPrimePow⟩

end LeanProofs.OCP.ChungGcdBand
