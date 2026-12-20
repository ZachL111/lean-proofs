import LeanProofs.OCP.Erdos470IStructure.Statements
import LeanProofs.Common.OddWeird.Bits

/-!
# Sanity checks and non-vacuity witnesses for `erdos470-i/structure`

Lemma 2: `m = 315` (`s(315) = 309`, the paper's base) and `p = 11`.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open ArithmeticFunction LeanProofs.OddWeird

theorem properDivisors_315 :
    Nat.properDivisors 315 = [105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1].toFinset := by decide +kernel

theorem properSum_315 : properSum 315 = 309 := by decide +kernel

/-- `315` has the interval at `3` (the paper: "each has the interval at 3 by direct subset summation"). -/
theorem hasIntervalAt_315 : HasIntervalAt 3 315 := by
  unfold HasIntervalAt ppSums; rw [properDivisors_315, properSum_315]
  exact intervalIn_of_bits (by decide) (by decide +kernel)

theorem lemma_2_nonvacuity : ∃ m p : ℕ, 315 ≤ m ∧ Odd m ∧ m.minFac = 3 ∧ 96 * m ≤ 100 * properSum m ∧
    properSum m < m ∧ HasIntervalAt 3 m ∧ p.Prime ∧ ¬ p ∣ m ∧ 5 ≤ p ∧ p + 5 ≤ properSum m :=
  ⟨315, 11, le_rfl, by decide, by norm_num, by rw [properSum_315]; norm_num, by rw [properSum_315]; norm_num,
    hasIntervalAt_315, by norm_num, by norm_num, by norm_num, by rw [properSum_315]; norm_num⟩

/-- The two bases' excess data quoted in the paper: `σ(315) = 624 = 2·315 - 6`, `σ(1155) = 2304 = 2·1155 - 6`. -/
example : sigma 1 315 = 624 ∧ sigma 1 1155 = 2304 := by decide +kernel

/-- Lemma 3: the pair `p = 311`, `q = 313` on the base `315` is eligible (`k = 5`). -/
theorem lemma_3_nonvacuity : ∃ h p₀ k p q : ℕ, (h, p₀, k) ∈ Cases ∧ p.Prime ∧ q.Prime ∧ p₀ ≤ p ∧ p < q ∧
    Eligible h k p q :=
  ⟨315, 311, 5, 311, 313, by simp [Cases], by norm_num, by norm_num, le_rfl, by norm_num, by
    unfold Eligible; norm_num [Finset.prod_range_succ]⟩

/-- Lemma 3: the pair `p = 1531`, `q = 1543` on the base `1155` is not eligible (`k = 4`): the condition is not
empty. -/
example : ¬ Eligible 1155 4 1531 1543 := by unfold Eligible; norm_num [Finset.prod_range_succ]

end LeanProofs.OCP.Erdos470IStructure
