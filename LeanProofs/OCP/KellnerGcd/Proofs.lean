import LeanProofs.OCP.KellnerGcd.Statements
import LeanProofs.OCP.KellnerGcd.Family
import LeanProofs.OCP.KellnerGcd.Witness284

/-! Proofs of the statements of `kellner-gcd` that the ported Lean reaches. -/

namespace LeanProofs.OCP.KellnerGcd

theorem powSum_eq_S (k m : ℕ) (hk : k ≠ 0) : powSum k m = KellnerScale.S k m := by
  rw [← KellnerFamily.positive_range k hk m]; rfl

/-- Theorem 5, both parts. -/
theorem theorem_5 : Theorem_5 := by
  refine ⟨fun n => ?_, fun r C => ?_⟩
  · obtain ⟨m, hm, h⟩ := KellnerFamily.divisible n
    refine ⟨m, hm, ?_⟩
    rw [powSum_eq_S _ _ (by omega), powSum_eq_S _ _ (by omega)]
    exact h
  · obtain ⟨k, m, h10, hC, he, hm, h⟩ := KellnerFamily.counterexamples r C
    exact ⟨k, m, he, h10, hC, hm, h⟩

end LeanProofs.OCP.KellnerGcd
