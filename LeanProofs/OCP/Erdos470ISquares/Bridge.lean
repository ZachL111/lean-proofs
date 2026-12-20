import LeanProofs.Common.Weird
import LeanProofs.OCP.Erdos470ISquares.PrimePowers

/-! Bridge between the ported `WeirdSquares` definitions and the shared ones in `LeanProofs/Common/Weird.lean`
(and Mathlib). Also used by `erdos470-i/carries`. -/

namespace LeanProofs.OCP.Erdos470ISquares

open ArithmeticFunction

theorem σ_eq (n : ℕ) : WeirdSquares.σ n = sigma 1 n := by
  rw [sigma_one_apply]; rfl

theorem rep_iff (n t : ℕ) : WeirdSquares.Rep n t ↔ t ∈ LeanProofs.subsetSums n := Iff.rfl

theorem allRep_iff (n t : ℕ) : WeirdSquares.AllRep n t ↔ t ∈ LeanProofs.divisorSubsetSums n := Iff.rfl

theorem weird_iff (n : ℕ) : WeirdSquares.Weird n ↔ n.Weird := by
  rw [LeanProofs.weird_iff, WeirdSquares.Weird, σ_eq, rep_iff, LeanProofs.excess]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> omega

theorem primitive_iff (n : ℕ) : WeirdSquares.Primitive n ↔ LeanProofs.PrimitiveWeird n := by
  simp only [WeirdSquares.Primitive, LeanProofs.PrimitiveWeird, weird_iff]

theorem sigma_eq_iff_excess (n e : ℕ) : WeirdSquares.σ n = 2 * n + e ↔ LeanProofs.excess n = e := by
  rw [σ_eq, LeanProofs.excess]; omega

end LeanProofs.OCP.Erdos470ISquares
