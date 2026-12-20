-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ProblemStatement.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.UnconditionalMain

/-!
# Literal problem statement

This module states Erdos Problem 469 without using the library definitions
`Nat.properDivisors` or `Finset.subsetSum` in the membership predicate. A
`Finset` records a finite collection of distinct natural numbers, so the
predicate below says directly that a positive integer is a sum of distinct
proper divisors.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- A positive integer represented as a finite sum of distinct proper
divisors, expressed directly through divisibility, strict inequality, and a
finite sum. -/
def ProblemSemiperfect (n : Nat) : Prop :=
  0 < n ∧
    ∃ divisors : Finset Nat,
      (∀ d ∈ divisors, d ∣ n ∧ d < n) ∧
        ∑ d ∈ divisors, d = n

/-- The membership predicate for the set in Erdos Problem 469. Its members
are semiperfect positive integers with no semiperfect proper divisor. -/
def ProblemMembership (n : Nat) : Prop :=
  ProblemSemiperfect n ∧
    ∀ d : Nat, d ∣ n → d < n → ¬ProblemSemiperfect d

/-- The direct finite-divisor formulation of semiperfectness agrees with the
compact subset-sum formulation used by the proof. -/
theorem problemSemiperfect_iff_semiperfect (n : Nat) :
    ProblemSemiperfect n ↔ Semiperfect n := by
  simp [ProblemSemiperfect, Semiperfect, Finset.mem_subsetSum_iff,
    Nat.mem_properDivisors, Finset.subset_iff]

/-- The literal problem membership predicate agrees with the proof's
primitive-semiperfect predicate. -/
theorem problemMembership_iff_primitiveSemiperfect (n : Nat) :
    ProblemMembership n ↔ PrimitiveSemiperfect n := by
  constructor
  · rintro ⟨hn, hminimal⟩
    refine ⟨(problemSemiperfect_iff_semiperfect n).mp hn, ?_⟩
    intro d hd hsemiperfect
    exact hminimal d (Nat.mem_properDivisors.mp hd).1
      (Nat.mem_properDivisors.mp hd).2
      ((problemSemiperfect_iff_semiperfect d).mpr hsemiperfect)
  · rintro ⟨hn, hminimal⟩
    refine ⟨(problemSemiperfect_iff_semiperfect n).mpr hn, ?_⟩
    intro d hdvd hdlt hd
    exact hminimal d (Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩)
      ((problemSemiperfect_iff_semiperfect d).mp hd)

/-- Reindexing equivalence between the literal problem set and the compact
subtype used by the proof. -/
def problemMembershipEquivPrimitive :
    {n : Nat // ProblemMembership n} ≃
      {n : Nat // PrimitiveSemiperfect n} :=
  Equiv.subtypeEquivRight problemMembership_iff_primitiveSemiperfect

/-- Erdos Problem 469 stated directly with finite sets of distinct proper
divisors: the reciprocal sum over `ProblemMembership` converges. -/
theorem erdos469_problem_statement :
    Summable (fun N : {n : Nat // ProblemMembership n} =>
      (N.1 : Real)⁻¹) := by
  simpa [problemMembershipEquivPrimitive, Function.comp_def] using
    (problemMembershipEquivPrimitive.summable_iff.mpr erdos469)

end

end LeanProofs.E469.Main
