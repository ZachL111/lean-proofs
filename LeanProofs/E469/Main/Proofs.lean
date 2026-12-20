import LeanProofs.E469.Main.Statements
import LeanProofs.E469.Main.ProblemStatement

/-! Proofs of the statements in `Statements.lean` from the ported formalization (ZachL111/erdos469-preprint at
commit 7cbf74e). -/

namespace LeanProofs.E469.Main

/-- The statement's `IsSemiperfect` is the original's `ProblemSemiperfect` (the two are written the same way). -/
theorem isSemiperfect_iff_problemSemiperfect (n : ℕ) : IsSemiperfect n ↔ ProblemSemiperfect n := Iff.rfl

/-- The statement's `IsPrimitiveSemiperfect` is the original's `ProblemMembership`. -/
theorem isPrimitiveSemiperfect_iff_problemMembership (n : ℕ) :
    IsPrimitiveSemiperfect n ↔ ProblemMembership n := Iff.rfl

/-- The main theorem, from the original endpoint `erdos469_problem_statement`. -/
theorem mainTheorem : MainTheorem := erdos469_problem_statement

end LeanProofs.E469.Main
