-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/UnconditionalMain.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.Main
import LeanProofs.E469.Main.PrimeAnalyticInputs
import LeanProofs.E469.Main.CanonicalBudgetFacts
import LeanProofs.E469.Main.CanonicalRootBudget

/-!
# Unconditional Erdos 469 theorem

This module instantiates every analytic, arithmetic, boundary, tree, and root
budget input used by the reciprocal-summability argument.  The exported
theorem has no mathematical hypotheses.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The explicit matched prime-estimate package proved in the analytic
layer. -/
def erdos469MatchedPrimeEstimatePackage : MatchedPrimeEstimatePackage :=
  unconditionalMatchedPrimeEstimatePackage

/-- The simultaneous manuscript constants selected from the unconditional
prime-estimate package. -/
def erdos469ConstantSelection :
    ConstantSelection erdos469MatchedPrimeEstimatePackage :=
  Classical.choice
    (constantSelection_exists erdos469MatchedPrimeEstimatePackage)

/-- All canonical constructor inputs are now theorems. -/
def erdos469CanonicalConstructorInputs :
    CanonicalConstructorRemainingInputs erdos469ConstantSelection :=
  toReducedCanonicalConstructorInputs erdos469ConstantSelection

/-- The fully constructed exact-fiber Bellman boundary certificate. -/
def erdos469CanonicalBoundaryCertificate :
    CanonicalExactFiberBoundaryCertificate
      erdos469MatchedPrimeEstimatePackage erdos469ConstantSelection :=
  erdos469CanonicalConstructorInputs.toCanonicalExactFiberBoundaryCertificate

/-- The concrete certificate uses the scan-aware canonical budget at its
root by definition. -/
def erdos469ConcreteRootBudgetIdentity :
    CanonicalConcreteRootBudgetIdentity
      erdos469CanonicalBoundaryCertificate where
  root_budget_eq := by
    intro key
    rfl

/-- The root-budget package derived from the explicit uniform constant. -/
def erdos469CanonicalRootBudgetInputs :
    CanonicalBellmanRootBudgetInputs
      erdos469CanonicalBoundaryCertificate :=
  erdos469ConcreteRootBudgetIdentity.toCanonicalBellmanRootBudgetInputs

/-- Erdos Problem 469: the reciprocal function is summable on primitive
semiperfect positive integers.  No substantive hypothesis remains. -/
theorem erdos469 :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_unconditional_analytic_inputs
    erdos469CanonicalBoundaryCertificate
    erdos469CanonicalRootBudgetInputs

end

end LeanProofs.E469.Main
