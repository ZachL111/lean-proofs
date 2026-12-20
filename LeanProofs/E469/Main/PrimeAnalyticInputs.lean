-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PrimeAnalyticInputs.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PrimeMertensReduction
import LeanProofs.E469.Main.PrimeTailBound
import LeanProofs.E469.Main.ClassicalMertensProduct

/-!
# Concrete prime analytic inputs

This module assembles the two remaining classical Mertens estimates into the
exact analytic package used by the arithmetic-tree proof. The short-prime
mass and exponentially damped prime tail are already theorems, so they do not
appear as inputs here.
-/

namespace LeanProofs.E469.Main

noncomputable section


def reducedConcretePrimeAnalyticInputs_of_classicalMertens
    (product : ClassicalMertensProductInput)
    (logSum : ClassicalPrimeLogMertensInput) :
    ReducedConcretePrimeAnalyticInputs where
  cLower := product.cLower
  cUpper := 2 * product.cUpper
  H := logSum.H + primeLogCorrectionBound
  cLower_pos := product.cLower_pos
  cUpper_nonneg := product.transferredCUpper_nonneg
  H_nonneg := logSum.transferredH_nonneg
  C_lower := product.realFrontierPrimeC_lower
  C_upper := product.realFrontierPrimeC_upper
  S_error := logSum.realFrontierPrimeS_error

/-- The two classical Mertens estimates imply the original concrete analytic
interface, with both prime-tail fields filled by proved theorems. -/
def concretePrimeAnalyticInputs_of_classicalMertens
    (product : ClassicalMertensProductInput)
    (logSum : ClassicalPrimeLogMertensInput) :
    ConcretePrimeAnalyticInputs :=
  (reducedConcretePrimeAnalyticInputs_of_classicalMertens product logSum).toConcretePrimeAnalyticInputs

/-- The classical product estimate alone now implies all reduced concrete
prime inputs; the logarithmic-prime estimate is filled unconditionally. -/
def reducedConcretePrimeAnalyticInputs_of_classicalProduct
    (product : ClassicalMertensProductInput) :
    ReducedConcretePrimeAnalyticInputs :=
  reducedConcretePrimeAnalyticInputs_of_classicalMertens product
    unconditionalClassicalPrimeLogMertensInput

/-- The classical product estimate alone implies the original concrete
analytic interface, with all sum and tail estimates filled by theorems. -/
def concretePrimeAnalyticInputs_of_classicalProduct
    (product : ClassicalMertensProductInput) :
    ConcretePrimeAnalyticInputs :=
  (reducedConcretePrimeAnalyticInputs_of_classicalProduct product).toConcretePrimeAnalyticInputs

/-- All reduced concrete prime estimates, with both classical Mertens inputs
filled by unconditional theorems. -/
def unconditionalReducedConcretePrimeAnalyticInputs :
    ReducedConcretePrimeAnalyticInputs :=
  reducedConcretePrimeAnalyticInputs_of_classicalMertens
    unconditionalClassicalMertensProductInput
    unconditionalClassicalPrimeLogMertensInput

/-- The complete concrete analytic interface with no external mathematical
input. -/
def unconditionalConcretePrimeAnalyticInputs :
    ConcretePrimeAnalyticInputs :=
  unconditionalReducedConcretePrimeAnalyticInputs.toConcretePrimeAnalyticInputs

/-- The unconditional prime-estimate package together with its exact
agreement certificate for the finite prime functions. -/
def unconditionalMatchedPrimeEstimatePackage :
    MatchedPrimeEstimatePackage :=
  unconditionalConcretePrimeAnalyticInputs.realization

end

end LeanProofs.E469.Main
