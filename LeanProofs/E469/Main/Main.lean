-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/Main.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalBoundaryAssembly
import LeanProofs.E469.Main.UnconditionalPNDSummability

/-!
# Final explicit theorem boundary

This module assembles every completed arithmetic and summation layer. The
remaining hypotheses are the cited PND counting estimate and the local tree
certificate with its root-cost comparison.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- A PND counting package, a verified decorated tree, and its explicit root
cost comparison imply the reciprocal-summability theorem. -/
theorem main_of_counting_and_tree
    (counting : PNDCountingPackage)
    (tree : DecoratedTreeChargePackage) (C : ℝ)
    (hrootCost : ∀ key,
      tree.rootCost key ≤ C * decoratedRootAnalyticWeight key) :
    Summable (fun N : {N : ℕ // PrimitiveSemiperfect N} => (N.1 : ℝ)⁻¹) :=
  main_of_tree_and_analytic tree C
    (weightedPND_summable_of_counting counting)
    (fun _ hw => overlapReciprocalSum_le_three hw)
    hrootCost

/-- The narrow release boundary: a PND counting estimate and a complete
decorated-root Bellman certificate imply reciprocal summability. The two
arguments remain substantive mathematical inputs. -/
theorem main_of_verified_boundaries
    (counting : PNDCountingPackage)
    (certificate : DecoratedRootBellmanCertificate)
    (inputs : DecoratedBellmanRootBudgetInputs certificate) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_bellmanAssembly counting certificate inputs

/-- A proof-producing boundary constructor certificate and its root-budget
comparisons imply reciprocal summability. The constructor fields retain the
remaining arithmetic partitions and pointwise analytic estimates, but no
mode-specific `LocalChildBound` is assumed. -/
theorem main_of_boundary_constructors
    (counting : PNDCountingPackage)
    {pkg : PrimeEstimatePackage}
    {hmatch : pkg.MatchesFinitePrimeFunctions}
    (certificate : DecoratedRootBoundaryConstructorCertificate pkg hmatch)
    (inputs : DecoratedBellmanRootBudgetInputs
      certificate.toBellmanCertificate) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_bellmanAssembly counting certificate.toBellmanCertificate inputs

/-- The narrowest selected-constant boundary: a matched prime package and its
global constants feed proof-producing mode witnesses, leaving only the actual
forced-start upper estimate and the structural arithmetic certificate. -/
theorem main_of_selected_boundary_constructors
    (counting : PNDCountingPackage)
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      SelectedDecoratedRootBoundaryConstructorCertificate matched selection)
    (inputs : DecoratedBellmanRootBudgetInputs
      certificate.toBellmanCertificate) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_bellmanAssembly counting certificate.toBellmanCertificate inputs

/-- The reduced canonical boundary fixes the nonempty terminal lower bound to
the concrete last candidate edge. Only the empty-word terminal comparison,
valid canonical tries, root budgets, and external counting and analytic inputs
remain in its certificate path. -/
theorem main_of_canonical_boundaries
    (counting : PNDCountingPackage)
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate : CanonicalExactFiberBoundaryCertificate matched selection)
    (inputs : DecoratedBellmanRootBudgetInputs
      certificate.toBellmanCertificate) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_canonical_boundary_assembly counting certificate inputs

/-- The current narrow structural boundary: prime estimates and weighted PND
summability are constructed internally, so only the canonical boundary and
root-budget certificates remain. -/
theorem main_of_unconditional_analytic_inputs
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate : CanonicalExactFiberBoundaryCertificate matched selection)
    (inputs : CanonicalBellmanRootBudgetInputs certificate) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_canonical_boundary_assembly_unconditional_counting certificate inputs
    unconditionalWeightedPNDSummable

end

end LeanProofs.E469.Main
