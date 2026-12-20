-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalBoundaryAssembly.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalTreeState
import LeanProofs.E469.Main.BoundaryConstructors

/-!
# Canonical exact-fiber boundary assembly

This module derives the uniform terminal-charge comparison from the concrete
last candidate edge of every nonempty canonical decoration word. Empty words
are charged directly at the decorated-root level and need no terminal
potential comparison.
-/

namespace LeanProofs.E469.Main

noncomputable section

namespace CanonicalRootFiber

/-- The final prime edge of a nonempty canonical decoration word. -/
structure LastEdge {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) where
  stem : List Nat
  label : Nat
  word_eq : terminal.word = stem ++ [label]

namespace LastEdge

/-- A word with a represented last edge is nonempty. -/
theorem word_ne_nil {key : DecoratedRootKey}
    {terminal : CanonicalRootFiber key} (edge : LastEdge terminal) :
    terminal.word ≠ [] := by
  rw [edge.word_eq]
  simp

/-- The canonical arithmetic state immediately before the represented final
edge. -/
def stateBefore {key : DecoratedRootKey}
    {terminal : CanonicalRootFiber key} (edge : LastEdge terminal) :
    ArithmeticTreeState
      (keyArithmeticContext (Exists.intro terminal edge.word_ne_nil)) :=
  stateBeforeNextLabel (Exists.intro terminal edge.word_ne_nil) terminal
    edge.word_ne_nil edge.stem edge.label (by rw [edge.word_eq])

/-- The concrete candidate charge on the represented final edge has the
uniform lower bound from the matched prime-estimate package. -/
theorem candidateTerminalLower_le_candidateChildCharge
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} {key : DecoratedRootKey}
    {terminal : CanonicalRootFiber key} (edge : LastEdge terminal)
    (hKH : pkg.H < K) :
    candidateTerminalLower pkg <=
      ArithmeticTreeState.candidateChildCharge K edge.stateBefore edge.label := by
  unfold stateBefore
  exact candidateTerminalLower_le_nextLabelCharge pkg hmatch
    (Exists.intro terminal edge.word_ne_nil) terminal edge.word_ne_nil
    edge.stem edge.label (by rw [edge.word_eq]) edge.word_eq.symm hKH

end LastEdge

/-- Every nonempty canonical decoration word has a final prime edge. -/
theorem lastEdge_nonempty {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ []) :
    Nonempty (LastEdge terminal) := by
  rcases terminal.word.eq_nil_or_concat with hnil | ⟨stem, label, hword_eq⟩
  · exact (hword hnil).elim
  · exact ⟨⟨stem, label, by simpa [List.concat_eq_append] using hword_eq⟩⟩

end CanonicalRootFiber

/-- Selected boundary constructors with the exact-fiber terminal comparison
reduced to a concrete final-edge identity. -/
structure CanonicalExactFiberBoundaryCertificate
    (matched : MatchedPrimeEstimatePackage)
    (selection : ConstantSelection matched) where
  constructors : DecoratedRootKey ->
    SelectedDecoratedRootBoundaryConstructors matched selection
  nonempty_terminalCharge_eq : forall key
      (terminal : CanonicalRootFiber key)
      (edge : CanonicalRootFiber.LastEdge terminal),
    (constructors key).terminalCharge terminal.word =
      ArithmeticTreeState.candidateChildCharge selection.K
        edge.stateBefore edge.label
  validCanonicalTrie : forall key
      (terminals : Finset (CanonicalRootFiber key)),
    ((constructors key).toBellmanBoundaryPackage).ValidTree []
      (PrefixTree.prefixTrie
        (terminals.image CanonicalRootFiber.word))

namespace CanonicalExactFiberBoundaryCertificate

/-- The exact-fiber certificate supplies the uniform terminal comparison for
every nonempty canonical word. -/
theorem terminalCharge_lower
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection)
    (key : DecoratedRootKey) (terminal : CanonicalRootFiber key)
    (hword : terminal.word ≠ []) :
    candidateTerminalLower matched.estimate <=
      (certificate.constructors key).terminalCharge terminal.word := by
  let edge : CanonicalRootFiber.LastEdge terminal :=
    Classical.choice (terminal.lastEdge_nonempty hword)
  rw [certificate.nonempty_terminalCharge_eq key terminal edge]
  exact edge.candidateTerminalLower_le_candidateChildCharge
    matched.estimate matched.agreement selection.K_gt_H

/-- Convert the reduced exact-fiber certificate to the selected constructor
certificate. Its terminal lower bound is fixed uniformly. -/
def toSelectedConstructorCertificate
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection) :
    SelectedDecoratedRootBoundaryConstructorCertificate matched selection where
  constructors := certificate.constructors
  terminalLowerBound := fun _ => candidateTerminalLower matched.estimate
  terminalLowerBound_pos := fun _ => candidateTerminalLower_pos matched.estimate
  terminalCharge_lower := certificate.terminalCharge_lower
  validCanonicalTrie := certificate.validCanonicalTrie

/-- Convert the reduced exact-fiber certificate directly to the Bellman
certificate used by the root-cost assembly. -/
def toBellmanCertificate
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection) :
    DecoratedRootBellmanCertificate :=
  certificate.toSelectedConstructorCertificate.toBellmanCertificate

@[simp]
theorem toBellmanCertificate_terminalLowerBound
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection)
    (key : DecoratedRootKey) :
    certificate.toBellmanCertificate.terminalLowerBound key =
      candidateTerminalLower matched.estimate := rfl

end CanonicalExactFiberBoundaryCertificate

/-- Canonical root-budget data with the terminal lower constant derived from
the exact-fiber certificate rather than supplied independently. -/
structure CanonicalBellmanRootBudgetInputs
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection) where
  budgetConstant : Real
  budgetConstant_nonneg : 0 <= budgetConstant
  budget_le : forall key,
    (certificate.toBellmanCertificate.localData key).budget [] <=
      budgetConstant * (1 + Real.log (sigma key.value : Real))

namespace CanonicalBellmanRootBudgetInputs

/-- Fill the generic Bellman root-budget record using the canonical positive
terminal lower bound. -/
def toDecoratedBellmanRootBudgetInputs
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {certificate :
      CanonicalExactFiberBoundaryCertificate matched selection}
    (inputs : CanonicalBellmanRootBudgetInputs certificate) :
    DecoratedBellmanRootBudgetInputs certificate.toBellmanCertificate where
  budgetConstant := inputs.budgetConstant
  lowerConstant := candidateTerminalLower matched.estimate
  budgetConstant_nonneg := inputs.budgetConstant_nonneg
  lowerConstant_pos := candidateTerminalLower_pos matched.estimate
  budget_le := inputs.budget_le
  lower_le := fun key => by
    rw [certificate.toBellmanCertificate_terminalLowerBound]

end CanonicalBellmanRootBudgetInputs

/-- A counting estimate, the reduced canonical boundary certificate, and the
root-budget comparison imply reciprocal summability. -/
theorem main_of_canonical_boundary_assembly
    (counting : PNDCountingPackage)
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection)
    (inputs : DecoratedBellmanRootBudgetInputs
      certificate.toBellmanCertificate) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_bellmanAssembly counting certificate.toBellmanCertificate inputs

/-- The canonical boundary theorem with the redundant terminal lower input
eliminated. The exact-fiber certificate fixes that lower bound uniformly. -/
theorem main_of_canonical_boundary_assembly_reduced
    (counting : PNDCountingPackage)
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection)
    (inputs : CanonicalBellmanRootBudgetInputs certificate) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_canonical_boundary_assembly counting certificate
    inputs.toDecoratedBellmanRootBudgetInputs

/-- The canonical boundary theorem using the internally proved weighted PND
summability result rather than a counting-package argument. -/
theorem main_of_canonical_boundary_assembly_unconditional_counting
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection)
    (inputs : CanonicalBellmanRootBudgetInputs certificate)
    (hweighted : Summable weightedPND) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_bellmanAssembly_of_weighted certificate.toBellmanCertificate
    inputs.toDecoratedBellmanRootBudgetInputs hweighted

end

end LeanProofs.E469.Main
