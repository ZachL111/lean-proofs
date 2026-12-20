-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/BellmanAssembly.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.BootstrapBoundary
import LeanProofs.E469.Main.CandidateBoundary
import LeanProofs.E469.Main.ForcedFirstReturn
import LeanProofs.E469.Main.TerminalPotential
import LeanProofs.E469.Main.DecorationTree
import LeanProofs.E469.Main.RootCostAssembly

/-!
# Decorated-root Bellman assembly

This module assembles the candidate, forced first-return, bootstrap, and
inactive local boundaries into the fixed-root tree package. Finite-trie
admissibility is derived from `BellmanBoundaryPackage.ValidTree`; it is not an
input field.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- Per-key Bellman data with reciprocal-prime edge weights. The arithmetic
local fields are discharged by `CandidateBoundary`, `ForcedFirstReturn`, and
`BootstrapBoundary`; inactive nodes carry an empty-child witness. -/
structure DecoratedRootLocalBellmanData where
  terminalCharge : List Nat -> Real
  budget : List Nat -> Real
  mode : List Nat -> BellmanMode
  validTerminal : List Nat -> Prop
  validChildren : List Nat -> Finset Nat -> Prop
  terminal_bound : ∀ stem, validTerminal stem ->
    terminalCharge stem <= budget stem
  candidate_bound : ∀ stem children, mode stem = .candidate ->
    validChildren stem children ->
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem children
  forced_bound : ∀ stem children, mode stem = .forced ->
    validChildren stem children ->
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem children
  bootstrap_bound : ∀ stem children, mode stem = .bootstrap ->
    validChildren stem children ->
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem children
  inactiveWitness : ∀ stem children, mode stem = .inactive ->
    validChildren stem children ->
    InactiveBoundaryWitness budget stem children

namespace DecoratedRootLocalBellmanData

/-- Convert the mode-local record to the generic Bellman boundary package. -/
def toBellmanBoundaryPackage (data : DecoratedRootLocalBellmanData) :
    BellmanBoundaryPackage Nat where
  edgeWeight := reciprocalPrimeEdgeWeight
  terminalCharge := data.terminalCharge
  budget := data.budget
  mode := data.mode
  validTerminal := data.validTerminal
  validChildren := data.validChildren
  edgeWeight_nonneg := fun _ p => inv_nonneg.mpr (Nat.cast_nonneg p)
  terminal_bound := data.terminal_bound
  candidate_bound := data.candidate_bound
  forced_bound := data.forced_bound
  bootstrap_bound := data.bootstrap_bound
  inactiveWitness := data.inactiveWitness

end DecoratedRootLocalBellmanData

/-- Complete local Bellman evidence for every validated decorated root. The
finite canonical trie field is structural `ValidTree` evidence, not a bare
`PrefixTree.Admissible` assumption. -/
structure DecoratedRootBellmanCertificate where
  localData : DecoratedRootKey -> DecoratedRootLocalBellmanData
  terminalLowerBound : DecoratedRootKey -> Real
  terminalLowerBound_pos : ∀ key, 0 < terminalLowerBound key
  terminalCharge_lower : ∀ key
      (terminal : CanonicalRootFiber key), terminal.word ≠ [] →
    terminalLowerBound key <= (localData key).terminalCharge terminal.word
  validCanonicalTrie : ∀ key
      (terminals : Finset (CanonicalRootFiber key)),
    ((localData key).toBellmanBoundaryPackage).ValidTree []
      (PrefixTree.prefixTrie
        (terminals.image CanonicalRootFiber.word))

namespace DecoratedRootBellmanCertificate

/-- The local terminal charge exposed as a key-indexed family. -/
def terminalCharge (certificate : DecoratedRootBellmanCertificate)
    (key : DecoratedRootKey) : List Nat -> Real :=
  (certificate.localData key).terminalCharge

/-- The local budget exposed as a key-indexed family. -/
def budget (certificate : DecoratedRootBellmanCertificate)
    (key : DecoratedRootKey) : List Nat -> Real :=
  (certificate.localData key).budget

/-- Build the exact fixed-root tree charge package. Every finite-trie
admissibility proof is derived from the corresponding `ValidTree`. -/
def toDecoratedTreeChargePackage
    (certificate : DecoratedRootBellmanCertificate) :
    DecoratedTreeChargePackage where
  terminalCharge := certificate.terminalCharge
  budget := certificate.budget
  terminalLowerBound := certificate.terminalLowerBound
  terminalLowerBound_pos := certificate.terminalLowerBound_pos
  admissible := fun key terminals =>
    ((certificate.localData key).toBellmanBoundaryPackage).admissible_of_validTree
      [] _ (certificate.validCanonicalTrie key terminals)
  terminalCharge_lower := certificate.terminalCharge_lower

/-- The generated tree package uses exactly the local terminal charge. -/
@[simp]
theorem toDecoratedTreeChargePackage_terminalCharge
    (certificate : DecoratedRootBellmanCertificate)
    (key : DecoratedRootKey) (stem : List Nat) :
    certificate.toDecoratedTreeChargePackage.terminalCharge key stem =
      (certificate.localData key).terminalCharge stem := rfl

/-- The generated tree package uses exactly the local budget. -/
@[simp]
theorem toDecoratedTreeChargePackage_budget
    (certificate : DecoratedRootBellmanCertificate)
    (key : DecoratedRootKey) (stem : List Nat) :
    certificate.toDecoratedTreeChargePackage.budget key stem =
      (certificate.localData key).budget stem := rfl

end DecoratedRootBellmanCertificate

/-- The two uniform constants and pointwise comparisons needed to pass from
the assembled local Bellman tree to the exact raw-root majorant. -/
structure DecoratedBellmanRootBudgetInputs
    (certificate : DecoratedRootBellmanCertificate) where
  budgetConstant : Real
  lowerConstant : Real
  budgetConstant_nonneg : 0 <= budgetConstant
  lowerConstant_pos : 0 < lowerConstant
  budget_le : ∀ key,
    (certificate.localData key).budget [] <=
      budgetConstant * (1 + Real.log (sigma key.value : Real))
  lower_le : ∀ key,
    lowerConstant <= certificate.terminalLowerBound key

namespace DecoratedBellmanRootBudgetInputs

/-- Convert the root inputs to the package consumed by `RootCostAssembly`. -/
def toDecoratedRootBudgetPackage
    {certificate : DecoratedRootBellmanCertificate}
    (inputs : DecoratedBellmanRootBudgetInputs certificate) :
    DecoratedRootBudgetPackage certificate.toDecoratedTreeChargePackage where
  budgetConstant := inputs.budgetConstant
  lowerConstant := inputs.lowerConstant
  budgetConstant_nonneg := inputs.budgetConstant_nonneg
  lowerConstant_pos := inputs.lowerConstant_pos
  budget_le := inputs.budget_le
  lower_le := inputs.lower_le

end DecoratedBellmanRootBudgetInputs

/-- Assemble the decorated contribution directly from Bellman and root-budget
evidence once weighted PND summability is available. -/
def DecoratedContributionPackage.ofBellmanAssembly
    (certificate : DecoratedRootBellmanCertificate)
    (inputs : DecoratedBellmanRootBudgetInputs certificate)
    (hweighted : Summable weightedPND) :
    DecoratedContributionPackage :=
  DecoratedContributionPackage.ofRootBudget
    certificate.toDecoratedTreeChargePackage
    inputs.toDecoratedRootBudgetPackage hweighted

/-- Final theorem pipeline from an assembled decorated-root Bellman
certificate and an already proved weighted PND summability theorem. -/
theorem main_of_bellmanAssembly_of_weighted
    (certificate : DecoratedRootBellmanCertificate)
    (inputs : DecoratedBellmanRootBudgetInputs certificate)
    (hweighted : Summable weightedPND) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) :=
  main_of_contribution_packages
    (PNDContributionPackage.ofWeightedPND hweighted)
    (DecoratedContributionPackage.ofBellmanAssembly certificate inputs hweighted)

/-- Final theorem pipeline from a PND counting package and the assembled
decorated-root Bellman certificate. -/
theorem main_of_bellmanAssembly
    (counting : PNDCountingPackage)
    (certificate : DecoratedRootBellmanCertificate)
    (inputs : DecoratedBellmanRootBudgetInputs certificate) :
    Summable (fun N : {N : Nat // PrimitiveSemiperfect N} =>
      (N.1 : Real)⁻¹) := by
  exact main_of_counting_and_root_budget counting
    certificate.toDecoratedTreeChargePackage
    inputs.toDecoratedRootBudgetPackage

end

end LeanProofs.E469.Main
