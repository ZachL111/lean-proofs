-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalConstructorAssembly.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.BootstrapRealization
import LeanProofs.E469.Main.CanonicalBoundaryAssembly
import LeanProofs.E469.Main.CanonicalScanBudget

/-!
# Canonical constructor assembly

This module assembles the selected local boundary constructors directly from
the canonical prefix trie. Candidate branches use the complete scan budget,
forced branches use the global first-return package, bootstrap branches use
the finite row realization, and empty branches are discharged before mode
dispatch.

The remaining inputs are pointwise arithmetic facts. No local child bound or
whole-tree validity assertion is stored in the interface.
-/

namespace LeanProofs.E469.Main

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The two budgets used by bootstrap transport -/

/-- The selected budget before completing formal candidate-scan children. -/
def canonicalBoundaryBaseBudget
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (key : DecoratedRootKey) :
    List Nat -> Real :=
  canonicalSelectedBudget selection (canonicalBootstrapFallback selection) key

/-- The final budget used by every canonical boundary constructor. -/
def canonicalBoundaryBudget
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (key : DecoratedRootKey) :
    List Nat -> Real :=
  canonicalScanBudget selection (canonicalBootstrapFallback selection) key

/-! ## Branch data carried by trie validity -/

/-- A nonempty residual family representing one actual branch of a finite
canonical prefix trie. -/
structure CanonicalTrieBranchData
    (key : DecoratedRootKey) (stem : List Nat) (children : Finset Nat) where
  terminals : Finset (CanonicalRootFiber key)
  words : Finset (List Nat)
  representation :
    CanonicalRootFiber.TailRepresentation terminals stem words
  wordsNonempty : words.Nonempty
  nilNotMem : [] ∉ words
  children_eq : children = PrefixTree.wordHeads words

/-- Child validity is either the unique empty-branch case or an actual
represented nonempty residual family. -/
def CanonicalTrieValidChildren
    (key : DecoratedRootKey) (stem : List Nat)
    (children : Finset Nat) : Prop :=
  children = (∅ : Finset Nat) ∨
    Nonempty (CanonicalTrieBranchData key stem children)

namespace CanonicalSelectedMode

variable {matched : MatchedPrimeEstimatePackage}
  (selection : ConstantSelection matched)
  {key : DecoratedRootKey} {stem : List Nat}

/-- Bootstrap mode is exactly the active two-coordinate low range. -/
theorem eq_bootstrap_iff :
    canonicalSelectedMode selection key stem = .bootstrap ↔
      CanonicalProperPrefix key stem ∧
        canonicalNodeInBootstrapRange selection key stem := by
  by_cases hactive : CanonicalProperPrefix key stem
  · by_cases hlow : canonicalNodeInBootstrapRange selection key stem
    · simp [canonicalSelectedMode, hactive, hlow]
    · by_cases hcandidate : canonicalNodeInCandidateMode key stem
      · simp [canonicalSelectedMode, hactive, hlow, hcandidate]
      · simp [canonicalSelectedMode, hactive, hlow, hcandidate]
  · simp [canonicalSelectedMode, hactive]

/-- Inactive mode is exactly failure of the global proper-prefix predicate. -/
theorem eq_inactive_iff :
    canonicalSelectedMode selection key stem = .inactive ↔
      ¬CanonicalProperPrefix key stem := by
  by_cases hactive : CanonicalProperPrefix key stem
  · by_cases hlow : canonicalNodeInBootstrapRange selection key stem
    · simp [canonicalSelectedMode, hactive, hlow]
    · by_cases hcandidate : canonicalNodeInCandidateMode key stem
      · simp [canonicalSelectedMode, hactive, hlow, hcandidate]
      · simp [canonicalSelectedMode, hactive, hlow, hcandidate]
  · simp [canonicalSelectedMode, hactive]

/-- Candidate mode forces the analytic threshold above `T`, including the
sentinel-one root where the discrete frontier itself is below `T`. -/
theorem tau_threshold_of_eq_candidate
    (hmode : canonicalSelectedMode selection key stem = .candidate) :
    (selection.T : Real) <= canonicalNodeRealTau key stem := by
  have hselected := (eq_candidate_iff selection).mp hmode
  by_contra hnot
  have htau : canonicalNodeRealTau key stem < selection.T :=
    lt_of_not_ge hnot
  have hfrontierReal :
      (canonicalNodeFrontier stem : Real) <
        canonicalNodeRealTau key stem := by
    have hcandidate := hselected.2.2
    unfold canonicalNodeInCandidateMode at hcandidate
    unfold canonicalNodeRealTau
    exact_mod_cast hcandidate
  have hfrontier : canonicalNodeFrontier stem < selection.T := by
    exact_mod_cast hfrontierReal.trans htau
  exact hselected.2.1 ⟨hfrontier, htau⟩

end CanonicalSelectedMode

namespace CanonicalTrieBranchData

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}
  {key : DecoratedRootKey} {stem : List Nat} {children : Finset Nat}

/-- Candidate-mode branch data form the concrete candidate node consumed by
the scan-aware witness. -/
def toCandidateNode
    (data : CanonicalTrieBranchData key stem children)
    (hmode : canonicalSelectedMode selection key stem = .candidate) :
    CanonicalCandidateNode selection data.terminals stem data.words where
  representation := data.representation
  wordsNonempty := data.wordsNonempty
  nilNotMem := data.nilNotMem
  candidateMode := by
    have hcandidate :=
      ((CanonicalSelectedMode.eq_candidate_iff selection).mp hmode).2.2
    change canonicalNodeInCandidateMode key stem
    exact hcandidate
  tauThreshold := by
    change (selection.T : Real) <= canonicalNodeRealTau key stem
    exact CanonicalSelectedMode.tau_threshold_of_eq_candidate selection hmode

/-- Forced-mode branch data form the represented forced node. -/
def toForcedNode
    (data : CanonicalTrieBranchData key stem children)
    (hmode : canonicalSelectedMode selection key stem = .forced) :
    CanonicalForcedNode data.terminals stem data.words where
  representation := data.representation
  wordsNonempty := data.wordsNonempty
  nilNotMem := data.nilNotMem
  forcedMode := by
    have hforced :=
      ((CanonicalSelectedMode.eq_forced_iff selection).mp hmode).2.2
    change ¬canonicalNodeInCandidateMode key stem
    exact hforced

/-- Bootstrap-mode branch data form the represented low node. -/
def toBootstrapNode
    (data : CanonicalTrieBranchData key stem children)
    (hmode : canonicalSelectedMode selection key stem = .bootstrap) :
    CanonicalBootstrapNode selection data.terminals stem data.words where
  representation := data.representation
  wordsNonempty := data.wordsNonempty
  nilNotMem := data.nilNotMem
  frontier_lt := by
    have hlow :=
      ((CanonicalSelectedMode.eq_bootstrap_iff selection).mp hmode).2
    change canonicalNodeFrontier stem < selection.T
    exact hlow.1
  realTau_lt := by
    have hlow :=
      ((CanonicalSelectedMode.eq_bootstrap_iff selection).mp hmode).2
    change canonicalNodeRealTau key stem < selection.T
    exact hlow.2

end CanonicalTrieBranchData

/-! ## Transporting a realized bootstrap row to the scan-aware budget -/

namespace BootstrapBoundaryWitness

/-- A bootstrap witness depends on its budget only at the parent and actual
children. Pointwise equality at those locations transports the witness. -/
def congrBudget
    {oldBudget newBudget : List Nat -> Real}
    {stem : List Nat} {children : Finset Nat}
    (witness : BootstrapBoundaryWitness oldBudget stem children)
    (parent_eq : oldBudget stem = newBudget stem)
    (child_eq : forall child, child ∈ children ->
      oldBudget (stem ++ [child]) = newBudget (stem ++ [child])) :
    BootstrapBoundaryWitness newBudget stem children where
  row := witness.row
  laterRows := witness.laterRows
  children_eq := witness.children_eq
  y := witness.y
  y_nonneg := witness.y_nonneg
  actualCost := witness.actualCost
  finite_bound := witness.finite_bound
  forced_bound := witness.forced_bound
  actual_edge_bound := by
    intro child hchild
    have hchild' : child ∈ children := by
      rw [witness.children_eq]
      exact hchild
    rw [← child_eq child hchild']
    exact witness.actual_edge_bound child hchild
  parent_budget := witness.parent_budget.trans_eq parent_eq

end BootstrapBoundaryWitness

/-- Exact pointwise agreement needed to transport one realized low row from
the base fallback to the scan-aware budget. -/
structure CanonicalBootstrapScanBridge
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words) where
  parent_eq :
    canonicalBoundaryBaseBudget selection key stem =
      canonicalBoundaryBudget selection key stem
  child_eq : forall child, child ∈ node.children ->
    canonicalBoundaryBaseBudget selection key (stem ++ [child]) =
      canonicalBoundaryBudget selection key (stem ++ [child])

namespace CanonicalBootstrapNode

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}
  {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

/-- A low node cannot itself be the parent of a complete high-candidate scan
step. -/
theorem not_candidateScanStep_from_parent
    (node : CanonicalBootstrapNode selection terminals stem words)
    (p : Nat) :
    ¬CanonicalCandidateScanStep selection key stem p := by
  rintro ⟨_active, hthreshold, _hmode, _heligible, _hcandidate⟩
  rw [node.canonicalNodeRealTau_eq_realTau] at hthreshold
  exact (not_lt_of_ge hthreshold) node.realTau_lt

/-- A low node cannot be the child selected by a complete high-candidate
scan. Candidate extensions do not decrease the arithmetic threshold. -/
theorem not_candidateScanStep_to_node
    (node : CanonicalBootstrapNode selection terminals stem words)
    {parent : List Nat} {p : Nat} (hstem : stem = parent ++ [p]) :
    ¬CanonicalCandidateScanStep selection key parent p := by
  rintro ⟨parentActive, hthreshold, _hmode, hp, _hcandidate⟩
  let parentState := parentActive.state parentActive.fiber_nonempty
  have hparentCurrent : parentState.current = key.value * parent.prod := by
    exact parentActive.state_current parentActive.fiber_nonempty
  have hchildCurrent : node.state.current = parentState.current * p := by
    calc
      node.state.current = canonicalNodeCurrent key stem :=
        node.canonicalNodeCurrent_eq_state_current.symm
      _ = key.value * (parent ++ [p]).prod := by
        simp [canonicalNodeCurrent, hstem]
      _ = (key.value * parent.prod) * p := by
        simp only [List.prod_append, List.prod_singleton, Nat.mul_assoc]
      _ = parentState.current * p := by rw [hparentCurrent]
  have hchildWeird : Weird (parentState.current * p) := by
    rw [← hchildCurrent]
    exact node.state.weird
  have htauLower := tau_mul_prime_candidate_lower parentState.weird
    hchildWeird hp.prime hp.coprime_current
  have htauPos : (0 : Rat) < tau parentState.current :=
    (by norm_num : (0 : Rat) < 2).trans parentState.weird.tau_gt_two
  have hpPos : (0 : Rat) < p := by exact_mod_cast hp.prime.pos
  have hfactor : tau parentState.current ≤
      tau parentState.current * (1 + 1 / (p : Rat)) := by
    have hinv : (0 : Rat) ≤ 1 / (p : Rat) := by positivity
    nlinarith
  have htauMonotone :
      tau parentState.current ≤ tau node.state.current := by
    calc
      tau parentState.current ≤
          tau parentState.current * (1 + 1 / (p : Rat)) := hfactor
      _ ≤ tau (parentState.current * p) := htauLower
      _ = tau node.state.current := by rw [hchildCurrent]
  have htauMonotoneReal :
      ((tau parentState.current : Rat) : Real) ≤ node.realTau := by
    unfold CanonicalBootstrapNode.realTau
    exact_mod_cast htauMonotone
  have hthresholdParent :
      (selection.T : Real) ≤
        ((tau parentState.current : Rat) : Real) := by
    unfold canonicalNodeRealTau at hthreshold
    rw [show canonicalNodeCurrent key parent = parentState.current by
      exact hparentCurrent.symm] at hthreshold
    exact hthreshold
  exact (not_lt_of_ge (hthresholdParent.trans htauMonotoneReal))
    node.realTau_lt

/-- The scan fallback agrees with the base fallback at a canonical low
parent. -/
theorem scanFallback_parent
    (node : CanonicalBootstrapNode selection terminals stem words)
    (baseFallback : DecoratedRootKey -> List Nat -> Real) :
    canonicalScanFallback selection baseFallback key stem =
      baseFallback key stem := by
  induction stem using List.reverseRecOn with
  | nil => simp [canonicalScanFallback, canonicalPredecessor]
  | append_singleton parent p =>
      simp only [canonicalScanFallback,
        canonicalPredecessor_append_singleton]
      rw [if_neg]
      exact node.not_candidateScanStep_to_node rfl

/-- The scan fallback agrees with the base fallback at every actual child of
a low parent. -/
theorem scanFallback_child
    (node : CanonicalBootstrapNode selection terminals stem words)
    (baseFallback : DecoratedRootKey -> List Nat -> Real) (p : Nat) :
    canonicalScanFallback selection baseFallback key (stem ++ [p]) =
      baseFallback key (stem ++ [p]) := by
  simp only [canonicalScanFallback, canonicalPredecessor_append_singleton]
  rw [if_neg]
  exact node.not_candidateScanStep_from_parent p

/-- Base and scan-aware selected budgets agree at a low parent. -/
theorem boundaryBaseBudget_eq_boundaryBudget_parent
    (node : CanonicalBootstrapNode selection terminals stem words) :
    canonicalBoundaryBaseBudget selection key stem =
      canonicalBoundaryBudget selection key stem := by
  unfold canonicalBoundaryBaseBudget canonicalBoundaryBudget
    canonicalScanBudget canonicalSelectedBudget
  rw [node.scanFallback_parent (canonicalBootstrapFallback selection)]

/-- Base and scan-aware selected budgets agree at every actual child of a
low parent. -/
theorem boundaryBaseBudget_eq_boundaryBudget_child
    (node : CanonicalBootstrapNode selection terminals stem words)
    (p : Nat) :
    canonicalBoundaryBaseBudget selection key (stem ++ [p]) =
      canonicalBoundaryBudget selection key (stem ++ [p]) := by
  unfold canonicalBoundaryBaseBudget canonicalBoundaryBudget
    canonicalScanBudget canonicalSelectedBudget
  rw [node.scanFallback_child (canonicalBootstrapFallback selection) p]

end CanonicalBootstrapNode

/-- Every represented canonical low node supplies its scan transport
automatically. -/
def canonicalBootstrapScanBridge
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words) :
    CanonicalBootstrapScanBridge node where
  parent_eq := node.boundaryBaseBudget_eq_boundaryBudget_parent
  child_eq := fun child _hchild =>
    node.boundaryBaseBudget_eq_boundaryBudget_child child

/-! ## Exact remaining arithmetic facts -/

/-- The residual arithmetic facts after candidate scans, forced first return,
bootstrap row realization, and trie structure have been constructed. -/
structure CanonicalConstructorRemainingInputs
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) where
  budget_nonneg : forall key stem,
    0 <= canonicalBoundaryBudget selection key stem
  terminal_budget_eq : forall key (terminal : CanonicalRootFiber key)
      (edge : CanonicalRootFiber.LastEdge terminal),
    canonicalBoundaryBudget selection key terminal.word =
      ArithmeticTreeState.candidateChildCharge selection.K
        edge.stateBefore edge.label

namespace CanonicalConstructorRemainingInputs

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}

private theorem branchData_of_valid_of_nonempty
    {key : DecoratedRootKey} {stem : List Nat} {children : Finset Nat}
    (hvalid : CanonicalTrieValidChildren key stem children)
    (hchildren : children ≠ (∅ : Finset Nat)) :
    Nonempty (CanonicalTrieBranchData key stem children) := by
  rcases hvalid with hempty | hdata
  · exact (hchildren hempty).elim
  · exact hdata

/-- The selected constructors at one exact-fiber key. -/
def constructors
    (inputs : CanonicalConstructorRemainingInputs selection)
    (key : DecoratedRootKey) :
    SelectedDecoratedRootBoundaryConstructors matched selection where
  terminalCharge := canonicalBoundaryBudget selection key
  budget := canonicalBoundaryBudget selection key
  mode := canonicalSelectedMode selection key
  validTerminal := CanonicalTerminalPrefix key
  validChildren := CanonicalTrieValidChildren key
  terminal_bound := fun _stem _hterminal => le_rfl
  emptyWitness := by
    intro stem children hempty
    exact {
      children_eq_empty := hempty
      budget_nonneg := inputs.budget_nonneg key stem
    }
  firstReturn :=
    canonicalConcreteForcedFirstReturnData selection
      (canonicalScanFallback selection (canonicalBootstrapFallback selection))
      key
  candidateWitness := by
    intro stem children hmode hvalid hchildren
    let data := Classical.choice
      (branchData_of_valid_of_nonempty hvalid hchildren)
    let node := data.toCandidateNode hmode
    rw [data.children_eq]
    exact node.toCanonicalSelectedCandidateBoundaryWitness
      (canonicalBootstrapFallback selection)
  forced_isContinuing := by
    intro _stem hmode
    exact hmode
  forced_children_classified := by
    intro stem children hmode hvalid p hp
    by_cases hchildren : children = (∅ : Finset Nat)
    · rw [hchildren] at hp
      simp at hp
    · let data := Classical.choice
        (branchData_of_valid_of_nonempty hvalid hchildren)
      let node := data.toForcedNode hmode
      have hpNode : p ∈ node.children := by
        simpa [node, CanonicalForcedNode.children] using
          (data.children_eq ▸ hp)
      have hthreshold : selection.T <= node.state.frontier := by
        change selection.T <= canonicalNodeFrontier stem
        exact CanonicalFirstReturn.forced_frontier_threshold selection hmode
      by_cases hexit : rhoNext node.realTau (p : Real) < 1
      · left
        exact node.canonical_exit_isCandidateExit hthreshold
          (node.mem_exits_iff.mpr ⟨hpNode, hexit⟩)
      · right
        exact node.canonical_continuing_isContinuingForced hthreshold
          (node.mem_continuing_iff.mpr ⟨hpNode, le_of_not_gt hexit⟩)
  bootstrapWitness := by
    intro stem children hmode hvalid hchildren
    let data := Classical.choice
      (branchData_of_valid_of_nonempty hvalid hchildren)
    let node := data.toBootstrapNode hmode
    let baseWitness :=
      (canonicalBootstrapRemainingInputs node).toBootstrapBoundaryWitness
    let bridge := canonicalBootstrapScanBridge node
    rw [data.children_eq]
    exact baseWitness.congrBudget bridge.parent_eq bridge.child_eq
  inactiveWitness := by
    intro stem children hmode hvalid
    have hinactive : ¬CanonicalProperPrefix key stem :=
      (CanonicalSelectedMode.eq_inactive_iff selection).mp hmode
    have hempty : children = (∅ : Finset Nat) := by
      rcases hvalid with hempty | hdata
      · exact hempty
      · let data := Classical.choice hdata
        exact (hinactive
          (data.representation.active data.wordsNonempty data.nilNotMem)).elim
    exact {
      children_eq_empty := hempty
      budget_nonneg := inputs.budget_nonneg key stem
    }

/-- Terminal validity follows from the tail representation at a terminal
node. -/
theorem validTerminal_of_tailRepresentation
    (inputs : CanonicalConstructorRemainingInputs selection)
    {key : DecoratedRootKey}
    (terminals : Finset (CanonicalRootFiber key))
    {stem : List Nat} {words : Finset (List Nat)}
    (representation :
      CanonicalRootFiber.TailRepresentation terminals stem words)
    (hnil : [] ∈ words) :
    ((inputs.constructors key).toBellmanBoundaryPackage).validTerminal stem := by
  obtain ⟨terminal, _hterminal, hword⟩ :=
    representation.terminal_of_nil_mem hnil
  exact ⟨terminal, hword⟩

/-- Branch validity follows directly from the represented residual family.
The empty residual family takes the mode-independent empty branch path. -/
theorem validChildren_of_tailRepresentation
    (inputs : CanonicalConstructorRemainingInputs selection)
    {key : DecoratedRootKey}
    (terminals : Finset (CanonicalRootFiber key))
    {stem : List Nat} {words : Finset (List Nat)}
    (representation :
      CanonicalRootFiber.TailRepresentation terminals stem words)
    (hnil : [] ∉ words) :
    ((inputs.constructors key).toBellmanBoundaryPackage).validChildren stem
      (PrefixTree.wordHeads words) := by
  change CanonicalTrieValidChildren key stem (PrefixTree.wordHeads words)
  by_cases hheads : PrefixTree.wordHeads words = (∅ : Finset Nat)
  · exact Or.inl hheads
  · apply Or.inr
    have hheadsNonempty : (PrefixTree.wordHeads words).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hheads
    obtain ⟨p, hp⟩ := hheadsNonempty
    obtain ⟨tail, htail⟩ := PrefixTree.mem_wordHeads_iff.mp hp
    exact ⟨{
      terminals := terminals
      words := words
      representation := representation
      wordsNonempty := ⟨p :: tail, htail⟩
      nilNotMem := hnil
      children_eq := rfl
    }⟩

/-- Every finite exact-fiber prefix trie is valid for the assembled package.
This includes the empty finset through the explicit empty branch path. -/
theorem validCanonicalTrie
    (inputs : CanonicalConstructorRemainingInputs selection)
    (key : DecoratedRootKey)
    (terminals : Finset (CanonicalRootFiber key)) :
    ((inputs.constructors key).toBellmanBoundaryPackage).ValidTree []
      (PrefixTree.prefixTrie
        (terminals.image CanonicalRootFiber.word)) := by
  apply BellmanBoundaryPackage.validTree_prefixTrie_of_tailRepresentation
    ((inputs.constructors key).toBellmanBoundaryPackage) terminals
  · intro nodeStem nodeWords representation hnil
    exact inputs.validTerminal_of_tailRepresentation terminals
      representation hnil
  · intro nodeStem nodeWords representation hnil
    exact inputs.validChildren_of_tailRepresentation terminals
      representation hnil

/-- Assemble the exact-fiber certificate. Tree validity is proved above and
is not a field of the remaining-input record. -/
def toCanonicalExactFiberBoundaryCertificate
    (inputs : CanonicalConstructorRemainingInputs selection) :
    CanonicalExactFiberBoundaryCertificate matched selection where
  constructors := inputs.constructors
  nonempty_terminalCharge_eq := inputs.terminal_budget_eq
  validCanonicalTrie := inputs.validCanonicalTrie

end CanonicalConstructorRemainingInputs

end

end LeanProofs.E469.Main
