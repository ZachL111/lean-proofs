-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalForcedNode.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalTrieStructure
import LeanProofs.E469.Main.BoundaryConstructors

/-!
# Canonical forced nodes

This module constructs the finite first-step partition at an actual forced
node of a canonical exact-fiber trie. The children are the heads of the
represented residual words. They split exactly according to whether the
forced recurrence returns to candidate mode or remains forced.
-/

namespace LeanProofs.E469.Main

noncomputable section

namespace CanonicalRootFiber.TailRepresentation

variable {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

/-- The active prefix canonically supplied by a nonterminal represented
residual family. -/
def active (representation : TailRepresentation terminals stem words)
    (wordsNonempty : words.Nonempty) (nilNotMem : [] ∉ words) :
    CanonicalProperPrefix key stem :=
  representation.active_of_nonempty_of_nil_not_mem wordsNonempty nilNotMem

/-- A represented nonterminal node supplies a nonempty exact fiber. -/
def fiberExists (representation : TailRepresentation terminals stem words)
    (wordsNonempty : words.Nonempty) (nilNotMem : [] ∉ words) :
    ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [] :=
  (representation.active wordsNonempty nilNotMem).fiber_nonempty

/-- The choice-independent arithmetic state at a represented nonterminal
node. -/
def state (representation : TailRepresentation terminals stem words)
    (wordsNonempty : words.Nonempty) (nilNotMem : [] ∉ words) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext
        (representation.fiberExists wordsNonempty nilNotMem)) :=
  (representation.active wordsNonempty nilNotMem).state
    (representation.fiberExists wordsNonempty nilNotMem)

@[simp]
theorem state_word (representation : TailRepresentation terminals stem words)
    (wordsNonempty : words.Nonempty) (nilNotMem : [] ∉ words) :
    (representation.state wordsNonempty nilNotMem).word = stem := rfl

end CanonicalRootFiber.TailRepresentation

/-- An actual nonterminal canonical trie node whose arithmetic state is not
in candidate mode. -/
structure CanonicalForcedNode {key : DecoratedRootKey}
    (terminals : Finset (CanonicalRootFiber key))
    (stem : List Nat) (words : Finset (List Nat)) where
  representation :
    CanonicalRootFiber.TailRepresentation terminals stem words
  wordsNonempty : words.Nonempty
  nilNotMem : [] ∉ words
  forcedMode :
    ¬(representation.state wordsNonempty nilNotMem).InCandidateMode

namespace CanonicalForcedNode

variable {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

/-- The canonical active-prefix proof carried by the represented node. -/
def active (node : CanonicalForcedNode terminals stem words) :
    CanonicalProperPrefix key stem :=
  node.representation.active node.wordsNonempty node.nilNotMem

/-- The exact fiber is nonempty at a canonical forced node. -/
def fiberExists (node : CanonicalForcedNode terminals stem words) :
    ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [] :=
  node.representation.fiberExists node.wordsNonempty node.nilNotMem

/-- The choice-independent arithmetic state at the node. -/
def state (node : CanonicalForcedNode terminals stem words) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext node.fiberExists) :=
  node.representation.state node.wordsNonempty node.nilNotMem

@[simp]
theorem state_word (node : CanonicalForcedNode terminals stem words) :
    node.state.word = stem := rfl

/-- The actual child labels of the represented trie node. -/
def children (_node : CanonicalForcedNode terminals stem words) : Finset Nat :=
  PrefixTree.wordHeads words

/-- The real value of the rational arithmetic threshold at the node. -/
def realTau (node : CanonicalForcedNode terminals stem words) : Real :=
  ((tau node.state.current : Rat) : Real)

/-- Actual children which return to candidate mode after one forced step. -/
def exits (node : CanonicalForcedNode terminals stem words) : Finset Nat :=
  node.children.filter fun p => rhoNext node.realTau (p : Real) < 1

/-- Actual children which remain in forced mode after one forced step. -/
def continuing (node : CanonicalForcedNode terminals stem words) : Finset Nat :=
  node.children.filter fun p => 1 <= rhoNext node.realTau (p : Real)

theorem mem_exits_iff (node : CanonicalForcedNode terminals stem words)
    {p : Nat} :
    p ∈ node.exits ↔
      p ∈ node.children ∧ rhoNext node.realTau (p : Real) < 1 := by
  simp [exits]

theorem mem_continuing_iff
    (node : CanonicalForcedNode terminals stem words) {p : Nat} :
    p ∈ node.continuing ↔
      p ∈ node.children ∧ 1 <= rhoNext node.realTau (p : Real) := by
  simp [continuing]

/-- The two recurrence cases cover exactly the actual child heads. -/
theorem children_eq_exits_union_continuing
    (node : CanonicalForcedNode terminals stem words) :
    node.children = node.exits ∪ node.continuing := by
  ext p
  constructor
  · intro hp
    by_cases hexit : rhoNext node.realTau (p : Real) < 1
    · exact Finset.mem_union.mpr <| Or.inl <|
        node.mem_exits_iff.mpr ⟨hp, hexit⟩
    · exact Finset.mem_union.mpr <| Or.inr <|
        node.mem_continuing_iff.mpr ⟨hp, le_of_not_gt hexit⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hexit | hcontinuing
    · exact (node.mem_exits_iff.mp hexit).1
    · exact (node.mem_continuing_iff.mp hcontinuing).1

/-- The strict and weak recurrence cases are disjoint. -/
theorem exits_disjoint_continuing
    (node : CanonicalForcedNode terminals stem words) :
    Disjoint node.exits node.continuing := by
  rw [Finset.disjoint_left]
  intro p hexit hcontinuing
  exact (not_lt_of_ge (node.mem_continuing_iff.mp hcontinuing).2)
    (node.mem_exits_iff.mp hexit).2

/-- Every actual head is an eligible prime extension of the canonical state. -/
theorem eligibleChildPrime
    (node : CanonicalForcedNode terminals stem words) {p : Nat}
    (hp : p ∈ node.children) : node.state.EligibleChildPrime p := by
  obtain ⟨next, _hterminal⟩ :=
    node.representation.nextLabel_of_mem_wordHeads hp
  exact next.eligibleChildPrime node.fiberExists node.active

theorem child_prime (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) : p.Prime :=
  (node.eligibleChildPrime hp).prime

theorem child_frontier_lt
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) : node.state.frontier < p :=
  (node.eligibleChildPrime hp).frontier_lt

/-- Failure of candidate mode is the forced range inequality. -/
theorem tau_le_frontier_rat
    (node : CanonicalForcedNode terminals stem words) :
    tau node.state.current <= (node.state.frontier : Rat) := by
  exact not_lt.mp node.forcedMode

theorem realTau_le_frontier
    (node : CanonicalForcedNode terminals stem words) :
    node.realTau <= (node.state.frontier : Real) := by
  unfold realTau
  exact_mod_cast node.tau_le_frontier_rat

/-- Every actual child of a forced canonical node is in the forced prime
range at its parent. -/
theorem isForcedPrime
    (node : CanonicalForcedNode terminals stem words) {p : Nat}
    (hp : p ∈ node.children) : node.state.IsForcedPrime p := by
  rw [node.state.isForcedPrime_iff_tau_lt]
  exact node.tau_le_frontier_rat.trans_lt (by
    exact_mod_cast node.child_frontier_lt hp)

/-- The arithmetic threshold at a weird node is at least one. -/
theorem one_le_realTau
    (node : CanonicalForcedNode terminals stem words) : 1 <= node.realTau := by
  have htau : (1 : Rat) <= tau node.state.current :=
    (show (1 : Rat) < 2 by norm_num).trans node.state.weird.tau_gt_two |>.le
  unfold realTau
  exact_mod_cast htau

/-- A forced node has a frontier at least two. -/
theorem two_le_frontier
    (node : CanonicalForcedNode terminals stem words) :
    2 <= node.state.frontier := by
  have htwo : (2 : Rat) < (node.state.frontier : Rat) :=
    node.state.weird.tau_gt_two.trans_le node.tau_le_frontier_rat
  exact_mod_cast htwo.le

/-- The divisor sum used as the forced potential parameter is positive. -/
theorem one_le_sigma
    (node : CanonicalForcedNode terminals stem words) :
    1 <= sigma node.state.current := by
  have hsigma : 0 < sigma node.state.current := by
    simpa [sigma] using ArithmeticFunction.sigma_pos 1 node.state.current
      node.state.weird.1.1.ne'
  omega

/-- Choose an actual next-label witness from the tail representation. -/
def nextLabelWitness (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    CanonicalNextLabelWitness key stem p :=
  Classical.choose (node.representation.nextLabel_of_mem_wordHeads hp)

theorem nextLabelWitness_terminal_mem
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    (node.nextLabelWitness hp).terminal ∈ terminals :=
  Classical.choose_spec (node.representation.nextLabel_of_mem_wordHeads hp)

/-- An actual child of a forced node cannot already be terminal. A terminal
next label is a candidate hit, which contradicts the forced range. -/
theorem nextLabel_isProper
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    stem ++ [p] ≠ (node.nextLabelWitness hp).terminal.word := by
  intro hterminal
  have hcandidate : node.state.IsCandidatePrime p :=
    (node.nextLabelWitness hp).isCandidatePrime node.fiberExists node.active
      hterminal
  have hpLeTau : (p : Rat) <= tau node.state.current :=
    (node.state.isCandidatePrime_iff_le_tau p).mp hcandidate
  have htauLtP : tau node.state.current < (p : Rat) :=
    (node.state.isForcedPrime_iff_tau_lt p).mp (node.isForcedPrime hp)
  exact (not_lt_of_ge hpLeTau) htauLtP

/-- The actual canonical child prefix below a forced node. -/
def childActive (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    CanonicalProperPrefix key (stem ++ [p]) :=
  (node.nextLabelWitness hp).childPrefix (node.nextLabel_isProper hp)

/-- The choice-independent state at the actual canonical child. -/
def childState (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext node.fiberExists) :=
  (node.childActive hp).state node.fiberExists

/-- Arithmetic forced extension is exactly the actual canonical child state. -/
theorem forcedChild_eq_childState
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    node.state.forcedChild p (node.eligibleChildPrime hp)
        (node.isForcedPrime hp) =
      node.childState hp := by
  simpa [ArithmeticTreeState.forcedChild, childState, childActive, state,
    active, fiberExists, CanonicalRootFiber.TailRepresentation.state,
    CanonicalRootFiber.TailRepresentation.active,
    CanonicalRootFiber.TailRepresentation.fiberExists] using
    (node.nextLabelWitness hp).extendWithWeird_eq_childState
      node.fiberExists node.active (node.nextLabel_isProper hp)

/-- Real casting of the exact forced threshold recurrence. -/
theorem realTau_forcedChild
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    let eligible := node.eligibleChildPrime hp
    let forced := node.isForcedPrime hp
    ((tau (node.state.forcedChild p eligible forced).current : Rat) : Real) =
      forcedChildTau node.realTau (p : Real) := by
  dsimp only
  rw [node.state.tau_forcedChild]
  norm_num [realTau, forcedChildTau]

/-- The exact recurrence identifies return to candidate mode with
`rhoNext < 1`. -/
theorem forcedChild_inCandidateMode_iff
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    let eligible := node.eligibleChildPrime hp
    let forced := node.isForcedPrime hp
    (node.state.forcedChild p eligible forced).InCandidateMode ↔
      rhoNext node.realTau (p : Real) < 1 := by
  dsimp only
  let child := node.state.forcedChild p (node.eligibleChildPrime hp)
    (node.isForcedPrime hp)
  have htauPos : 0 < node.realTau := zero_lt_one.trans_le node.one_le_realTau
  have htauLt : node.realTau < (p : Real) := by
    unfold realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp (node.isForcedPrime hp))
  have hchildTauPos : 0 < forcedChildTau node.realTau (p : Real) := by
    rw [← node.realTau_forcedChild hp]
    have hpositive : (0 : Rat) < tau child.current :=
      (by norm_num : (0 : Rat) < 2).trans child.weird.tau_gt_two
    exact_mod_cast hpositive
  have hrho :
      (p : Real) / forcedChildTau node.realTau (p : Real) =
        rhoNext node.realTau (p : Real) :=
    frontier_div_forcedChildTau htauPos htauLt
  constructor
  · intro hcandidate
    have hcandidateRat : (p : Rat) < tau child.current := by
      simpa only [ArithmeticTreeState.InCandidateMode,
        ArithmeticTreeState.forcedChild_frontier] using hcandidate
    have hcandidateReal :
        (p : Real) < forcedChildTau node.realTau (p : Real) := by
      rw [← node.realTau_forcedChild hp]
      exact_mod_cast hcandidateRat
    rw [← hrho]
    exact (div_lt_one hchildTauPos).2 hcandidateReal
  · intro hexit
    have hdiv :
        (p : Real) / forcedChildTau node.realTau (p : Real) < 1 := by
      rwa [hrho]
    have hcandidateReal :
        (p : Real) < forcedChildTau node.realTau (p : Real) :=
      (div_lt_one hchildTauPos).1 hdiv
    have hcandidateRat : (p : Rat) < tau child.current := by
      have hcandidateCast :
          (p : Real) < ((tau child.current : Rat) : Real) := by
        rw [node.realTau_forcedChild hp]
        exact hcandidateReal
      exact_mod_cast hcandidateCast
    simpa only [ArithmeticTreeState.InCandidateMode,
      ArithmeticTreeState.forcedChild_frontier] using hcandidateRat

/-- An exit-labelled actual child is in candidate mode. -/
theorem exit_child_inCandidateMode
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.exits) :
    (node.childState (node.mem_exits_iff.mp hp).1).InCandidateMode := by
  let hpChildren := (node.mem_exits_iff.mp hp).1
  rw [← node.forcedChild_eq_childState hpChildren]
  exact (node.forcedChild_inCandidateMode_iff hpChildren).2
    (node.mem_exits_iff.mp hp).2

/-- A continuing actual child remains outside candidate mode. -/
theorem continuing_child_not_inCandidateMode
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.continuing) :
    ¬(node.childState (node.mem_continuing_iff.mp hp).1).InCandidateMode := by
  let hpChildren := (node.mem_continuing_iff.mp hp).1
  intro hcandidate
  have hforcedChildCandidate :
      (node.state.forcedChild p (node.eligibleChildPrime hpChildren)
        (node.isForcedPrime hpChildren)).InCandidateMode := by
    rw [node.forcedChild_eq_childState hpChildren]
    exact hcandidate
  exact (not_lt_of_ge (node.mem_continuing_iff.mp hp).2)
    ((node.forcedChild_inCandidateMode_iff hpChildren).mp
      hforcedChildCandidate)

/-- The recurrence split is a `ForcedStartPartition` on the actual canonical
child heads. -/
def forcedStartPartition
    (node : CanonicalForcedNode terminals stem words) :
    ForcedStartPartition node.realTau node.children node.exits node.continuing where
  cover := node.children_eq_exits_union_continuing
  disjoint := node.exits_disjoint_continuing
  exit_prime := fun p hp => node.child_prime (node.mem_exits_iff.mp hp).1
  exit_above := fun p hp =>
    node.realTau_le_frontier.trans_lt (by
      exact_mod_cast node.child_frontier_lt (node.mem_exits_iff.mp hp).1)
  exit_returns := fun p hp => (node.mem_exits_iff.mp hp).2
  continuing_prime := fun p hp =>
    node.child_prime (node.mem_continuing_iff.mp hp).1
  continuing_above := fun p hp =>
    node.realTau_le_frontier.trans_lt (by
      exact_mod_cast node.child_frontier_lt
        (node.mem_continuing_iff.mp hp).1)
  continuing_stays := fun p hp => (node.mem_continuing_iff.mp hp).2

/-- A selected global threshold below the node frontier transports all three
logarithmic inequalities needed by a forced boundary. -/
theorem selected_log_thresholds
    (node : CanonicalForcedNode terminals stem words)
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (hthreshold : selection.T <= node.state.frontier) :
    1 <= Real.log (2 * (node.state.frontier : Real)) ∧
      8 * Real.exp (2 * selection.a) *
          matched.estimate.tailConstant selection.a <=
        Real.log (2 * (node.state.frontier : Real)) ∧
      selection.K + matched.estimate.H + 1 <=
        Real.log (2 * (node.state.frontier : Real)) := by
  have harg :
      (2 : Real) * selection.T <= 2 * (node.state.frontier : Real) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hthreshold
  have hpositive : (0 : Real) < 2 * selection.T := by
    have hTpositive : (0 : Real) < selection.T := by
      have hTpositiveNat : 0 < selection.T :=
        (by omega : 0 < 2).trans_le selection.T_two_le
      exact_mod_cast hTpositiveNat
    positivity
  have hlog : Real.log (2 * (selection.T : Real)) <=
      Real.log (2 * (node.state.frontier : Real)) :=
    Real.log_le_log hpositive harg
  exact ⟨selection.log_one.trans hlog,
    selection.log_continuing.trans hlog,
    selection.log_candidate_exit.trans hlog⟩

/-- Construct the concrete forced-boundary witness for an actual canonical
node. All child classification, arithmetic, and scalar threshold fields are
derived. The remaining arguments are precisely the three budget identities. -/
def toForcedBoundaryWitness
    (node : CanonicalForcedNode terminals stem words)
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (budget : List Nat -> Real)
    (hthreshold : selection.T <= node.state.frontier)
    (exitBudget : forall p, p ∈ node.exits ->
      budget (stem ++ [p]) =
        packagedCandidateTerminalPotential matched.estimate selection.K
          (sigma node.state.current) p)
    (continuingBudget : forall p, p ∈ node.continuing ->
      budget (stem ++ [p]) =
        forcedChildPotential selection.A selection.a
          (sigma node.state.current) node.realTau p)
    (parentBudget : budget stem =
      forcedW selection.A selection.a (sigma node.state.current : Real)
        node.realTau (node.state.frontier : Real)) :
    ForcedBoundaryWitness matched.estimate budget stem node.children where
  A := selection.A
  a := selection.a
  tau := node.realTau
  K := selection.K
  sigmaValue := sigma node.state.current
  frontier := node.state.frontier
  exits := node.exits
  continuing := node.continuing
  children_eq := node.children_eq_exits_union_continuing
  disjoint := node.exits_disjoint_continuing
  A_nonneg := selection.A_nonneg
  a_pos := selection.a_pos
  sigma_pos := node.one_le_sigma
  tau_one_le := node.one_le_realTau
  forced_range := node.realTau_le_frontier
  frontier_two_le := node.two_le_frontier
  log_one_le := (node.selected_log_thresholds selection hthreshold).1
  continuing_threshold :=
    (node.selected_log_thresholds selection hthreshold).2.1
  A_threshold := selection.A_exit_threshold
  K_gt_H := selection.K_gt_H
  candidate_threshold :=
    (node.selected_log_thresholds selection hthreshold).2.2
  exit_prime := fun _p hp => node.child_prime (node.mem_exits_iff.mp hp).1
  exit_gt := fun _p hp => node.child_frontier_lt (node.mem_exits_iff.mp hp).1
  exit_condition := fun _p hp => (node.mem_exits_iff.mp hp).2
  continuing_prime := fun _p hp =>
    node.child_prime (node.mem_continuing_iff.mp hp).1
  continuing_gt := fun _p hp =>
    node.child_frontier_lt (node.mem_continuing_iff.mp hp).1
  continuing_condition := fun _p hp => (node.mem_continuing_iff.mp hp).2
  exit_budget := exitBudget
  continuing_budget := continuingBudget
  parent_budget := parentBudget

end CanonicalForcedNode

end

end LeanProofs.E469.Main
