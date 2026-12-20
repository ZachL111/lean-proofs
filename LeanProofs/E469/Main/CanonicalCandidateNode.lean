-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalCandidateNode.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalGlobalBoundary

/-!
# Canonical candidate nodes

This module relates the actual child heads of a represented high candidate
node to the complete finite candidate scan and to the exact forced-start
partition. It then reduces construction of a selected candidate witness to
the remaining scan-cost and first-return predicate interfaces.
-/

namespace LeanProofs.E469.Main

noncomputable section

attribute [local instance] Classical.propDecidable

/-- An actual represented canonical node in high-frontier candidate mode. -/
structure CanonicalCandidateNode
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey}
    (terminals : Finset (CanonicalRootFiber key))
    (stem : List Nat) (words : Finset (List Nat)) where
  representation :
    CanonicalRootFiber.TailRepresentation terminals stem words
  wordsNonempty : words.Nonempty
  nilNotMem : [] ∉ words
  candidateMode :
    (representation.state wordsNonempty nilNotMem).InCandidateMode
  tauThreshold : (selection.T : Real) <=
    ((tau (representation.state wordsNonempty nilNotMem).current : Rat) : Real)

namespace CanonicalCandidateNode

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}
  {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

def active (node : CanonicalCandidateNode selection terminals stem words) :
    CanonicalProperPrefix key stem :=
  node.representation.active node.wordsNonempty node.nilNotMem

def fiberExists
    (node : CanonicalCandidateNode selection terminals stem words) :
    ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [] :=
  node.representation.fiberExists node.wordsNonempty node.nilNotMem

def state (node : CanonicalCandidateNode selection terminals stem words) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext node.fiberExists) :=
  node.representation.state node.wordsNonempty node.nilNotMem

def children
    (_node : CanonicalCandidateNode selection terminals stem words) :
    Finset Nat :=
  PrefixTree.wordHeads words

def realTau
    (node : CanonicalCandidateNode selection terminals stem words) : Real :=
  ((tau node.state.current : Rat) : Real)

def candidateChildren
    (node : CanonicalCandidateNode selection terminals stem words) :
    Finset Nat :=
  node.children.filter node.state.IsCandidatePrime

def forcedStarts
    (node : CanonicalCandidateNode selection terminals stem words) :
    Finset Nat :=
  node.children.filter node.state.IsForcedPrime

def immediateExits
    (node : CanonicalCandidateNode selection terminals stem words) :
    Finset Nat :=
  node.forcedStarts.filter fun p => rhoNext node.realTau (p : Real) < 1

def continuingStarts
    (node : CanonicalCandidateNode selection terminals stem words) :
    Finset Nat :=
  node.forcedStarts.filter fun p => 1 <= rhoNext node.realTau (p : Real)

theorem mem_candidateChildren_iff
    (node : CanonicalCandidateNode selection terminals stem words) {p : Nat} :
    p ∈ node.candidateChildren ↔
      p ∈ node.children ∧ node.state.IsCandidatePrime p := by
  simp [candidateChildren]

theorem mem_forcedStarts_iff
    (node : CanonicalCandidateNode selection terminals stem words) {p : Nat} :
    p ∈ node.forcedStarts ↔
      p ∈ node.children ∧ node.state.IsForcedPrime p := by
  simp [forcedStarts]

theorem mem_immediateExits_iff
    (node : CanonicalCandidateNode selection terminals stem words) {p : Nat} :
    p ∈ node.immediateExits ↔
      p ∈ node.forcedStarts ∧ rhoNext node.realTau (p : Real) < 1 := by
  simp [immediateExits]

theorem mem_continuingStarts_iff
    (node : CanonicalCandidateNode selection terminals stem words) {p : Nat} :
    p ∈ node.continuingStarts ↔
      p ∈ node.forcedStarts ∧
        1 <= rhoNext node.realTau (p : Real) := by
  simp [continuingStarts]

theorem eligibleChildPrime
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    node.state.EligibleChildPrime p := by
  obtain ⟨next, _hterminal⟩ :=
    node.representation.nextLabel_of_mem_wordHeads hp
  exact next.eligibleChildPrime node.fiberExists node.active

theorem children_eq_candidate_union_forced
    (node : CanonicalCandidateNode selection terminals stem words) :
    node.children = node.candidateChildren ∪ node.forcedStarts := by
  ext p
  constructor
  · intro hp
    rcases node.state.candidatePrime_or_forcedPrime p with hcandidate | hforced
    · exact Finset.mem_union.mpr <| Or.inl <|
        node.mem_candidateChildren_iff.mpr ⟨hp, hcandidate⟩
    · exact Finset.mem_union.mpr <| Or.inr <|
        node.mem_forcedStarts_iff.mpr ⟨hp, hforced⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hcandidate | hforced
    · exact (node.mem_candidateChildren_iff.mp hcandidate).1
    · exact (node.mem_forcedStarts_iff.mp hforced).1

theorem forcedStarts_eq_exits_union_continuing
    (node : CanonicalCandidateNode selection terminals stem words) :
    node.forcedStarts = node.immediateExits ∪ node.continuingStarts := by
  ext p
  constructor
  · intro hp
    by_cases hexit : rhoNext node.realTau (p : Real) < 1
    · exact Finset.mem_union.mpr <| Or.inl <|
        node.mem_immediateExits_iff.mpr ⟨hp, hexit⟩
    · exact Finset.mem_union.mpr <| Or.inr <|
        node.mem_continuingStarts_iff.mpr ⟨hp, le_of_not_gt hexit⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hexit | hcontinuing
    · exact (node.mem_immediateExits_iff.mp hexit).1
    · exact (node.mem_continuingStarts_iff.mp hcontinuing).1

theorem exits_disjoint_continuing
    (node : CanonicalCandidateNode selection terminals stem words) :
    Disjoint node.immediateExits node.continuingStarts := by
  rw [Finset.disjoint_left]
  intro p hexit hcontinuing
  exact (not_lt_of_ge (node.mem_continuingStarts_iff.mp hcontinuing).2)
    (node.mem_immediateExits_iff.mp hexit).2

/-- Every actual candidate-range head belongs to the complete scan. -/
theorem candidateChildren_subset_completeScan
    (node : CanonicalCandidateNode selection terminals stem words) :
    node.candidateChildren ⊆ node.state.completeCandidateScan.eligibleFinset := by
  intro p hp
  have hdata := node.mem_candidateChildren_iff.mp hp
  exact (node.state.completeCandidateScan.mem_eligibleFinset_iff_of_complete
    node.state.completeCandidateScan_complete).mpr
      ⟨node.eligibleChildPrime hdata.1, hdata.2⟩

/-- The complete high-candidate scan reaches frontier two even when its
parent is the sentinel-one root. -/
theorem finalFrontier_two_le
    (node : CanonicalCandidateNode selection terminals stem words) :
    2 <= finalPrimeFrontier node.state.frontier
      node.state.completeCandidateScan.primes := by
  by_cases hfrontier : 2 <= node.state.frontier
  · exact hfrontier.trans
      (ArithmeticTreeState.IsConsecutivePrimePath.start_le_finalPrimeFrontier
        node.state.completeCandidateScan.consecutive)
  · have hfrontierLt : node.state.frontier < 2 := Nat.lt_of_not_ge hfrontier
    have htwoLeTReal : (2 : Real) <= selection.T := by
      exact_mod_cast selection.T_two_le
    have htwoLeTauReal :
        (2 : Real) <= ((tau node.state.current : Rat) : Real) :=
      htwoLeTReal.trans node.tauThreshold
    have htwoLeTauRat : (2 : Rat) <= tau node.state.current := by
      exact_mod_cast htwoLeTauReal
    have hcandidate : node.state.IsCandidatePrime 2 :=
      (node.state.isCandidatePrime_iff_le_tau 2).mpr htwoLeTauRat
    have hmem : 2 ∈ node.state.completeCandidateScan.primes := by
      exact node.state.mem_candidatePrimeList.mpr
        ⟨Nat.prime_two, hfrontierLt, hcandidate⟩
    exact
      ArithmeticTreeState.IsConsecutivePrimePath.member_le_finalPrimeFrontier
        node.state.completeCandidateScan.consecutive hmem

theorem completeScan_disjoint_forcedStarts
    (node : CanonicalCandidateNode selection terminals stem words) :
    Disjoint node.state.completeCandidateScan.eligibleFinset node.forcedStarts := by
  rw [Finset.disjoint_left]
  intro p hscan hforced
  have hcandidate :=
    (node.state.completeCandidateScan.mem_eligibleFinset_iff_of_complete
      node.state.completeCandidateScan_complete).mp hscan |>.2
  have hforcedRange := (node.mem_forcedStarts_iff.mp hforced).2
  have hpLeTau :=
    (node.state.isCandidatePrime_iff_le_tau p).mp hcandidate
  have htauLtP :=
    (node.state.isForcedPrime_iff_tau_lt p).mp hforcedRange
  exact (not_lt_of_ge hpLeTau) htauLtP

theorem completeScan_disjoint_excursions
    (node : CanonicalCandidateNode selection terminals stem words) :
    Disjoint node.state.completeCandidateScan.eligibleFinset
      (node.immediateExits ∪ node.continuingStarts) := by
  rw [← node.forcedStarts_eq_exits_union_continuing]
  exact node.completeScan_disjoint_forcedStarts

theorem children_subset_scan_union_excursions
    (node : CanonicalCandidateNode selection terminals stem words) :
    node.children ⊆
      node.state.completeCandidateScan.eligibleFinset ∪
        (node.immediateExits ∪ node.continuingStarts) := by
  intro p hp
  rw [node.children_eq_candidate_union_forced] at hp
  rcases Finset.mem_union.mp hp with hcandidate | hforced
  · exact Finset.mem_union.mpr <| Or.inl <|
      node.candidateChildren_subset_completeScan hcandidate
  · apply Finset.mem_union.mpr
    apply Or.inr
    rw [← node.forcedStarts_eq_exits_union_continuing]
    exact hforced

theorem immediateExit_eligible
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.immediateExits) :
    node.state.EligibleChildPrime p :=
  node.eligibleChildPrime
    (node.mem_forcedStarts_iff.mp
      (node.mem_immediateExits_iff.mp hp).1).1

theorem immediateExit_forced
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.immediateExits) :
    node.state.IsForcedPrime p :=
  (node.mem_forcedStarts_iff.mp
    (node.mem_immediateExits_iff.mp hp).1).2

theorem continuingStart_eligible
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.continuingStarts) :
    node.state.EligibleChildPrime p :=
  node.eligibleChildPrime
    (node.mem_forcedStarts_iff.mp
      (node.mem_continuingStarts_iff.mp hp).1).1

theorem continuingStart_forced
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.continuingStarts) :
    node.state.IsForcedPrime p :=
  (node.mem_forcedStarts_iff.mp
    (node.mem_continuingStarts_iff.mp hp).1).2

theorem tau_threshold
    (node : CanonicalCandidateNode selection terminals stem words) :
    (selection.T : Real) <= node.realTau := by
  exact node.tauThreshold

def forcedStartPartition
    (node : CanonicalCandidateNode selection terminals stem words) :
    ForcedStartPartition node.realTau node.forcedStarts
      node.immediateExits node.continuingStarts where
  cover := node.forcedStarts_eq_exits_union_continuing
  disjoint := node.exits_disjoint_continuing
  exit_prime := fun _p hp => (node.immediateExit_eligible hp).prime
  exit_above := fun p hp => by
    unfold realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp
        (node.immediateExit_forced hp))
  exit_returns := fun _p hp => (node.mem_immediateExits_iff.mp hp).2
  continuing_prime := fun _p hp => (node.continuingStart_eligible hp).prime
  continuing_above := fun p hp => by
    unfold realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp
        (node.continuingStart_forced hp))
  continuing_stays := fun _p hp => (node.mem_continuingStarts_iff.mp hp).2

/-- The same partition in the exact union-indexed form consumed by
`SelectedCandidateBoundaryWitness`. -/
def selectedForcedStartPartition
    (node : CanonicalCandidateNode selection terminals stem words) :
    ForcedStartPartition node.realTau
      (node.immediateExits ∪ node.continuingStarts)
      node.immediateExits node.continuingStarts where
  cover := rfl
  disjoint := node.exits_disjoint_continuing
  exit_prime := fun _p hp => (node.immediateExit_eligible hp).prime
  exit_above := fun p hp => by
    unfold realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp
        (node.immediateExit_forced hp))
  exit_returns := fun _p hp => (node.mem_immediateExits_iff.mp hp).2
  continuing_prime := fun _p hp => (node.continuingStart_eligible hp).prime
  continuing_above := fun p hp => by
    unfold realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp
        (node.continuingStart_forced hp))
  continuing_stays := fun _p hp => (node.mem_continuingStarts_iff.mp hp).2

/-! ## Canonical forced-start children -/

def nextLabelWitness
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    CanonicalNextLabelWitness key stem p :=
  Classical.choose (node.representation.nextLabel_of_mem_wordHeads hp)

theorem forcedNextLabel_isProper
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    stem ++ [p] ≠ (node.nextLabelWitness hp).terminal.word := by
  intro hterminal
  have hcandidate : node.state.IsCandidatePrime p :=
    (node.nextLabelWitness hp).isCandidatePrime node.fiberExists node.active
      hterminal
  have hpLeTau := (node.state.isCandidatePrime_iff_le_tau p).mp hcandidate
  have htauLtP := (node.state.isForcedPrime_iff_tau_lt p).mp hforced
  exact (not_lt_of_ge hpLeTau) htauLtP

def forcedChildActive
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    CanonicalProperPrefix key (stem ++ [p]) :=
  (node.nextLabelWitness hp).childPrefix
    (node.forcedNextLabel_isProper hp hforced)

def forcedChildState
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext node.fiberExists) :=
  (node.forcedChildActive hp hforced).state node.fiberExists

theorem forcedChild_eq_canonicalChildState
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    node.state.forcedChild p (node.eligibleChildPrime hp) hforced =
      node.forcedChildState hp hforced := by
  simpa [ArithmeticTreeState.forcedChild, forcedChildState,
    forcedChildActive, state, active, fiberExists,
    CanonicalRootFiber.TailRepresentation.state,
    CanonicalRootFiber.TailRepresentation.active,
    CanonicalRootFiber.TailRepresentation.fiberExists] using
    (node.nextLabelWitness hp).extendWithWeird_eq_childState node.fiberExists
      node.active (node.forcedNextLabel_isProper hp hforced)

theorem realTau_forcedChild
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    ((tau (node.forcedChildState hp hforced).current : Rat) : Real) =
      forcedChildTau node.realTau (p : Real) := by
  have htau := node.state.tau_forcedChild (node.eligibleChildPrime hp) hforced
  rw [node.forcedChild_eq_canonicalChildState hp hforced] at htau
  unfold realTau forcedChildTau
  exact_mod_cast htau

@[simp]
theorem forcedChildState_frontier
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    (node.forcedChildState hp hforced).frontier = p := by
  rw [← node.forcedChild_eq_canonicalChildState hp hforced]
  exact node.state.forcedChild_frontier p (node.eligibleChildPrime hp) hforced

@[simp]
theorem canonicalNodeCurrent_forcedChild
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    canonicalNodeCurrent key (stem ++ [p]) =
      (node.forcedChildState hp hforced).current := rfl

theorem forcedChild_inCandidateMode_iff
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    (node.forcedChildState hp hforced).InCandidateMode ↔
      rhoNext node.realTau (p : Real) < 1 := by
  have htauPos : 0 < node.realTau := by
    unfold realTau
    exact_mod_cast (show (0 : Rat) < tau node.state.current from
      (by norm_num : (0 : Rat) < 2).trans node.state.weird.tau_gt_two)
  have htauLt : node.realTau < (p : Real) := by
    unfold realTau
    exact_mod_cast (node.state.isForcedPrime_iff_tau_lt p).mp hforced
  have hchildTauPos : 0 < forcedChildTau node.realTau (p : Real) := by
    rw [← node.realTau_forcedChild hp hforced]
    exact_mod_cast (show (0 : Rat) < tau (node.forcedChildState hp hforced).current
      from (by norm_num : (0 : Rat) < 2).trans
        (node.forcedChildState hp hforced).weird.tau_gt_two)
  have hrho := frontier_div_forcedChildTau htauPos htauLt
  constructor
  · intro hcandidate
    have hcandidateRat :
        (p : Rat) < tau (node.forcedChildState hp hforced).current := by
      simpa only [ArithmeticTreeState.InCandidateMode,
        node.forcedChildState_frontier hp hforced] using hcandidate
    have hcandidateReal :
        (p : Real) < forcedChildTau node.realTau (p : Real) := by
      rw [← node.realTau_forcedChild hp hforced]
      exact_mod_cast hcandidateRat
    rw [← hrho]
    exact (div_lt_one hchildTauPos).2 hcandidateReal
  · intro hexit
    have hdiv : (p : Real) / forcedChildTau node.realTau (p : Real) < 1 := by
      rwa [hrho]
    have hcandidateReal := (div_lt_one hchildTauPos).1 hdiv
    have hcandidateRat :
        (p : Rat) < tau (node.forcedChildState hp hforced).current := by
      have hcast : (p : Real) <
          ((tau (node.forcedChildState hp hforced).current : Rat) : Real) := by
        rw [node.realTau_forcedChild hp hforced]
        exact hcandidateReal
      exact_mod_cast hcast
    simpa only [ArithmeticTreeState.InCandidateMode,
      node.forcedChildState_frontier hp hforced] using hcandidateRat

/-! ## Global candidate budget identities -/

theorem global_parent_budget
    (node : CanonicalCandidateNode selection terminals stem words)
    (fallback : DecoratedRootKey -> List Nat -> Real) :
    canonicalSelectedBudget selection fallback key stem =
      (finiteCandidateFrontier (Real.log (sigma node.state.current : Real))
        selection.K node.state.frontier).potential := by
  have hactive : CanonicalProperPrefix key stem := node.active
  have hthreshold : (selection.T : Real) <=
      canonicalNodeRealTau key stem := by
    exact node.tauThreshold
  have hcandidate : canonicalNodeInCandidateMode key stem := by
    exact node.active.canonicalNodeInCandidateMode_iff.mpr node.candidateMode
  rw [CanonicalSelectedBudget.eq_candidate_of_active_of_tau_threshold_of_candidate
    selection fallback hactive hthreshold hcandidate]
  rfl

theorem threshold_le_forcedChild_frontier
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (_hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    selection.T <= canonicalNodeFrontier (stem ++ [p]) := by
  rw [canonicalNodeFrontier, artificialFrontier_append_singleton]
  have htauLtP : node.realTau < (p : Real) := by
    unfold realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp hforced)
  have hTleP : (selection.T : Real) <= (p : Real) :=
    node.tau_threshold.trans htauLtP.le
  exact_mod_cast hTleP

theorem sigma_forcedChildState
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    sigma (node.forcedChildState hp hforced).current =
      sigma node.state.current * (p + 1) := by
  have hsigma := node.state.sigma_forcedChild
    (node.eligibleChildPrime hp) hforced
  rw [node.forcedChild_eq_canonicalChildState hp hforced] at hsigma
  exact hsigma

theorem global_immediateExit_budget
    (node : CanonicalCandidateNode selection terminals stem words)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    {p : Nat} (hp : p ∈ node.immediateExits) :
    canonicalSelectedBudget selection fallback key (stem ++ [p]) =
      packagedCandidateTerminalPotential matched.estimate selection.K
        (sigma node.state.current) p := by
  let hforcedMem := (node.mem_immediateExits_iff.mp hp).1
  let hpChildren := (node.mem_forcedStarts_iff.mp hforcedMem).1
  let hforced := (node.mem_forcedStarts_iff.mp hforcedMem).2
  have hactive : CanonicalProperPrefix key (stem ++ [p]) :=
    node.forcedChildActive hpChildren hforced
  have hthreshold :=
    node.threshold_le_forcedChild_frontier hpChildren hforced
  have hcandidate : canonicalNodeInCandidateMode key (stem ++ [p]) := by
    rw [hactive.canonicalNodeInCandidateMode_iff]
    exact (node.forcedChild_inCandidateMode_iff hpChildren hforced).mpr
      (node.mem_immediateExits_iff.mp hp).2
  rw [CanonicalSelectedBudget.eq_candidate_of_active_of_threshold_of_candidate
    selection fallback hactive hthreshold hcandidate]
  rw [packagedCandidateTerminalPotential_eq_finite
    matched.estimate matched.agreement]
  unfold canonicalCandidateBudget finiteCandidateTerminalPotential
  rw [node.canonicalNodeCurrent_forcedChild hpChildren hforced,
    canonicalNodeFrontier, artificialFrontier_append_singleton]
  rw [node.sigma_forcedChildState hpChildren hforced]

theorem global_continuingStart_budget
    (node : CanonicalCandidateNode selection terminals stem words)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    {p : Nat} (hp : p ∈ node.continuingStarts) :
    canonicalSelectedBudget selection fallback key (stem ++ [p]) =
      forcedChildPotential selection.A selection.a
        (sigma node.state.current) node.realTau p := by
  let hforcedMem := (node.mem_continuingStarts_iff.mp hp).1
  let hpChildren := (node.mem_forcedStarts_iff.mp hforcedMem).1
  let hforced := (node.mem_forcedStarts_iff.mp hforcedMem).2
  have hactive : CanonicalProperPrefix key (stem ++ [p]) :=
    node.forcedChildActive hpChildren hforced
  have hthreshold :=
    node.threshold_le_forcedChild_frontier hpChildren hforced
  have hnotCandidate : ¬canonicalNodeInCandidateMode key (stem ++ [p]) := by
    rw [hactive.canonicalNodeInCandidateMode_iff]
    have hstate :
        hactive.state node.fiberExists =
          node.forcedChildState hpChildren hforced :=
      CanonicalProperPrefix.state_eq node.fiberExists hactive
        (node.forcedChildActive hpChildren hforced)
    rw [hstate]
    rw [node.forcedChild_inCandidateMode_iff hpChildren hforced]
    exact not_lt_of_ge (node.mem_continuingStarts_iff.mp hp).2
  rw [CanonicalSelectedBudget.eq_forced_of_active_of_threshold_of_not_candidate
    selection fallback hactive hthreshold hnotCandidate]
  unfold canonicalForcedBudget forcedW forcedChildPotential
  rw [node.canonicalNodeCurrent_forcedChild hpChildren hforced,
    canonicalNodeFrontier, artificialFrontier_append_singleton]
  rw [node.realTau_forcedChild hpChildren hforced,
    node.sigma_forcedChildState hpChildren hforced]
  have htauPos : 0 < node.realTau := by
    unfold realTau
    exact_mod_cast (show (0 : Rat) < tau node.state.current from
      (by norm_num : (0 : Rat) < 2).trans node.state.weird.tau_gt_two)
  have htauLt : node.realTau < (p : Real) := by
    unfold realTau
    exact_mod_cast (node.state.isForcedPrime_iff_tau_lt p).mp hforced
  rw [frontier_div_forcedChildTau htauPos htauLt]
  norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- Remaining nonstructural inputs for a selected candidate witness. The scan
budget identity ranges over the complete scan, not merely actual trie heads,
so it cannot be derived from tail representation alone. -/
structure WitnessInputs
    (node : CanonicalCandidateNode selection terminals stem words)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (firstReturn : ConcreteForcedFirstReturnData matched.estimate
      (canonicalSelectedBudget selection fallback key)) where
  costs : node.state.CandidateChildCharges selection.K
  candidateBudget : forall p,
    p ∈ node.state.completeCandidateScan.eligibleFinset ->
    canonicalSelectedBudget selection fallback key (stem ++ [p]) =
      costs.classifiedCost p
  firstReturnExit : forall p, p ∈ node.immediateExits ->
    firstReturn.isCandidateExit (stem ++ [p])
  firstReturnForced : forall p, p ∈ node.continuingStarts ->
    firstReturn.isContinuingForced (stem ++ [p])

/-- Construct the selected candidate witness from the canonical structural
partition and the remaining scan-cost and first-return predicate bridges. -/
def toSelectedCandidateBoundaryWitness
    (node : CanonicalCandidateNode selection terminals stem words)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (firstReturn : ConcreteForcedFirstReturnData matched.estimate
      (canonicalSelectedBudget selection fallback key))
    (input : WitnessInputs node fallback firstReturn) :
    SelectedCandidateBoundaryWitness matched selection
      (canonicalSelectedBudget selection fallback key) firstReturn
      stem node.children where
  ctx := CanonicalRootFiber.keyArithmeticContext node.fiberExists
  state := node.state
  costs := input.costs
  candidateMode := node.candidateMode
  finalFrontier_two_le := node.finalFrontier_two_le
  immediateExits := node.immediateExits
  continuingStarts := node.continuingStarts
  children_subset := node.children_subset_scan_union_excursions
  scan_excursions_disjoint := node.completeScan_disjoint_excursions
  start_partition := node.selectedForcedStartPartition
  immediateExit_eligible := fun _p hp => node.immediateExit_eligible hp
  immediateExit_forced := fun _p hp => node.immediateExit_forced hp
  continuingStart_eligible := fun _p hp => node.continuingStart_eligible hp
  continuingStart_forced := fun _p hp => node.continuingStart_forced hp
  firstReturn_exit := input.firstReturnExit
  firstReturn_forced := input.firstReturnForced
  candidate_budget := input.candidateBudget
  exit_budget := fun p hp =>
    firstReturn.budget_at_exit (stem ++ [p]) (input.firstReturnExit p hp)
  forced_budget := fun p hp =>
    firstReturn.budget_at_forced (stem ++ [p]) (input.firstReturnForced p hp)
  tau_threshold := node.tau_threshold
  exitPotential_eq := fun p hp =>
    (firstReturn.budget_at_exit (stem ++ [p])
      (input.firstReturnExit p hp)).symm.trans
        (node.global_immediateExit_budget fallback hp)
  continuingPotential_eq := fun p hp =>
    (firstReturn.budget_at_forced (stem ++ [p])
      (input.firstReturnForced p hp)).symm.trans
        (node.global_continuingStart_budget fallback hp)
  parent_budget := node.global_parent_budget fallback

end CanonicalCandidateNode

end

end LeanProofs.E469.Main
