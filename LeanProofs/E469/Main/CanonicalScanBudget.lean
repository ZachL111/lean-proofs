-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalScanBudget.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalFirstReturnData

/-!
# Scan-aware canonical budget

The complete candidate scan contains formal primes that need not be actual
canonical trie heads. This module augments only the fallback part of the
selected budget so every eligible high-candidate scan child receives its
formal candidate charge.
-/

namespace LeanProofs.E469.Main

noncomputable section

attribute [local instance] Classical.propDecidable


def canonicalPredecessor (stem : List Nat) : Option (List Nat × Nat) :=
  match stem.reverse with
  | [] => none
  | p :: reverseParent => some (reverseParent.reverse, p)

@[simp]
theorem canonicalPredecessor_append_singleton (parent : List Nat) (p : Nat) :
    canonicalPredecessor (parent ++ [p]) = some (parent, p) := by
  simp [canonicalPredecessor]


def CanonicalCandidateScanStep
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (parent : List Nat) (p : Nat) : Prop :=
  ∃ active : CanonicalProperPrefix key parent,
    (selection.T : Real) <= canonicalNodeRealTau key parent ∧
      canonicalNodeInCandidateMode key parent ∧
      (active.state active.fiber_nonempty).EligibleChildPrime p ∧
      (active.state active.fiber_nonempty).IsCandidatePrime p

/-- Fallback which recognizes the unique child of a complete candidate scan. -/
def canonicalScanFallback
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (baseFallback : DecoratedRootKey -> List Nat -> Real)
    (key : DecoratedRootKey) (stem : List Nat) : Real :=
  match canonicalPredecessor stem with
  | none => baseFallback key stem
  | some (parent, p) =>
      if CanonicalCandidateScanStep selection key parent p then
        finiteCandidateTerminalPotential selection.K
          (sigma (canonicalNodeCurrent key parent)) p
      else
        baseFallback key stem

/-- The selected budget completed on all formal candidate scan children. -/
def canonicalScanBudget
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (baseFallback : DecoratedRootKey -> List Nat -> Real)
    (key : DecoratedRootKey) : List Nat -> Real :=
  canonicalSelectedBudget selection
    (canonicalScanFallback selection baseFallback) key

namespace CanonicalCandidateNode

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}
  {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

theorem candidateScanStep
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat}
    (hp : p ∈ node.state.completeCandidateScan.eligibleFinset) :
    CanonicalCandidateScanStep selection key stem p := by
  have hpData :=
    (node.state.completeCandidateScan.mem_eligibleFinset_iff_of_complete
      node.state.completeCandidateScan_complete).mp hp
  refine ⟨node.active, ?_, ?_, hpData.1, hpData.2⟩
  · exact node.tauThreshold
  · exact node.active.canonicalNodeInCandidateMode_iff.mpr node.candidateMode

theorem scanFallback_child
    (node : CanonicalCandidateNode selection terminals stem words)
    (baseFallback : DecoratedRootKey -> List Nat -> Real)
    {p : Nat}
    (hp : p ∈ node.state.completeCandidateScan.eligibleFinset) :
    canonicalScanFallback selection baseFallback key (stem ++ [p]) =
      node.state.candidateChildCharge selection.K p := by
  have hcurrent : canonicalNodeCurrent key stem = node.state.current := by
    change key.value * stem.prod =
      (node.active.state node.fiberExists).current
    exact (node.active.state_current node.fiberExists).symm
  simp only [canonicalScanFallback,
    canonicalPredecessor_append_singleton,
    if_pos (node.candidateScanStep hp)]
  unfold ArithmeticTreeState.candidateChildCharge
  rw [hcurrent]

/-- An active candidate-range child is another high candidate node. -/
theorem active_scanChild_high_candidate
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat}
    (hp : p ∈ node.state.completeCandidateScan.eligibleFinset)
    (childActive : CanonicalProperPrefix key (stem ++ [p])) :
    (selection.T : Real) <= canonicalNodeRealTau key (stem ++ [p]) ∧
      canonicalNodeInCandidateMode key (stem ++ [p]) := by
  have hpData :=
    (node.state.completeCandidateScan.mem_eligibleFinset_iff_of_complete
      node.state.completeCandidateScan_complete).mp hp
  have hparentWord : node.state.word = stem := by
    change (node.active.state node.fiberExists).word = stem
    exact node.active.state_word node.fiberExists
  have hparentCurrent : node.state.current = key.value * stem.prod := by
    change (node.active.state node.fiberExists).current = key.value * stem.prod
    exact node.active.state_current node.fiberExists
  let childState := childActive.state node.fiberExists
  have hchildWord : childState.word = stem ++ [p] := by
    change (childActive.state node.fiberExists).word = stem ++ [p]
    exact childActive.state_word node.fiberExists
  have hchildCurrent : childState.current = node.state.current * p := by
    calc
      childState.current = key.value * (stem ++ [p]).prod := by
        change (childActive.state node.fiberExists).current =
          key.value * (stem ++ [p]).prod
        exact childActive.state_current node.fiberExists
      _ = (key.value * stem.prod) * p := by
        simp only [List.prod_append, List.prod_singleton, Nat.mul_assoc]
      _ = node.state.current * p := by rw [hparentCurrent]
  have hcanonicalChildCurrent :
      canonicalNodeCurrent key (stem ++ [p]) = childState.current := by
    change key.value * (stem ++ [p]).prod =
      (childActive.state node.fiberExists).current
    exact (childActive.state_current node.fiberExists).symm
  have hchildWeird : Weird (node.state.current * p) := by
    rw [← hchildCurrent]
    exact childState.weird
  have hmiss : node.state.CandidateMiss p :=
    (node.state.weird_mul_iff_candidateMiss hpData.1).mp hchildWeird
  have hchildCandidate :
      (node.state.candidateMissChild p hpData.1 hmiss).InCandidateMode :=
    node.state.candidateMissChild_inCandidateMode hpData.1 hpData.2 hmiss
  have hstate :
      node.state.candidateMissChild p hpData.1 hmiss = childState := by
    apply CanonicalRootFiber.arithmeticTreeState_ext
    · change node.state.word ++ [p] = childState.word
      rw [hparentWord, hchildWord]
    · change node.state.current * p = childState.current
      exact hchildCurrent.symm
  have hcandidate : childState.InCandidateMode := by
    rw [hstate] at hchildCandidate
    exact hchildCandidate
  have htauLower := tau_mul_prime_candidate_lower node.state.weird
    hchildWeird hpData.1.prime hpData.1.coprime_current
  have htauPos : (0 : Rat) < tau node.state.current :=
    (by norm_num : (0 : Rat) < 2).trans node.state.weird.tau_gt_two
  have hpPos : (0 : Rat) < p := by exact_mod_cast hpData.1.prime.pos
  have hfactor : tau node.state.current <=
      tau node.state.current * (1 + 1 / (p : Rat)) := by
    have hinv : (0 : Rat) <= 1 / (p : Rat) := by positivity
    nlinarith
  have htauChildLower :
      tau node.state.current * (1 + 1 / (p : Rat)) <=
        tau childState.current := by
    rw [hchildCurrent]
    exact htauLower
  have htauMonotone : tau node.state.current <= tau childState.current :=
    hfactor.trans htauChildLower
  have htauMonotoneReal :
      ((tau node.state.current : Rat) : Real) <=
        ((tau childState.current : Rat) : Real) := by
    exact_mod_cast htauMonotone
  constructor
  · unfold canonicalNodeRealTau
    have hparent : (selection.T : Real) <=
        ((tau childState.current : Rat) : Real) :=
      node.tauThreshold.trans htauMonotoneReal
    rw [hcanonicalChildCurrent]
    exact hparent
  · exact childActive.canonicalNodeInCandidateMode_iff.mpr hcandidate

theorem scanBudget_child
    (node : CanonicalCandidateNode selection terminals stem words)
    (baseFallback : DecoratedRootKey -> List Nat -> Real)
    {p : Nat}
    (hp : p ∈ node.state.completeCandidateScan.eligibleFinset) :
    canonicalScanBudget selection baseFallback key (stem ++ [p]) =
      node.state.candidateChildCharge selection.K p := by
  have hpData :=
    (node.state.completeCandidateScan.mem_eligibleFinset_iff_of_complete
      node.state.completeCandidateScan_complete).mp hp
  have hcurrent : canonicalNodeCurrent key stem = node.state.current := by
    change key.value * stem.prod =
      (node.active.state node.fiberExists).current
    exact (node.active.state_current node.fiberExists).symm
  unfold canonicalScanBudget
  by_cases hactive : CanonicalProperPrefix key (stem ++ [p])
  · have hhigh := node.active_scanChild_high_candidate hp hactive
    rw [CanonicalSelectedBudget.eq_candidate_of_active_of_tau_threshold_of_candidate
      selection (canonicalScanFallback selection baseFallback) hactive
        hhigh.1 hhigh.2]
    unfold canonicalCandidateBudget ArithmeticTreeState.candidateChildCharge
      finiteCandidateTerminalPotential
    rw [show canonicalNodeCurrent key (stem ++ [p]) =
        node.state.current * p by
      calc
        canonicalNodeCurrent key (stem ++ [p]) =
            canonicalNodeCurrent key stem * p := by
          simp [canonicalNodeCurrent, List.prod_append, Nat.mul_assoc]
        _ = node.state.current * p := by rw [hcurrent]]
    rw [sigma_mul_prime hpData.1.prime hpData.1.coprime_current]
    simp [canonicalNodeFrontier]
  · rw [CanonicalSelectedBudget.eq_fallback_of_not_active selection
      (canonicalScanFallback selection baseFallback) hactive]
    exact node.scanFallback_child baseFallback hp

/-- A nonnegative exact formal charge on the candidate range and zero
elsewhere. -/
def scanClassifiedCharge
    (node : CanonicalCandidateNode selection terminals stem words)
    (p : Nat) : Real :=
  if node.state.EligibleChildPrime p ∧ node.state.IsCandidatePrime p then
    node.state.candidateChildCharge selection.K p
  else
    0

def scanCandidateCharges
    (node : CanonicalCandidateNode selection terminals stem words) :
    node.state.CandidateChildCharges selection.K where
  hitCost := node.scanClassifiedCharge
  missCost := node.scanClassifiedCharge
  hitCost_nonneg := by
    intro p
    unfold scanClassifiedCharge
    split
    next hdata =>
      exact (node.state.candidateChildCharge_pos matched.estimate
        matched.agreement hdata.1.prime hdata.2 selection.K_gt_H).le
    next => exact le_rfl
  missCost_nonneg := by
    intro p
    unfold scanClassifiedCharge
    split
    next hdata =>
      exact (node.state.candidateChildCharge_pos matched.estimate
        matched.agreement hdata.1.prime hdata.2 selection.K_gt_H).le
    next => exact le_rfl
  hitCost_le := by
    intro p hp hcandidate _hhit
    simp [scanClassifiedCharge, hp, hcandidate]
  missCost_le := by
    intro p hp hcandidate _hmiss
    simp [scanClassifiedCharge, hp, hcandidate]

theorem scanCandidateCharges_classifiedCost
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat}
    (hp : p ∈ node.state.completeCandidateScan.eligibleFinset) :
    node.scanCandidateCharges.classifiedCost p =
      node.state.candidateChildCharge selection.K p := by
  have hpData :=
    (node.state.completeCandidateScan.mem_eligibleFinset_iff_of_complete
      node.state.completeCandidateScan_complete).mp hp
  unfold ArithmeticTreeState.CandidateChildCharges.classifiedCost
    scanCandidateCharges
  split <;> simp [scanClassifiedCharge, hpData.1, hpData.2]

theorem immediateExit_isCandidateExit
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.immediateExits) :
    canonicalIsCandidateExit selection key (stem ++ [p]) := by
  have hforcedMem := (node.mem_immediateExits_iff.mp hp).1
  have hpChildren := (node.mem_forcedStarts_iff.mp hforcedMem).1
  have hforced := (node.mem_forcedStarts_iff.mp hforcedMem).2
  have hactive := node.forcedChildActive hpChildren hforced
  have hthreshold :=
    node.threshold_le_forcedChild_frontier hpChildren hforced
  have hcandidate : canonicalNodeInCandidateMode key (stem ++ [p]) := by
    rw [hactive.canonicalNodeInCandidateMode_iff]
    exact (node.forcedChild_inCandidateMode_iff hpChildren hforced).mpr
      (node.mem_immediateExits_iff.mp hp).2
  refine ⟨CanonicalSelectedMode.eq_candidate_of_active_of_threshold_of_candidate
    selection hactive hthreshold hcandidate, ?_⟩
  rw [canonicalNodeFrontier, artificialFrontier_append_singleton]
  exact (node.immediateExit_eligible hp).prime.two_le

theorem continuingStart_isContinuingForced
    (node : CanonicalCandidateNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.continuingStarts) :
    canonicalIsContinuingForced selection key (stem ++ [p]) := by
  have hforcedMem := (node.mem_continuingStarts_iff.mp hp).1
  have hpChildren := (node.mem_forcedStarts_iff.mp hforcedMem).1
  have hforced := (node.mem_forcedStarts_iff.mp hforcedMem).2
  have hactive := node.forcedChildActive hpChildren hforced
  have hthreshold :=
    node.threshold_le_forcedChild_frontier hpChildren hforced
  have hnotCandidate :
      ¬canonicalNodeInCandidateMode key (stem ++ [p]) := by
    rw [hactive.canonicalNodeInCandidateMode_iff]
    have hstate :
        hactive.state node.fiberExists =
          node.forcedChildState hpChildren hforced :=
      CanonicalProperPrefix.state_eq node.fiberExists hactive
        (node.forcedChildActive hpChildren hforced)
    rw [hstate]
    rw [node.forcedChild_inCandidateMode_iff hpChildren hforced]
    exact not_lt_of_ge (node.mem_continuingStarts_iff.mp hp).2
  exact CanonicalSelectedMode.eq_forced_of_active_of_threshold_of_not_candidate
    selection hactive hthreshold hnotCandidate

/-- The scan-aware budget and canonical first-return data discharge all
remaining selected candidate witness inputs. -/
def canonicalWitnessInputs
    (node : CanonicalCandidateNode selection terminals stem words)
    (baseFallback : DecoratedRootKey -> List Nat -> Real) :
    node.WitnessInputs (canonicalScanFallback selection baseFallback)
      (canonicalConcreteForcedFirstReturnData selection
        (canonicalScanFallback selection baseFallback) key) where
  costs := node.scanCandidateCharges
  candidateBudget := by
    intro p hp
    exact (node.scanBudget_child baseFallback hp).trans
      (node.scanCandidateCharges_classifiedCost hp).symm
  firstReturnExit := fun _p hp => node.immediateExit_isCandidateExit hp
  firstReturnForced := fun _p hp => node.continuingStart_isContinuingForced hp

def toCanonicalSelectedCandidateBoundaryWitness
    (node : CanonicalCandidateNode selection terminals stem words)
    (baseFallback : DecoratedRootKey -> List Nat -> Real) :
    SelectedCandidateBoundaryWitness matched selection
      (canonicalScanBudget selection baseFallback key)
      (canonicalConcreteForcedFirstReturnData selection
        (canonicalScanFallback selection baseFallback) key)
      stem node.children :=
  node.toSelectedCandidateBoundaryWitness
    (canonicalScanFallback selection baseFallback)
    (canonicalConcreteForcedFirstReturnData selection
      (canonicalScanFallback selection baseFallback) key)
    (node.canonicalWitnessInputs baseFallback)

end CanonicalCandidateNode

end

end LeanProofs.E469.Main
