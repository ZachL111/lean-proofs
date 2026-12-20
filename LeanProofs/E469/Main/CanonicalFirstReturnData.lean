-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalFirstReturnData.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalCandidateNode

/-!
# Canonical first-return data

This module defines the global first-return predicates and potentials attached
to the selected canonical mode and budget. It proves all scalar and actual
canonical-node facts required by `ConcreteForcedFirstReturnData` and records
the remaining universal-branch interface separately.
-/

namespace LeanProofs.E469.Main

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A high candidate prefix used as the first return from a forced branch. -/
def canonicalIsCandidateExit
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : Prop :=
  canonicalSelectedMode selection key stem = .candidate ∧
    2 <= canonicalNodeFrontier stem

/-- A prefix which remains in the selected forced regime. -/
def canonicalIsContinuingForced
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : Prop :=
  canonicalSelectedMode selection key stem = .forced

/-- The candidate potential at a first return. -/
def canonicalExitPotential
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : Real :=
  canonicalCandidateBudget selection key stem

/-- The forced potential at a continuing node. -/
def canonicalContinuingPotential
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : Real :=
  canonicalForcedBudget selection key stem

namespace CanonicalFirstReturn

variable {matched : MatchedPrimeEstimatePackage}
  (selection : ConstantSelection matched)
  (fallback : DecoratedRootKey -> List Nat -> Real)
  {key : DecoratedRootKey} {stem : List Nat}

theorem exit_forced_disjoint
    (hforced : canonicalIsContinuingForced selection key stem) :
    ¬canonicalIsCandidateExit selection key stem := by
  intro hexit
  exact BellmanMode.noConfusion (hforced.symm.trans hexit.1)

theorem budget_at_exit
    (hexit : canonicalIsCandidateExit selection key stem) :
    canonicalSelectedBudget selection fallback key stem =
      canonicalExitPotential selection key stem := by
  have hmode :=
    (CanonicalSelectedMode.eq_candidate_iff selection).mp hexit.1
  exact CanonicalSelectedBudget.eq_candidate_of_active_of_not_bootstrap_of_candidate
    selection fallback hmode.1 hmode.2.1 hmode.2.2

theorem budget_at_forced
    (hforced : canonicalIsContinuingForced selection key stem) :
    canonicalSelectedBudget selection fallback key stem =
      canonicalContinuingPotential selection key stem := by
  have hmode := (CanonicalSelectedMode.eq_forced_iff selection).mp hforced
  exact CanonicalSelectedBudget.eq_forced_of_active_of_not_bootstrap_of_not_candidate
    selection fallback hmode.1 hmode.2.1 hmode.2.2

theorem exitPotential_nonneg
    (hexit : canonicalIsCandidateExit selection key stem) :
    0 <= canonicalExitPotential selection key stem := by
  have hmode :=
    (CanonicalSelectedMode.eq_candidate_iff selection).mp hexit.1
  let state := hmode.1.state hmode.1.fiber_nonempty
  have hcandidate : state.InCandidateMode :=
    hmode.1.canonicalNodeInCandidateMode_iff.mp hmode.2.2
  have hsigma : 0 < sigma state.current := by
    simpa [sigma] using ArithmeticFunction.sigma_pos 1 state.current
      state.weird.1.1.ne'
  have hfrontier : 2 <= state.frontier := by
    exact hexit.2
  have hfrontierSigma : state.frontier <= sigma state.current :=
    (state.frontier_lt_sigma_of_candidateMode hcandidate).le
  unfold canonicalExitPotential canonicalCandidateBudget
  change 0 <= (finiteCandidateFrontier
    (Real.log (sigma state.current : Real)) selection.K state.frontier).potential
  exact ArithmeticTreeState.FiniteCandidatePrimeScan.finiteCandidateFrontier_potential_nonneg
    matched.estimate matched.agreement hsigma hfrontier hfrontierSigma
      selection.K_gt_H

theorem forced_frontier_threshold
    (hforced : canonicalIsContinuingForced selection key stem) :
    selection.T <= canonicalNodeFrontier stem := by
  have hmode := (CanonicalSelectedMode.eq_forced_iff selection).mp hforced
  by_contra hnot
  have hfrontier : canonicalNodeFrontier stem < selection.T :=
    Nat.lt_of_not_ge hnot
  have htauLeFrontierRat :
      tau (canonicalNodeCurrent key stem) <=
        (canonicalNodeFrontier stem : Rat) :=
    not_lt.mp hmode.2.2
  have htauLeFrontierReal : canonicalNodeRealTau key stem <=
      (canonicalNodeFrontier stem : Real) := by
    unfold canonicalNodeRealTau
    exact_mod_cast htauLeFrontierRat
  have htau : canonicalNodeRealTau key stem < selection.T :=
    htauLeFrontierReal.trans_lt (by exact_mod_cast hfrontier)
  exact hmode.2.1 ⟨hfrontier, htau⟩

theorem forcedPotential_nonneg
    (hforced : canonicalIsContinuingForced selection key stem) :
    0 <= canonicalContinuingPotential selection key stem := by
  have hmode := (CanonicalSelectedMode.eq_forced_iff selection).mp hforced
  let state := hmode.1.state hmode.1.fiber_nonempty
  have hsigmaNat : 0 < sigma state.current := by
    simpa [sigma] using ArithmeticFunction.sigma_pos 1 state.current
      state.weird.1.1.ne'
  have hsigma : (1 : Real) <= sigma state.current := by
    exact_mod_cast hsigmaNat
  have hfrontierNat : 2 <= canonicalNodeFrontier stem :=
    selection.T_two_le.trans
      (forced_frontier_threshold selection hforced)
  have hfrontier : (1 : Real) <= canonicalNodeFrontier stem := by
    exact_mod_cast (one_le_two.trans hfrontierNat)
  unfold canonicalContinuingPotential canonicalForcedBudget
  exact forcedW_nonneg selection.A_nonneg hsigma hfrontier

end CanonicalFirstReturn

/-- One arbitrary classified child of a selected forced canonical prefix. -/
structure CanonicalForcedStep
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} (stem : List Nat) (p : Nat) where
  parent : CanonicalProperPrefix key stem
  child : CanonicalProperPrefix key (stem ++ [p])
  parentForced : canonicalIsContinuingForced selection key stem

namespace CanonicalForcedStep

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}
  {key : DecoratedRootKey} {stem : List Nat} {p : Nat}

def fiberExists (step : CanonicalForcedStep (key := key) selection stem p) :
    ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [] :=
  step.parent.fiber_nonempty

def parentState (step : CanonicalForcedStep (key := key) selection stem p) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext step.fiberExists) :=
  step.parent.state step.fiberExists

def childState (step : CanonicalForcedStep (key := key) selection stem p) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext step.fiberExists) :=
  step.child.state step.fiberExists

def nextLabelWitness (step : CanonicalForcedStep (key := key) selection stem p) :
    CanonicalNextLabelWitness key stem p where
  terminal := step.child.witness.terminal
  terminal_nonempty := step.child.witness.terminal_nonempty
  next_prefix := step.child.witness.isPrefix

theorem eligibleChildPrime
    (step : CanonicalForcedStep (key := key) selection stem p) :
    step.parentState.EligibleChildPrime p :=
  step.nextLabelWitness.eligibleChildPrime step.fiberExists step.parent

theorem parent_not_candidate
    (step : CanonicalForcedStep (key := key) selection stem p) :
    ¬step.parentState.InCandidateMode := by
  have hmode :=
    (CanonicalSelectedMode.eq_forced_iff selection).mp step.parentForced
  intro hcandidate
  apply hmode.2.2
  exact step.parent.canonicalNodeInCandidateMode_iff.mpr hcandidate

theorem isForcedPrime
    (step : CanonicalForcedStep (key := key) selection stem p) :
    step.parentState.IsForcedPrime p := by
  rw [step.parentState.isForcedPrime_iff_tau_lt]
  have htauLe : tau step.parentState.current <=
      (step.parentState.frontier : Rat) :=
    not_lt.mp step.parent_not_candidate
  exact htauLe.trans_lt (by
    exact_mod_cast step.eligibleChildPrime.frontier_lt)

theorem forcedChild_eq_childState
    (step : CanonicalForcedStep (key := key) selection stem p) :
    step.parentState.forcedChild p step.eligibleChildPrime step.isForcedPrime =
      step.childState := by
  have hproper : stem ++ [p] ≠ step.nextLabelWitness.terminal.word :=
    step.child.witness.isProper
  calc
    step.parentState.forcedChild p step.eligibleChildPrime step.isForcedPrime =
        (step.nextLabelWitness.childPrefix hproper).state step.fiberExists := by
      simpa [ArithmeticTreeState.forcedChild, parentState,
        nextLabelWitness] using
        step.nextLabelWitness.extendWithWeird_eq_childState step.fiberExists
          step.parent hproper
    _ = step.childState :=
      CanonicalProperPrefix.state_eq step.fiberExists
        (step.nextLabelWitness.childPrefix hproper) step.child

@[simp]
theorem childState_frontier
    (step : CanonicalForcedStep (key := key) selection stem p) :
    step.childState.frontier = p := by
  rw [← step.forcedChild_eq_childState]
  exact step.parentState.forcedChild_frontier p step.eligibleChildPrime
    step.isForcedPrime

theorem sigma_childState
    (step : CanonicalForcedStep (key := key) selection stem p) :
    sigma step.childState.current =
      sigma step.parentState.current * (p + 1) := by
  have hsigma := step.parentState.sigma_forcedChild step.eligibleChildPrime
    step.isForcedPrime
  rw [step.forcedChild_eq_childState] at hsigma
  exact hsigma

def realTau
    (step : CanonicalForcedStep (key := key) selection stem p) : Real :=
  ((tau step.parentState.current : Rat) : Real)

theorem realTau_childState
    (step : CanonicalForcedStep (key := key) selection stem p) :
    ((tau step.childState.current : Rat) : Real) =
      forcedChildTau step.realTau (p : Real) := by
  have htau := step.parentState.tau_forcedChild step.eligibleChildPrime
    step.isForcedPrime
  rw [step.forcedChild_eq_childState] at htau
  unfold realTau forcedChildTau
  exact_mod_cast htau

theorem child_inCandidateMode_iff
    (step : CanonicalForcedStep (key := key) selection stem p) :
    step.childState.InCandidateMode ↔
      rhoNext step.realTau (p : Real) < 1 := by
  have htauPos : 0 < step.realTau := by
    unfold realTau
    exact_mod_cast (show (0 : Rat) < tau step.parentState.current from
      (by norm_num : (0 : Rat) < 2).trans step.parentState.weird.tau_gt_two)
  have htauLt : step.realTau < (p : Real) := by
    unfold realTau
    exact_mod_cast
      (step.parentState.isForcedPrime_iff_tau_lt p).mp step.isForcedPrime
  have hchildTauPos : 0 < forcedChildTau step.realTau (p : Real) := by
    rw [← step.realTau_childState]
    exact_mod_cast (show (0 : Rat) < tau step.childState.current from
      (by norm_num : (0 : Rat) < 2).trans step.childState.weird.tau_gt_two)
  have hrho := frontier_div_forcedChildTau htauPos htauLt
  constructor
  · intro hcandidate
    have hcandidateRat : (p : Rat) < tau step.childState.current := by
      simpa only [ArithmeticTreeState.InCandidateMode,
        step.childState_frontier] using hcandidate
    have hcandidateReal :
        (p : Real) < forcedChildTau step.realTau (p : Real) := by
      rw [← step.realTau_childState]
      exact_mod_cast hcandidateRat
    rw [← hrho]
    exact (div_lt_one hchildTauPos).2 hcandidateReal
  · intro hexit
    have hdiv : (p : Real) / forcedChildTau step.realTau (p : Real) < 1 := by
      rwa [hrho]
    have hcandidateReal := (div_lt_one hchildTauPos).1 hdiv
    have hcandidateRat : (p : Rat) < tau step.childState.current := by
      have hcast :
          (p : Real) < ((tau step.childState.current : Rat) : Real) := by
        rw [step.realTau_childState]
        exact hcandidateReal
      exact_mod_cast hcast
    simpa only [ArithmeticTreeState.InCandidateMode,
      step.childState_frontier] using hcandidateRat

theorem exit_condition
    (step : CanonicalForcedStep (key := key) selection stem p)
    (hexit : canonicalIsCandidateExit selection key (stem ++ [p])) :
    rhoNext step.realTau (p : Real) < 1 := by
  apply step.child_inCandidateMode_iff.mp
  have hmode := (CanonicalSelectedMode.eq_candidate_iff selection).mp hexit.1
  have hstate : hmode.1.state step.fiberExists = step.childState :=
    CanonicalProperPrefix.state_eq step.fiberExists hmode.1 step.child
  rw [← hstate]
  exact hmode.1.canonicalNodeInCandidateMode_iff.mp hmode.2.2

theorem continuing_condition
    (step : CanonicalForcedStep (key := key) selection stem p)
    (hforced : canonicalIsContinuingForced selection key (stem ++ [p])) :
    1 <= rhoNext step.realTau (p : Real) := by
  apply le_of_not_gt
  intro hexit
  have hcandidate := step.child_inCandidateMode_iff.mpr hexit
  have hmode := (CanonicalSelectedMode.eq_forced_iff selection).mp hforced
  apply hmode.2.2
  apply hmode.1.canonicalNodeInCandidateMode_iff.mpr
  have hstate : hmode.1.state step.fiberExists = step.childState :=
    CanonicalProperPrefix.state_eq step.fiberExists hmode.1 step.child
  rw [hstate]
  exact hcandidate

@[simp]
theorem canonicalNodeCurrent_parent
    (step : CanonicalForcedStep (key := key) selection stem p) :
    canonicalNodeCurrent key stem = step.parentState.current := rfl

@[simp]
theorem canonicalNodeFrontier_parent
    (step : CanonicalForcedStep (key := key) selection stem p) :
    canonicalNodeFrontier stem = step.parentState.frontier := rfl

@[simp]
theorem canonicalNodeCurrent_child
    (step : CanonicalForcedStep (key := key) selection stem p) :
    canonicalNodeCurrent key (stem ++ [p]) = step.childState.current := rfl

theorem exitPotential_eq
    (step : CanonicalForcedStep (key := key) selection stem p) :
    canonicalExitPotential selection key (stem ++ [p]) =
      packagedCandidateTerminalPotential matched.estimate selection.K
        (sigma step.parentState.current) p := by
  rw [packagedCandidateTerminalPotential_eq_finite
    matched.estimate matched.agreement]
  unfold canonicalExitPotential canonicalCandidateBudget
    finiteCandidateTerminalPotential
  rw [step.canonicalNodeCurrent_child, canonicalNodeFrontier,
    artificialFrontier_append_singleton, step.sigma_childState]

theorem continuingPotential_eq
    (step : CanonicalForcedStep (key := key) selection stem p) :
    canonicalContinuingPotential selection key (stem ++ [p]) =
      forcedChildPotential selection.A selection.a
        (sigma step.parentState.current) step.realTau p := by
  unfold canonicalContinuingPotential canonicalForcedBudget forcedW
    forcedChildPotential
  rw [step.canonicalNodeCurrent_child, canonicalNodeFrontier,
    artificialFrontier_append_singleton, step.realTau_childState,
    step.sigma_childState]
  have htauPos : 0 < step.realTau := by
    unfold realTau
    exact_mod_cast (show (0 : Rat) < tau step.parentState.current from
      (by norm_num : (0 : Rat) < 2).trans step.parentState.weird.tau_gt_two)
  have htauLt : step.realTau < (p : Real) := by
    unfold realTau
    exact_mod_cast
      (step.parentState.isForcedPrime_iff_tau_lt p).mp step.isForcedPrime
  rw [frontier_div_forcedChildTau htauPos htauLt]
  norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_one]

end CanonicalForcedStep

/-- An arbitrary finite branch whose parent and every child carry the global
first-return classification. -/
structure CanonicalForcedBranch
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} (stem : List Nat) (children : Finset Nat) where
  parentForced : canonicalIsContinuingForced selection key stem
  child_classification : forall p, p ∈ children ->
    canonicalIsCandidateExit selection key (stem ++ [p]) ∨
      canonicalIsContinuingForced selection key (stem ++ [p])

namespace CanonicalForcedBranch

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}
  {key : DecoratedRootKey} {stem : List Nat} {children : Finset Nat}

def parent
    (branch : CanonicalForcedBranch (key := key) selection stem children) :
    CanonicalProperPrefix key stem :=
  ((CanonicalSelectedMode.eq_forced_iff selection).mp
    branch.parentForced).1

def fiberExists
    (branch : CanonicalForcedBranch (key := key) selection stem children) :
    ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [] :=
  branch.parent.fiber_nonempty

def state
    (branch : CanonicalForcedBranch (key := key) selection stem children) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext branch.fiberExists) :=
  branch.parent.state branch.fiberExists

def child
    (branch : CanonicalForcedBranch (key := key) selection stem children)
    {p : Nat} (hp : p ∈ children) :
    CanonicalProperPrefix key (stem ++ [p]) :=
  (branch.child_classification p hp).elim
    (fun hexit =>
      ((CanonicalSelectedMode.eq_candidate_iff selection).mp hexit.1).1)
    (fun hforced =>
      ((CanonicalSelectedMode.eq_forced_iff selection).mp hforced).1)

def step
    (branch : CanonicalForcedBranch (key := key) selection stem children)
    {p : Nat} (hp : p ∈ children) :
    CanonicalForcedStep (key := key) selection stem p where
  parent := branch.parent
  child := branch.child hp
  parentForced := branch.parentForced

def exits
    (_branch : CanonicalForcedBranch (key := key) selection stem children) :
    Finset Nat :=
  children.filter fun p => canonicalIsCandidateExit selection key (stem ++ [p])

def continuing
    (_branch : CanonicalForcedBranch (key := key) selection stem children) :
    Finset Nat :=
  children.filter fun p =>
    canonicalIsContinuingForced selection key (stem ++ [p])

theorem mem_exits_iff
    (branch : CanonicalForcedBranch (key := key) selection stem children)
    {p : Nat} : p ∈ branch.exits ↔
      p ∈ children ∧ canonicalIsCandidateExit selection key (stem ++ [p]) := by
  simp [exits]

theorem mem_continuing_iff
    (branch : CanonicalForcedBranch (key := key) selection stem children)
    {p : Nat} :
    p ∈ branch.continuing ↔
      p ∈ children ∧
        canonicalIsContinuingForced selection key (stem ++ [p]) := by
  simp [continuing]

theorem children_eq
    (branch : CanonicalForcedBranch (key := key) selection stem children) :
    children = branch.exits ∪ branch.continuing := by
  ext p
  constructor
  · intro hp
    rcases branch.child_classification p hp with hexit | hforced
    · exact Finset.mem_union.mpr <| Or.inl <|
        branch.mem_exits_iff.mpr ⟨hp, hexit⟩
    · exact Finset.mem_union.mpr <| Or.inr <|
        branch.mem_continuing_iff.mpr ⟨hp, hforced⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hexit | hforced
    · exact (branch.mem_exits_iff.mp hexit).1
    · exact (branch.mem_continuing_iff.mp hforced).1

theorem disjoint
    (branch : CanonicalForcedBranch (key := key) selection stem children) :
    Disjoint branch.exits branch.continuing := by
  rw [Finset.disjoint_left]
  intro p hexit hforced
  exact CanonicalFirstReturn.exit_forced_disjoint selection
    (branch.mem_continuing_iff.mp hforced).2
      (branch.mem_exits_iff.mp hexit).2

theorem frontier_threshold
    (branch : CanonicalForcedBranch (key := key) selection stem children) :
    selection.T <= branch.state.frontier := by
  have hthreshold := CanonicalFirstReturn.forced_frontier_threshold selection
    branch.parentForced
  exact hthreshold

theorem selected_log_thresholds
    (branch : CanonicalForcedBranch (key := key) selection stem children) :
    1 <= Real.log (2 * (branch.state.frontier : Real)) ∧
      8 * Real.exp (2 * selection.a) *
          matched.estimate.tailConstant selection.a <=
        Real.log (2 * (branch.state.frontier : Real)) ∧
      selection.K + matched.estimate.H + 1 <=
        Real.log (2 * (branch.state.frontier : Real)) := by
  have harg : (2 : Real) * selection.T <=
      2 * (branch.state.frontier : Real) := by
    exact_mod_cast Nat.mul_le_mul_left 2 branch.frontier_threshold
  have hpositive : (0 : Real) < 2 * selection.T := by
    have hTpositive : (0 : Real) < selection.T := by
      have hTpositiveNat : 0 < selection.T :=
        (by omega : 0 < 2).trans_le selection.T_two_le
      exact_mod_cast hTpositiveNat
    positivity
  have hlog : Real.log (2 * (selection.T : Real)) <=
      Real.log (2 * (branch.state.frontier : Real)) :=
    Real.log_le_log hpositive harg
  exact ⟨selection.log_one.trans hlog,
    selection.log_continuing.trans hlog,
    selection.log_candidate_exit.trans hlog⟩

/-- Construct the forced witness for any globally classified finite branch. -/
def toForcedBoundaryWitness
    (branch : CanonicalForcedBranch (key := key) selection stem children)
    (fallback : DecoratedRootKey -> List Nat -> Real) :
    ForcedBoundaryWitness matched.estimate
      (canonicalSelectedBudget selection fallback key) stem children where
  A := selection.A
  a := selection.a
  tau := ((tau branch.state.current : Rat) : Real)
  K := selection.K
  sigmaValue := sigma branch.state.current
  frontier := branch.state.frontier
  exits := branch.exits
  continuing := branch.continuing
  children_eq := branch.children_eq
  disjoint := branch.disjoint
  A_nonneg := selection.A_nonneg
  a_pos := selection.a_pos
  sigma_pos := by
    have hsigma : 0 < sigma branch.state.current := by
      simpa [sigma] using ArithmeticFunction.sigma_pos 1 branch.state.current
        branch.state.weird.1.1.ne'
    omega
  tau_one_le := by
    exact_mod_cast (show (1 : Rat) <= tau branch.state.current from
      (show (1 : Rat) < 2 by norm_num).trans
        branch.state.weird.tau_gt_two |>.le)
  forced_range := by
    have hmode := (CanonicalSelectedMode.eq_forced_iff selection).mp
      branch.parentForced
    have htauLe : tau (canonicalNodeCurrent key stem) <=
        (canonicalNodeFrontier stem : Rat) := not_lt.mp hmode.2.2
    exact_mod_cast htauLe
  frontier_two_le := selection.T_two_le.trans branch.frontier_threshold
  log_one_le := branch.selected_log_thresholds.1
  continuing_threshold := branch.selected_log_thresholds.2.1
  A_threshold := selection.A_exit_threshold
  K_gt_H := selection.K_gt_H
  candidate_threshold := branch.selected_log_thresholds.2.2
  exit_prime := fun p hp =>
    (branch.step (branch.mem_exits_iff.mp hp).1).eligibleChildPrime.prime
  exit_gt := fun p hp =>
    (branch.step (branch.mem_exits_iff.mp hp).1).eligibleChildPrime.frontier_lt
  exit_condition := fun p hp =>
    (branch.step (branch.mem_exits_iff.mp hp).1).exit_condition
      (branch.mem_exits_iff.mp hp).2
  continuing_prime := fun p hp =>
    (branch.step (branch.mem_continuing_iff.mp hp).1).eligibleChildPrime.prime
  continuing_gt := fun p hp =>
    (branch.step (branch.mem_continuing_iff.mp hp).1).eligibleChildPrime.frontier_lt
  continuing_condition := fun p hp =>
    (branch.step (branch.mem_continuing_iff.mp hp).1).continuing_condition
      (branch.mem_continuing_iff.mp hp).2
  exit_budget := fun p hp =>
    (CanonicalFirstReturn.budget_at_exit selection fallback
      (branch.mem_exits_iff.mp hp).2).trans
        (branch.step (branch.mem_exits_iff.mp hp).1).exitPotential_eq
  continuing_budget := fun p hp =>
    (CanonicalFirstReturn.budget_at_forced selection fallback
      (branch.mem_continuing_iff.mp hp).2).trans
        (branch.step (branch.mem_continuing_iff.mp hp).1).continuingPotential_eq
  parent_budget := by
    rw [CanonicalFirstReturn.budget_at_forced selection fallback
      branch.parentForced]
    rfl

end CanonicalForcedBranch

/-- The complete first-return data generated by the selected global mode and
budget. Its universal branch field is discharged by `CanonicalForcedBranch`. -/
def canonicalConcreteForcedFirstReturnData
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (key : DecoratedRootKey) :
    ConcreteForcedFirstReturnData matched.estimate
      (canonicalSelectedBudget selection fallback key) where
  isCandidateExit := canonicalIsCandidateExit selection key
  isContinuingForced := canonicalIsContinuingForced selection key
  exitPotential := canonicalExitPotential selection key
  forcedPotential := canonicalContinuingPotential selection key
  exit_forced_disjoint := fun _stem hforced =>
    CanonicalFirstReturn.exit_forced_disjoint selection hforced
  budget_at_exit := fun _stem hexit =>
    CanonicalFirstReturn.budget_at_exit selection fallback hexit
  budget_at_forced := fun _stem hforced =>
    CanonicalFirstReturn.budget_at_forced selection fallback hforced
  forcedPotential_nonneg := fun _stem hforced =>
    CanonicalFirstReturn.forcedPotential_nonneg selection hforced
  exitPotential_nonneg := fun _stem hexit =>
    CanonicalFirstReturn.exitPotential_nonneg selection hexit
  branchWitness := by
    intro stem children hparent hchildren
    exact (show CanonicalForcedBranch (key := key) selection stem children from {
      parentForced := hparent
      child_classification := hchildren
    }).toForcedBoundaryWitness fallback

namespace CanonicalForcedNode

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}
  {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

theorem canonical_parent_isContinuingForced
    (node : CanonicalForcedNode terminals stem words)
    (hthreshold : selection.T <= node.state.frontier) :
    canonicalIsContinuingForced selection key stem :=
  node.canonicalSelectedMode_eq_forced selection hthreshold

theorem canonical_exit_isCandidateExit
    (node : CanonicalForcedNode terminals stem words)
    (hthreshold : selection.T <= node.state.frontier)
    {p : Nat} (hp : p ∈ node.exits) :
    canonicalIsCandidateExit selection key (stem ++ [p]) := by
  have hpChildren := (node.mem_exits_iff.mp hp).1
  have hactive : CanonicalProperPrefix key (stem ++ [p]) :=
    node.childActive hpChildren
  have hthresholdChild :=
    node.threshold_le_child_frontier selection hpChildren hthreshold
  have hcandidate : canonicalNodeInCandidateMode key (stem ++ [p]) := by
    rw [hactive.canonicalNodeInCandidateMode_iff]
    exact node.exit_child_inCandidateMode hp
  refine ⟨CanonicalSelectedMode.eq_candidate_of_active_of_threshold_of_candidate
    selection hactive hthresholdChild hcandidate, ?_⟩
  rw [canonicalNodeFrontier, artificialFrontier_append_singleton]
  exact (node.child_prime hpChildren).two_le

theorem canonical_continuing_isContinuingForced
    (node : CanonicalForcedNode terminals stem words)
    (hthreshold : selection.T <= node.state.frontier)
    {p : Nat} (hp : p ∈ node.continuing) :
    canonicalIsContinuingForced selection key (stem ++ [p]) := by
  have hpChildren := (node.mem_continuing_iff.mp hp).1
  have hactive : CanonicalProperPrefix key (stem ++ [p]) :=
    node.childActive hpChildren
  have hthresholdChild :=
    node.threshold_le_child_frontier selection hpChildren hthreshold
  have hforced : ¬canonicalNodeInCandidateMode key (stem ++ [p]) := by
    rw [hactive.canonicalNodeInCandidateMode_iff]
    exact node.continuing_child_not_inCandidateMode hp
  exact CanonicalSelectedMode.eq_forced_of_active_of_threshold_of_not_candidate
    selection hactive hthresholdChild hforced

/-- Every actual high forced canonical node has the exact witness needed by
the first-return local inequality, using the global selected budget. -/
def canonicalFirstReturnBranchWitness
    (node : CanonicalForcedNode terminals stem words)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (hthreshold : selection.T <= node.state.frontier) :
    ForcedBoundaryWitness matched.estimate
      (canonicalSelectedBudget selection fallback key) stem node.children :=
  node.toGlobalForcedBoundaryWitness selection fallback hthreshold

end CanonicalForcedNode

/-!
`ConcreteForcedFirstReturnData.branchWitness` quantifies over every finite
child set whose members satisfy the two global predicates.
`CanonicalForcedStep` reconstructs the arithmetic transition for each such
child, and `CanonicalForcedBranch` partitions the arbitrary child finset and
constructs its forced witness. Thus `canonicalConcreteForcedFirstReturnData`
discharges the universal field directly, while the node-local theorem remains
available for actual `wordHeads` branches.
-/

end

end LeanProofs.E469.Main
