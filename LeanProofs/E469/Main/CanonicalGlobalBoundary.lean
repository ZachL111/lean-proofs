-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalGlobalBoundary.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalForcedNode

/-!
# Global canonical modes and budgets

This module defines the mode of an absolute canonical prefix directly from
its root key and prime word. Above the selected threshold, it also defines the
candidate and forced budgets. A fallback remains explicit for low-frontier,
terminal, and inactive prefixes because their bootstrap and terminal budgets
are constructed by separate boundary data.
-/

namespace LeanProofs.E469.Main

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The numerical value represented by an absolute prime prefix. -/
def canonicalNodeCurrent (key : DecoratedRootKey) (stem : List Nat) : Nat :=
  key.value * stem.prod

/-- The discrete sentinel-one frontier of an absolute prime prefix. -/
def canonicalNodeFrontier (stem : List Nat) : Nat :=
  artificialFrontier 1 stem

/-- Candidate mode expressed without choosing a terminal witnessing the
prefix. -/
def canonicalNodeInCandidateMode
    (key : DecoratedRootKey) (stem : List Nat) : Prop :=
  (canonicalNodeFrontier stem : Rat) < tau (canonicalNodeCurrent key stem)

/-- The real arithmetic threshold computed directly from a key and prefix. -/
def canonicalNodeRealTau
    (key : DecoratedRootKey) (stem : List Nat) : Real :=
  ((tau (canonicalNodeCurrent key stem) : Rat) : Real)

/-- The low regime requiring bootstrap control in both state coordinates. -/
def canonicalNodeInBootstrapRange
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : Prop :=
  canonicalNodeFrontier stem < selection.T ∧
    canonicalNodeRealTau key stem < selection.T

/-- The selected mode of an absolute canonical prefix. Proper prefixes use
bootstrap mode only when both the frontier and real tau are below `T`.
Every other proper prefix uses the exact candidate or forced threshold.
Prefixes with no canonical arithmetic state are inactive; terminal handling
does not inspect this branch mode. -/
def canonicalSelectedMode
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : BellmanMode :=
  if _active : CanonicalProperPrefix key stem then
    if canonicalNodeInBootstrapRange selection key stem then
      .bootstrap
    else if canonicalNodeInCandidateMode key stem then
      .candidate
    else
      .forced
  else
    .inactive

/-- The high-regime candidate budget. -/
def canonicalCandidateBudget
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : Real :=
  (finiteCandidateFrontier
    (Real.log (sigma (canonicalNodeCurrent key stem) : Real)) selection.K
      (canonicalNodeFrontier stem)).potential

/-- The high-frontier forced budget. -/
def canonicalForcedBudget
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : Real :=
  forcedW selection.A selection.a
    (sigma (canonicalNodeCurrent key stem) : Real)
    ((tau (canonicalNodeCurrent key stem) : Rat) : Real)
    (canonicalNodeFrontier stem : Real)

/-- A single per-key budget. The fallback is used exactly where the current
interfaces still require bootstrap, terminal, or inactive data. -/
def canonicalSelectedBudget
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (key : DecoratedRootKey) (stem : List Nat) : Real :=
  if _active : CanonicalProperPrefix key stem then
    if canonicalNodeInBootstrapRange selection key stem then
      fallback key stem
    else if canonicalNodeInCandidateMode key stem then
      canonicalCandidateBudget selection key stem
    else
      canonicalForcedBudget selection key stem
  else
    fallback key stem

namespace CanonicalSelectedMode

variable {matched : MatchedPrimeEstimatePackage}
  (selection : ConstantSelection matched)
  {key : DecoratedRootKey} {stem : List Nat}

theorem eq_bootstrap_of_active_of_low_range
    (active : CanonicalProperPrefix key stem)
    (hfrontier : canonicalNodeFrontier stem < selection.T)
    (htau : canonicalNodeRealTau key stem < selection.T) :
    canonicalSelectedMode selection key stem = .bootstrap := by
  simp [canonicalSelectedMode, canonicalNodeInBootstrapRange, active,
    hfrontier, htau]

theorem eq_candidate_of_active_of_threshold_of_candidate
    (active : CanonicalProperPrefix key stem)
    (hthreshold : selection.T <= canonicalNodeFrontier stem)
    (hcandidate : canonicalNodeInCandidateMode key stem) :
    canonicalSelectedMode selection key stem = .candidate := by
  simp [canonicalSelectedMode, canonicalNodeInBootstrapRange, active,
    not_lt_of_ge hthreshold, hcandidate]

theorem eq_candidate_of_active_of_tau_threshold_of_candidate
    (active : CanonicalProperPrefix key stem)
    (hthreshold : (selection.T : Real) <= canonicalNodeRealTau key stem)
    (hcandidate : canonicalNodeInCandidateMode key stem) :
    canonicalSelectedMode selection key stem = .candidate := by
  have hnotBootstrap :
      ¬canonicalNodeInBootstrapRange selection key stem := by
    intro hbootstrap
    exact (not_lt_of_ge hthreshold) hbootstrap.2
  simp [canonicalSelectedMode, active, hnotBootstrap, hcandidate]

theorem eq_forced_of_active_of_threshold_of_not_candidate
    (active : CanonicalProperPrefix key stem)
    (hthreshold : selection.T <= canonicalNodeFrontier stem)
    (hforced : ¬canonicalNodeInCandidateMode key stem) :
    canonicalSelectedMode selection key stem = .forced := by
  simp [canonicalSelectedMode, canonicalNodeInBootstrapRange, active,
    not_lt_of_ge hthreshold, hforced]

theorem eq_inactive_of_not_active
    (inactive : ¬CanonicalProperPrefix key stem) :
    canonicalSelectedMode selection key stem = .inactive := by
  simp [canonicalSelectedMode, inactive]

theorem eq_candidate_iff :
    canonicalSelectedMode selection key stem = .candidate ↔
      CanonicalProperPrefix key stem ∧
        ¬canonicalNodeInBootstrapRange selection key stem ∧
        canonicalNodeInCandidateMode key stem := by
  by_cases hactive : CanonicalProperPrefix key stem
  · by_cases hbootstrap : canonicalNodeInBootstrapRange selection key stem
    · simp [canonicalSelectedMode, hactive, hbootstrap]
    · by_cases hcandidate : canonicalNodeInCandidateMode key stem
      · simp [canonicalSelectedMode, hactive, hbootstrap, hcandidate]
      · simp [canonicalSelectedMode, hactive, hbootstrap, hcandidate]
  · simp [canonicalSelectedMode, hactive]

theorem eq_forced_iff :
    canonicalSelectedMode selection key stem = .forced ↔
      CanonicalProperPrefix key stem ∧
        ¬canonicalNodeInBootstrapRange selection key stem ∧
        ¬canonicalNodeInCandidateMode key stem := by
  by_cases hactive : CanonicalProperPrefix key stem
  · by_cases hbootstrap : canonicalNodeInBootstrapRange selection key stem
    · simp [canonicalSelectedMode, hactive, hbootstrap]
    · by_cases hcandidate : canonicalNodeInCandidateMode key stem
      · simp [canonicalSelectedMode, hactive, hbootstrap, hcandidate]
      · simp [canonicalSelectedMode, hactive, hbootstrap, hcandidate]
  · simp [canonicalSelectedMode, hactive]

end CanonicalSelectedMode

namespace CanonicalSelectedBudget

variable {matched : MatchedPrimeEstimatePackage}
  (selection : ConstantSelection matched)
  (fallback : DecoratedRootKey -> List Nat -> Real)
  {key : DecoratedRootKey} {stem : List Nat}

theorem eq_fallback_of_not_active
    (inactive : ¬CanonicalProperPrefix key stem) :
    canonicalSelectedBudget selection fallback key stem = fallback key stem := by
  simp [canonicalSelectedBudget, inactive]

theorem eq_fallback_of_active_of_low_range
    (active : CanonicalProperPrefix key stem)
    (hfrontier : canonicalNodeFrontier stem < selection.T)
    (htau : canonicalNodeRealTau key stem < selection.T) :
    canonicalSelectedBudget selection fallback key stem = fallback key stem := by
  simp [canonicalSelectedBudget, canonicalNodeInBootstrapRange, active,
    hfrontier, htau]

theorem eq_candidate_of_active_of_threshold_of_candidate
    (active : CanonicalProperPrefix key stem)
    (hthreshold : selection.T <= canonicalNodeFrontier stem)
    (hcandidate : canonicalNodeInCandidateMode key stem) :
    canonicalSelectedBudget selection fallback key stem =
      canonicalCandidateBudget selection key stem := by
  simp [canonicalSelectedBudget, canonicalNodeInBootstrapRange, active,
    not_lt_of_ge hthreshold, hcandidate]

theorem eq_candidate_of_active_of_tau_threshold_of_candidate
    (active : CanonicalProperPrefix key stem)
    (hthreshold : (selection.T : Real) <= canonicalNodeRealTau key stem)
    (hcandidate : canonicalNodeInCandidateMode key stem) :
    canonicalSelectedBudget selection fallback key stem =
      canonicalCandidateBudget selection key stem := by
  have hnotBootstrap :
      ¬canonicalNodeInBootstrapRange selection key stem := by
    intro hbootstrap
    exact (not_lt_of_ge hthreshold) hbootstrap.2
  simp [canonicalSelectedBudget, active, hnotBootstrap, hcandidate]

theorem eq_forced_of_active_of_threshold_of_not_candidate
    (active : CanonicalProperPrefix key stem)
    (hthreshold : selection.T <= canonicalNodeFrontier stem)
    (hforced : ¬canonicalNodeInCandidateMode key stem) :
    canonicalSelectedBudget selection fallback key stem =
      canonicalForcedBudget selection key stem := by
  simp [canonicalSelectedBudget, canonicalNodeInBootstrapRange, active,
    not_lt_of_ge hthreshold, hforced]

theorem eq_candidate_of_active_of_not_bootstrap_of_candidate
    (active : CanonicalProperPrefix key stem)
    (hbootstrap : ¬canonicalNodeInBootstrapRange selection key stem)
    (hcandidate : canonicalNodeInCandidateMode key stem) :
    canonicalSelectedBudget selection fallback key stem =
      canonicalCandidateBudget selection key stem := by
  simp [canonicalSelectedBudget, active, hbootstrap, hcandidate]

theorem eq_forced_of_active_of_not_bootstrap_of_not_candidate
    (active : CanonicalProperPrefix key stem)
    (hbootstrap : ¬canonicalNodeInBootstrapRange selection key stem)
    (hforced : ¬canonicalNodeInCandidateMode key stem) :
    canonicalSelectedBudget selection fallback key stem =
      canonicalForcedBudget selection key stem := by
  simp [canonicalSelectedBudget, active, hbootstrap, hforced]

end CanonicalSelectedBudget

namespace CanonicalProperPrefix

variable {key : DecoratedRootKey} {stem : List Nat}

/-- The numeric candidate predicate agrees with the choice-independent state
predicate at every active prefix. -/
theorem canonicalNodeInCandidateMode_iff
    (active : CanonicalProperPrefix key stem) :
    canonicalNodeInCandidateMode key stem ↔
      (active.state active.fiber_nonempty).InCandidateMode := by
  rfl

end CanonicalProperPrefix

namespace CanonicalForcedNode

variable {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

@[simp]
theorem canonicalNodeCurrent_eq_state_current
    (node : CanonicalForcedNode terminals stem words) :
    canonicalNodeCurrent key stem = node.state.current := rfl

@[simp]
theorem canonicalNodeFrontier_eq_state_frontier
    (node : CanonicalForcedNode terminals stem words) :
    canonicalNodeFrontier stem = node.state.frontier := rfl

theorem canonicalNodeInCandidateMode_iff
    (node : CanonicalForcedNode terminals stem words) :
    canonicalNodeInCandidateMode key stem ↔ node.state.InCandidateMode := by
  exact node.active.canonicalNodeInCandidateMode_iff

/-- Every represented forced node above `T` receives forced mode from the
global classifier. -/
theorem canonicalSelectedMode_eq_forced
    (node : CanonicalForcedNode terminals stem words)
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (hthreshold : selection.T <= node.state.frontier) :
    canonicalSelectedMode selection key stem = .forced := by
  apply CanonicalSelectedMode.eq_forced_of_active_of_threshold_of_not_candidate
  · exact node.active
  · rw [node.canonicalNodeFrontier_eq_state_frontier]
    exact hthreshold
  · intro hcandidate
    unfold canonicalNodeInCandidateMode at hcandidate
    rw [node.canonicalNodeCurrent_eq_state_current,
      node.canonicalNodeFrontier_eq_state_frontier] at hcandidate
    exact (not_lt_of_ge node.tau_le_frontier_rat) hcandidate

/-- At a represented forced parent above `T`, the global budget unfolds to
the exact forced potential. -/
theorem canonicalSelectedBudget_parent
    (node : CanonicalForcedNode terminals stem words)
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (hthreshold : selection.T <= node.state.frontier) :
    canonicalSelectedBudget selection fallback key stem =
      forcedW selection.A selection.a (sigma node.state.current : Real)
        node.realTau (node.state.frontier : Real) := by
  have hthreshold' : selection.T <= canonicalNodeFrontier stem := by
    rw [node.canonicalNodeFrontier_eq_state_frontier]
    exact hthreshold
  have hforced : ¬canonicalNodeInCandidateMode key stem := by
    intro hcandidate
    unfold canonicalNodeInCandidateMode at hcandidate
    rw [node.canonicalNodeCurrent_eq_state_current,
      node.canonicalNodeFrontier_eq_state_frontier] at hcandidate
    exact (not_lt_of_ge node.tau_le_frontier_rat) hcandidate
  rw [CanonicalSelectedBudget.eq_forced_of_active_of_threshold_of_not_candidate
    selection fallback node.active hthreshold' hforced]
  unfold canonicalForcedBudget
  rw [node.canonicalNodeCurrent_eq_state_current,
    node.canonicalNodeFrontier_eq_state_frontier]
  rfl

theorem threshold_le_child_frontier
    (node : CanonicalForcedNode terminals stem words)
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {p : Nat} (hp : p ∈ node.children)
    (hthreshold : selection.T <= node.state.frontier) :
    selection.T <= canonicalNodeFrontier (stem ++ [p]) := by
  rw [canonicalNodeFrontier, artificialFrontier_append_singleton]
  exact hthreshold.trans (node.child_frontier_lt hp).le

/-- Exact divisor-sum recurrence expressed only with the absolute prefix
values used by the global budget. -/
theorem sigma_canonicalChild
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    sigma (canonicalNodeCurrent key (stem ++ [p])) =
      sigma node.state.current * (p + 1) := by
  have hsigma := node.state.sigma_forcedChild
    (node.eligibleChildPrime hp) (node.isForcedPrime hp)
  rw [node.forcedChild_eq_childState hp] at hsigma
  simpa [canonicalNodeCurrent, childState, childActive] using hsigma

/-- Exact real threshold recurrence expressed with the global prefix value. -/
theorem realTau_canonicalChild
    (node : CanonicalForcedNode terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    ((tau (canonicalNodeCurrent key (stem ++ [p])) : Rat) : Real) =
      forcedChildTau node.realTau (p : Real) := by
  have htau := node.realTau_forcedChild hp
  dsimp only at htau
  rw [node.forcedChild_eq_childState hp] at htau
  simpa [canonicalNodeCurrent, childState, childActive] using htau

/-- A rho-exit child receives the candidate budget, which is exactly the
packaged candidate terminal potential required by the forced constructor. -/
theorem canonicalSelectedBudget_exit
    (node : CanonicalForcedNode terminals stem words)
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (hthreshold : selection.T <= node.state.frontier)
    {p : Nat} (hp : p ∈ node.exits) :
    canonicalSelectedBudget selection fallback key (stem ++ [p]) =
      packagedCandidateTerminalPotential matched.estimate selection.K
        (sigma node.state.current) p := by
  let hpChildren := (node.mem_exits_iff.mp hp).1
  have hactive : CanonicalProperPrefix key (stem ++ [p]) :=
    node.childActive hpChildren
  have hthresholdChild :=
    node.threshold_le_child_frontier selection hpChildren hthreshold
  have hcandidate : canonicalNodeInCandidateMode key (stem ++ [p]) := by
    rw [(node.childActive hpChildren).canonicalNodeInCandidateMode_iff]
    exact node.exit_child_inCandidateMode hp
  rw [CanonicalSelectedBudget.eq_candidate_of_active_of_threshold_of_candidate
    selection fallback hactive hthresholdChild hcandidate]
  rw [packagedCandidateTerminalPotential_eq_finite
    matched.estimate matched.agreement]
  unfold canonicalCandidateBudget finiteCandidateTerminalPotential
  rw [node.sigma_canonicalChild hpChildren]
  simp [canonicalNodeFrontier]

/-- A rho-continuing child receives the forced child potential required by
the forced constructor. -/
theorem canonicalSelectedBudget_continuing
    (node : CanonicalForcedNode terminals stem words)
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (hthreshold : selection.T <= node.state.frontier)
    {p : Nat} (hp : p ∈ node.continuing) :
    canonicalSelectedBudget selection fallback key (stem ++ [p]) =
      forcedChildPotential selection.A selection.a
        (sigma node.state.current) node.realTau p := by
  let hpChildren := (node.mem_continuing_iff.mp hp).1
  have hactive : CanonicalProperPrefix key (stem ++ [p]) :=
    node.childActive hpChildren
  have hthresholdChild :=
    node.threshold_le_child_frontier selection hpChildren hthreshold
  have hforced : ¬canonicalNodeInCandidateMode key (stem ++ [p]) := by
    rw [(node.childActive hpChildren).canonicalNodeInCandidateMode_iff]
    exact node.continuing_child_not_inCandidateMode hp
  rw [CanonicalSelectedBudget.eq_forced_of_active_of_threshold_of_not_candidate
    selection fallback hactive hthresholdChild hforced]
  unfold canonicalForcedBudget forcedW forcedChildPotential
  rw [node.sigma_canonicalChild hpChildren,
    node.realTau_canonicalChild hpChildren]
  simp only [canonicalNodeFrontier, artificialFrontier_append_singleton]
  have htauPos : 0 < node.realTau := zero_lt_one.trans_le node.one_le_realTau
  have htauLt : node.realTau < (p : Real) := by
    unfold realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp
        (node.isForcedPrime hpChildren))
  rw [frontier_div_forcedChildTau htauPos htauLt]
  norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- The global high-frontier budget eliminates all three budget assumptions
of the local canonical forced-node constructor. -/
def toGlobalForcedBoundaryWitness
    (node : CanonicalForcedNode terminals stem words)
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (fallback : DecoratedRootKey -> List Nat -> Real)
    (hthreshold : selection.T <= node.state.frontier) :
    ForcedBoundaryWitness matched.estimate
      (canonicalSelectedBudget selection fallback key) stem node.children :=
  node.toForcedBoundaryWitness selection
    (canonicalSelectedBudget selection fallback key) hthreshold
    (fun _p hp => node.canonicalSelectedBudget_exit selection fallback
      hthreshold hp)
    (fun _p hp => node.canonicalSelectedBudget_continuing selection fallback
      hthreshold hp)
    (node.canonicalSelectedBudget_parent selection fallback hthreshold)

end CanonicalForcedNode

end

end LeanProofs.E469.Main
