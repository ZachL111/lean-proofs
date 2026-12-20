-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalBudgetFacts.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalConstructorAssembly
import LeanProofs.E469.Main.CanonicalRootBudget
import LeanProofs.E469.Main.CandidateBoundary

/-!
# Canonical boundary budget facts

This module proves the two arithmetic fields of
`CanonicalConstructorRemainingInputs`. The scan-aware budget is nonnegative
at every prefix, and its value at a nonempty terminal is the exact charge on
the final candidate edge.
-/

namespace LeanProofs.E469.Main

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Elementary coefficient and sign facts -/

namespace BootstrapCertificate

/-- The first coefficient of a certified bootstrap table is nonnegative.
The default value for an empty table is zero. -/
theorem headD_nonneg {rows : List BootstrapRow} {coefficients : List Real}
    (certificate : BootstrapCertificate rows coefficients) :
    0 <= coefficients.headD 0 := by
  cases certificate with
  | nil => simp
  | cons hnonneg _ _ _ => simpa using hnonneg

end BootstrapCertificate

/-- Every coefficient selected by the uniform backward table is
nonnegative, including the zero value after the table has ended. -/
theorem uniformBootstrapCoefficient_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (frontier : Nat) :
    0 <= uniformBootstrapCoefficient selection frontier := by
  unfold uniformBootstrapCoefficient
  exact (concreteBootstrapRows_certified
    (uniformBootstrapRowsFrom selection frontier)).headD_nonneg

/-- The selected candidate constant is positive. -/
theorem ConstantSelection.K_pos
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) :
    0 < selection.K :=
  lt_of_le_of_lt matched.estimate.H_nonneg selection.K_gt_H

/-! ## Exact terminal identities -/

namespace CanonicalRootFiber.LastEdge

/-- At a nonempty terminal word, the candidate budget is exactly the charge
of its final candidate edge. -/
theorem canonicalCandidateBudget_eq_candidateChildCharge
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} {terminal : CanonicalRootFiber key}
    (edge : CanonicalRootFiber.LastEdge terminal) :
    canonicalCandidateBudget selection key terminal.word =
      ArithmeticTreeState.candidateChildCharge selection.K
        edge.stateBefore edge.label := by
  let hexists : ∃ endpoint : CanonicalRootFiber key,
      endpoint.word ≠ [] :=
    Exists.intro terminal edge.word_ne_nil
  have eligible : edge.stateBefore.EligibleChildPrime edge.label := by
    unfold stateBefore
    exact CanonicalRootFiber.eligibleChildPrime_nextLabel hexists terminal
      edge.word_ne_nil edge.stem edge.label (by rw [edge.word_eq])
  have current_eq :
      canonicalNodeCurrent key (edge.stem ++ [edge.label]) =
        edge.stateBefore.current * edge.label := by
    calc
      canonicalNodeCurrent key (edge.stem ++ [edge.label]) =
          (key.value * edge.stem.prod) * edge.label := by
        simp [canonicalNodeCurrent, List.prod_append, Nat.mul_assoc]
      _ = edge.stateBefore.current * edge.label := by
        unfold stateBefore
        rfl
  unfold canonicalCandidateBudget
    ArithmeticTreeState.candidateChildCharge
    finiteCandidateTerminalPotential
  rw [edge.word_eq, current_eq,
    sigma_mul_prime eligible.prime eligible.coprime_current]
  simp [canonicalNodeFrontier]

end CanonicalRootFiber.LastEdge

/-- The candidate budget is nonnegative at every canonical terminal prefix.
The empty word uses the sentinel-one formula; a nonempty word uses its final
candidate edge. -/
theorem canonicalCandidateBudget_nonneg_of_terminal
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} {stem : List Nat}
    (terminalPrefix : CanonicalTerminalPrefix key stem) :
    0 <= canonicalCandidateBudget selection key stem := by
  obtain ⟨terminal, rfl⟩ := terminalPrefix
  by_cases hword : terminal.word = []
  · rw [hword, canonicalCandidateBudget_nil_eq]
    exact add_nonneg (Real.log_natCast_nonneg _) selection.K_pos.le
  · let edge : CanonicalRootFiber.LastEdge terminal :=
      Classical.choice (terminal.lastEdge_nonempty hword)
    rw [edge.canonicalCandidateBudget_eq_candidateChildCharge selection]
    exact (candidateTerminalLower_pos matched.estimate).le.trans
      (edge.candidateTerminalLower_le_candidateChildCharge
        matched.estimate matched.agreement selection.K_gt_H)

/-! ## Nonnegativity of the nested fallbacks -/

/-- The trie-independent bootstrap fallback is nonnegative everywhere. -/
theorem canonicalBootstrapFallback_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) :
    0 <= canonicalBootstrapFallback selection key stem := by
  by_cases active : CanonicalProperPrefix key stem
  · rw [canonicalBootstrapFallback_of_active selection active]
    apply mul_nonneg (uniformBootstrapCoefficient_nonneg selection _)
    have hlog :
        0 <= Real.log (sigma (canonicalNodeCurrent key stem) : Real) :=
      Real.log_natCast_nonneg _
    linarith
  · by_cases terminalPrefix : CanonicalTerminalPrefix key stem
    · rw [canonicalBootstrapFallback_of_terminal selection terminalPrefix]
      exact canonicalCandidateBudget_nonneg_of_terminal selection
        terminalPrefix
    · simp [canonicalBootstrapFallback, active, terminalPrefix]

/-- The scan fallback is nonnegative. A recognized high-candidate scan step
uses a positive formal candidate charge; every other prefix uses the
nonnegative bootstrap fallback. -/
theorem canonicalScanFallback_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) :
    0 <= canonicalScanFallback selection
      (canonicalBootstrapFallback selection) key stem := by
  unfold canonicalScanFallback
  cases predecessor : canonicalPredecessor stem with
  | none =>
      exact canonicalBootstrapFallback_nonneg selection key stem
  | some parentAndLabel =>
      rcases parentAndLabel with ⟨parent, label⟩
      change 0 <=
        (if CanonicalCandidateScanStep selection key parent label then
          finiteCandidateTerminalPotential selection.K
            (sigma (canonicalNodeCurrent key parent)) label
        else
          canonicalBootstrapFallback selection key stem)
      by_cases scanStep :
          CanonicalCandidateScanStep selection key parent label
      · rw [if_pos scanStep]
        obtain ⟨active, _threshold, candidate, eligible, candidatePrime⟩ :=
          scanStep
        let state := active.state active.fiber_nonempty
        have current_eq :
            canonicalNodeCurrent key parent = state.current := by
          exact (active.state_current active.fiber_nonempty).symm
        rw [current_eq]
        change 0 <= state.candidateChildCharge selection.K label
        exact (state.candidateChildCharge_pos matched.estimate
          matched.agreement eligible.prime candidatePrime
          selection.K_gt_H).le
      · rw [if_neg scanStep]
        exact canonicalBootstrapFallback_nonneg selection key stem

/-! ## Candidate and forced parent budgets -/

/-- An active candidate-mode prefix has a nonnegative candidate budget. The
sentinel-one frontier is evaluated directly; every frontier at least two
uses the finite Mertens residual estimate. -/
theorem canonicalCandidateBudget_nonneg_of_active
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} {stem : List Nat}
    (active : CanonicalProperPrefix key stem)
    (candidate : canonicalNodeInCandidateMode key stem) :
    0 <= canonicalCandidateBudget selection key stem := by
  let state := active.state active.fiber_nonempty
  have current_eq : canonicalNodeCurrent key stem = state.current := by
    exact (active.state_current active.fiber_nonempty).symm
  have frontier_eq : canonicalNodeFrontier stem = state.frontier := rfl
  have stateCandidate : state.InCandidateMode :=
    active.canonicalNodeInCandidateMode_iff.mp candidate
  unfold canonicalCandidateBudget
  rw [current_eq, frontier_eq]
  by_cases frontier_one : state.frontier = 1
  · rw [frontier_one, finiteCandidateFrontier_potential]
    simp only [finitePrimeC_one, finitePrimeR, finitePrimeS_one,
      sub_zero, one_mul]
    exact add_nonneg (Real.log_natCast_nonneg _) selection.K_pos.le
  · have sigma_pos : 0 < sigma state.current :=
      lt_of_le_of_lt (Nat.zero_le (2 * state.current)) state.weird.1.2
    have frontier_two_le : 2 <= state.frontier := by
      have one_le : 1 <= state.frontier := by
        simpa using state.sentinel_le_frontier
      omega
    exact ArithmeticTreeState.FiniteCandidatePrimeScan.finiteCandidateFrontier_potential_nonneg
      matched.estimate
        matched.agreement sigma_pos frontier_two_le
        (state.frontier_lt_sigma_of_candidateMode stateCandidate).le
        selection.K_gt_H

/-- An active forced-mode prefix has a nonnegative forced budget. -/
theorem canonicalForcedBudget_nonneg_of_active
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} {stem : List Nat}
    (active : CanonicalProperPrefix key stem) :
    0 <= canonicalForcedBudget selection key stem := by
  let state := active.state active.fiber_nonempty
  have current_eq : canonicalNodeCurrent key stem = state.current := by
    exact (active.state_current active.fiber_nonempty).symm
  have frontier_eq : canonicalNodeFrontier stem = state.frontier := rfl
  have sigma_pos : 0 < sigma state.current := by
    simpa [sigma] using ArithmeticFunction.sigma_pos 1 state.current
      state.weird.1.1.ne'
  have sigma_one_le : (1 : Real) <= sigma state.current := by
    exact_mod_cast sigma_pos
  have frontier_one_le : (1 : Real) <= state.frontier := by
    exact_mod_cast (show 1 <= state.frontier by
      simpa using state.sentinel_le_frontier)
  unfold canonicalForcedBudget
  rw [current_eq, frontier_eq]
  exact forcedW_nonneg selection.A_nonneg sigma_one_le frontier_one_le

/-! ## Global boundary facts -/

/-- The final scan-aware canonical boundary budget is nonnegative at every
key and every prefix. -/
theorem canonicalBoundaryBudget_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) :
    0 <= canonicalBoundaryBudget selection key stem := by
  unfold canonicalBoundaryBudget canonicalScanBudget
  by_cases active : CanonicalProperPrefix key stem
  · by_cases low : canonicalNodeInBootstrapRange selection key stem
    · rw [CanonicalSelectedBudget.eq_fallback_of_active_of_low_range
        selection
        (canonicalScanFallback selection
          (canonicalBootstrapFallback selection)) active low.1 low.2]
      exact canonicalScanFallback_nonneg selection key stem
    · by_cases candidate : canonicalNodeInCandidateMode key stem
      · rw [CanonicalSelectedBudget.eq_candidate_of_active_of_not_bootstrap_of_candidate
          selection
          (canonicalScanFallback selection
            (canonicalBootstrapFallback selection)) active low candidate]
        exact canonicalCandidateBudget_nonneg_of_active selection active
          candidate
      · rw [CanonicalSelectedBudget.eq_forced_of_active_of_not_bootstrap_of_not_candidate
          selection
          (canonicalScanFallback selection
            (canonicalBootstrapFallback selection)) active low candidate]
        exact canonicalForcedBudget_nonneg_of_active selection active
  · rw [CanonicalSelectedBudget.eq_fallback_of_not_active selection
      (canonicalScanFallback selection
        (canonicalBootstrapFallback selection)) active]
    exact canonicalScanFallback_nonneg selection key stem


theorem canonicalBoundaryBudget_terminal_eq
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} (terminal : CanonicalRootFiber key)
    (edge : CanonicalRootFiber.LastEdge terminal) :
    canonicalBoundaryBudget selection key terminal.word =
      ArithmeticTreeState.candidateChildCharge selection.K
        edge.stateBefore edge.label := by
  let terminalPrefix : CanonicalTerminalPrefix key terminal.word :=
    ⟨terminal, rfl⟩
  let terminalPrefixAtEdge :
      CanonicalTerminalPrefix key (edge.stem ++ [edge.label]) :=
    ⟨terminal, edge.word_eq⟩
  have inactive : ¬CanonicalProperPrefix key terminal.word :=
    not_canonicalProperPrefix_of_terminalPrefix terminalPrefix
  unfold canonicalBoundaryBudget canonicalScanBudget
  rw [CanonicalSelectedBudget.eq_fallback_of_not_active selection
    (canonicalScanFallback selection
      (canonicalBootstrapFallback selection)) inactive]
  rw [edge.word_eq]
  simp only [canonicalScanFallback,
    canonicalPredecessor_append_singleton]
  by_cases scanStep :
      CanonicalCandidateScanStep selection key edge.stem edge.label
  · rw [if_pos scanStep]
    unfold ArithmeticTreeState.candidateChildCharge
    have current_eq :
        canonicalNodeCurrent key edge.stem = edge.stateBefore.current := by
      unfold CanonicalRootFiber.LastEdge.stateBefore
      exact (CanonicalRootFiber.stateBeforeNextLabel_current
        (Exists.intro terminal edge.word_ne_nil) terminal edge.word_ne_nil
          edge.stem edge.label (by rw [edge.word_eq])).symm
    rw [current_eq]
  · rw [if_neg scanStep]
    rw [canonicalBootstrapFallback_of_terminal selection
      terminalPrefixAtEdge]
    simpa only [edge.word_eq] using
      edge.canonicalCandidateBudget_eq_candidateChildCharge selection

/-! ## Completed constructor input -/

/-- The canonical boundary budget discharges every remaining constructor
input without additional hypotheses. Bootstrap witnesses and their scan
transport are constructed automatically by `CanonicalConstructorAssembly`. -/
def toReducedCanonicalConstructorInputs
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) :
    CanonicalConstructorRemainingInputs selection where
  budget_nonneg := canonicalBoundaryBudget_nonneg selection
  terminal_budget_eq := fun key terminal edge =>
    canonicalBoundaryBudget_terminal_eq selection (key := key) terminal edge

end

end LeanProofs.E469.Main
