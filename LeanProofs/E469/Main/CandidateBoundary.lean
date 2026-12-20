-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CandidateBoundary.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ArithmeticTreeState
import LeanProofs.E469.Main.PrimeFunctions
import LeanProofs.E469.Main.TerminalPotential
import LeanProofs.E469.Main.TreeBoundary
import Mathlib.Tactic

/-!
# Candidate arithmetic boundary

This module connects actual arithmetic children at a weird state to the exact
finite candidate telescoping identity. Package matching remains an explicit
hypothesis. Candidate hits and misses use the same child potential. Forced
starts are represented by a separate pointwise charge, whose domination is
an explicit forced-excursion input.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

namespace ArithmeticTreeState

variable {ctx : ArithmeticTreeContext}

/-- Candidate mode at an arithmetic state, in the manuscript's rational
notation. -/
def InCandidateMode (state : ArithmeticTreeState ctx) : Prop :=
  (state.frontier : Rat) < tau state.current

/-- A candidate miss returns to candidate mode. -/
theorem candidateMissChild_inCandidateMode
    (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) (hcandidate : state.IsCandidatePrime p)
    (hmiss : state.CandidateMiss p) :
    (state.candidateMissChild p hp hmiss).InCandidateMode := by
  have hchildWeird : Weird (state.current * p) :=
    (state.weird_mul_iff_candidateMiss hp).mpr hmiss
  have htau := prime_lt_tau_mul_prime_of_candidate state.weird hchildWeird
    hp.prime hp.coprime_current hcandidate
  simpa only [InCandidateMode, candidateMissChild, extendWithWeird_frontier,
    extendWithWeird_current] using htau

/-- The three exact arithmetic classes of an eligible child of a candidate
node. -/
inductive EligibleCandidateNodeChild
    (state : ArithmeticTreeState ctx) (p : Nat) : Prop
  | hit : state.EligibleChildPrime p -> state.IsCandidatePrime p ->
      state.CandidateHit p -> EligibleCandidateNodeChild state p
  | miss : state.EligibleChildPrime p -> state.IsCandidatePrime p ->
      state.CandidateMiss p -> EligibleCandidateNodeChild state p
  | forcedStart : state.EligibleChildPrime p -> state.IsForcedPrime p ->
      EligibleCandidateNodeChild state p

/-- Every eligible child is a candidate hit, a candidate miss, or the start
of a forced excursion. -/
theorem classify_eligible_candidate_node_child
    (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) :
    state.EligibleCandidateNodeChild p := by
  rcases state.candidatePrime_or_forcedPrime p with hcandidate | hforced
  · by_cases hhit : state.CandidateHit p
    · exact .hit hp hcandidate hhit
    · exact .miss hp hcandidate hhit
  · exact .forcedStart hp hforced

/-- The candidate range implies the elementary bound `p <= sigma`. -/
theorem candidatePrime_le_sigma (state : ArithmeticTreeState ctx) {p : Nat}
    (hcandidate : state.IsCandidatePrime p) : p <= sigma state.current := by
  have hgap : 1 <= leastGap state.current := state.weird.leastGap_pos
  calc
    p = p * 1 := by simp
    _ <= p * leastGap state.current := Nat.mul_le_mul_left p hgap
    _ <= sigma state.current := hcandidate

/-- Candidate mode puts the artificial frontier below the divisor sum. -/
theorem frontier_lt_sigma_of_candidateMode
    (state : ArithmeticTreeState ctx) (hmode : state.InCandidateMode) :
    state.frontier < sigma state.current := by
  have hgapRat : (0 : Rat) < leastGap state.current := by
    exact_mod_cast state.weird.leastGap_pos
  have hmulRat : (state.frontier : Rat) * leastGap state.current <
      sigma state.current := by
    rw [InCandidateMode, tau, lt_div_iff₀ hgapRat] at hmode
    exact hmode
  have hmulNat : state.frontier * leastGap state.current <
      sigma state.current := by
    exact_mod_cast hmulRat
  have hfrontierMul : state.frontier <=
      state.frontier * leastGap state.current := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left state.frontier
      state.weird.leastGap_pos
  exact hfrontierMul.trans_lt hmulNat

/-- The rational threshold is at most the divisor sum because the least gap
is a positive integer. -/
theorem tau_le_sigma (state : ArithmeticTreeState ctx) :
    tau state.current <= (sigma state.current : Rat) := by
  rw [tau]
  have hsigma : (0 : Rat) <= sigma state.current := by positivity
  have hgap : (1 : Rat) <= leastGap state.current := by
    exact_mod_cast state.weird.leastGap_pos
  exact div_le_self hsigma hgap

/-- Real casting preserves the arithmetic threshold bound. -/
theorem realCast_tau_le_sigma (state : ArithmeticTreeState ctx) :
    ((tau state.current : Rat) : Real) <= (sigma state.current : Real) := by
  exact_mod_cast state.tau_le_sigma

/-! ## Formal and actual child charges -/

/-- The common formal charge assigned to a child labelled by `p`. -/
def candidateChildCharge (K : Real) (state : ArithmeticTreeState ctx)
    (p : Nat) : Real :=
  finiteCandidateTerminalPotential K (sigma state.current) p

/-- The reciprocal-prime weighted version of the formal child charge. -/
def candidateChildEdgeCost (K : Real) (state : ArithmeticTreeState ctx)
    (p : Nat) : Real :=
  state.candidateChildCharge K p / (p : Real)

/-- The common child charge is the numeric candidate frontier potential at
the child divisor sum and frontier. -/
theorem candidateChildCharge_eq_finitePotential
    (K : Real) (state : ArithmeticTreeState ctx) (p : Nat) :
    state.candidateChildCharge K p =
      (finiteCandidateFrontier
        (Real.log ((sigma state.current * (p + 1) : Nat) : Real)) K p).potential :=
  rfl

/-- The explicit candidate edge cost is the reciprocal-weighted common child
charge. -/
theorem finitePrimeEdgeCost_eq_candidateChildEdgeCost
    (K : Real) (state : ArithmeticTreeState ctx) (p : Nat) :
    finitePrimeEdgeCost (Real.log (sigma state.current : Real)) K p =
      state.candidateChildEdgeCost K p := by
  have hsigmaPos : 0 < sigma state.current := by
    exact lt_of_le_of_lt (Nat.zero_le (2 * state.current)) state.weird.1.2
  have hsigmaReal : (sigma state.current : Real) ≠ 0 := by
    exact_mod_cast hsigmaPos.ne'
  have hpOneReal : ((p + 1 : Nat) : Real) ≠ 0 := by positivity
  unfold finitePrimeEdgeCost candidateChildEdgeCost candidateChildCharge
    finiteCandidateTerminalPotential finiteCandidateFrontier
    CandidateFrontier.potential finitePrimeC finitePrimeR
  rw [Nat.cast_mul, Real.log_mul hsigmaReal hpOneReal]
  norm_num [Nat.cast_add, Nat.cast_one]
  ring

/-- Package matching transfers the analytic terminal lower bound to the
common finite child charge. -/
theorem candidateTerminalLower_le_candidateChildCharge
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : p.Prime) (hcandidate : state.IsCandidatePrime p)
    (hKH : pkg.H < K) :
    candidateTerminalLower pkg <= state.candidateChildCharge K p := by
  exact finiteCandidateTerminalPotential_lower pkg hmatch hp
    (state.candidatePrime_le_sigma hcandidate) hKH

/-- Every formal candidate-range child charge is strictly positive. -/
theorem candidateChildCharge_pos
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : p.Prime) (hcandidate : state.IsCandidatePrime p)
    (hKH : pkg.H < K) :
    0 < state.candidateChildCharge K p :=
  (candidateTerminalLower_pos pkg).trans_le
    (state.candidateTerminalLower_le_candidateChildCharge pkg hmatch hp
      hcandidate hKH)

/-- Formal candidate edge costs are nonnegative, including terms later
removed because the prime is arithmetically ineligible. -/
theorem finitePrimeEdgeCost_nonneg
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : p.Prime) (hcandidate : state.IsCandidatePrime p)
    (hKH : pkg.H < K) :
    0 <= finitePrimeEdgeCost (Real.log (sigma state.current : Real)) K p := by
  rw [state.finitePrimeEdgeCost_eq_candidateChildEdgeCost K p]
  exact div_nonneg
    (state.candidateChildCharge_pos pkg hmatch hp hcandidate hKH).le
    (Nat.cast_nonneg p)

/-- Pointwise actual charges for the two candidate-range child classes. The
fields are local hypotheses, not a global child-sum inequality. -/
structure CandidateChildCharges (state : ArithmeticTreeState ctx) (K : Real) where
  hitCost : Nat -> Real
  missCost : Nat -> Real
  hitCost_nonneg : forall p, 0 <= hitCost p
  missCost_nonneg : forall p, 0 <= missCost p
  hitCost_le : forall p, state.EligibleChildPrime p ->
    state.IsCandidatePrime p -> state.CandidateHit p ->
    hitCost p <= state.candidateChildCharge K p
  missCost_le : forall p, state.EligibleChildPrime p ->
    state.IsCandidatePrime p -> state.CandidateMiss p ->
    missCost p <= state.candidateChildCharge K p

namespace CandidateChildCharges

/-- Select the actual charge dictated by the exact arithmetic class. -/
def classifiedCost {state : ArithmeticTreeState ctx} {K : Real}
    (costs : CandidateChildCharges state K) (p : Nat) : Real := by
  classical
  exact if state.CandidateHit p then costs.hitCost p else costs.missCost p

/-- The selected actual charge is nonnegative. -/
theorem classifiedCost_nonneg {state : ArithmeticTreeState ctx} {K : Real}
    (costs : CandidateChildCharges state K) (p : Nat) :
    0 <= costs.classifiedCost p := by
  classical
  unfold classifiedCost
  split
  · exact costs.hitCost_nonneg p
  · exact costs.missCost_nonneg p

/-- Every eligible selected charge is pointwise bounded by the common formal
candidate child potential. -/
theorem classifiedCost_le_candidateChildCharge
    {state : ArithmeticTreeState ctx} {K : Real}
    (costs : CandidateChildCharges state K) {p : Nat}
    (hp : state.EligibleChildPrime p)
    (hcandidate : state.IsCandidatePrime p) :
    costs.classifiedCost p <= state.candidateChildCharge K p := by
  classical
  unfold classifiedCost
  split <;> rename_i hhit
  · exact costs.hitCost_le p hp hcandidate hhit
  · exact costs.missCost_le p hp hcandidate hhit

/-- Candidate hits and misses canonically use the formal child potential. -/
def canonicalCandidateCharges (state : ArithmeticTreeState ctx) (K : Real)
    (hformalNonneg : forall p, 0 <= state.candidateChildCharge K p) :
    CandidateChildCharges state K where
  hitCost := state.candidateChildCharge K
  missCost := state.candidateChildCharge K
  hitCost_nonneg := hformalNonneg
  missCost_nonneg := hformalNonneg
  hitCost_le := by simp
  missCost_le := by simp

end CandidateChildCharges

/-! ## Finite ordered candidate scans -/

namespace IsConsecutivePrimePath

/-- Every member of a consecutive prime path lies above its starting
frontier. -/
theorem all_gt_start {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) :
    ∀ p ∈ ps, r < p := by
  induction ps generalizing r with
  | nil => simp
  | cons p ps ih =>
      rcases hpath with ⟨hnext, htail⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hnext.lt
      · exact hnext.lt.trans (ih htail q hq)

/-- Consecutive prime paths are strictly increasing. -/
theorem pairwise_lt {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) :
    ps.Pairwise (fun p q => p < q) := by
  induction ps generalizing r with
  | nil => simp
  | cons p ps ih =>
      rcases hpath with ⟨_, htail⟩
      rw [List.pairwise_cons]
      exact ⟨IsConsecutivePrimePath.all_gt_start htail, ih htail⟩

/-- Consecutive prime paths have no repeated labels. -/
theorem nodup {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) : ps.Nodup :=
  (IsConsecutivePrimePath.pairwise_lt hpath).imp fun hlt => Nat.ne_of_lt hlt

/-- A bound on the start and every path label bounds the final frontier. -/
theorem finalPrimeFrontier_le {r bound : Nat} {ps : List Nat}
    (hstart : r ≤ bound) (hall : ∀ p ∈ ps, p ≤ bound) :
    finalPrimeFrontier r ps ≤ bound := by
  induction ps generalizing r with
  | nil => exact hstart
  | cons p ps ih =>
      apply ih (r := p) (hall p (by simp))
      intro q hq
      exact hall q (by simp [hq])

/-- A rational bound on the start and every path label bounds the cast final
frontier. -/
theorem natCast_finalPrimeFrontier_le {r : Nat} {bound : Rat} {ps : List Nat}
    (hstart : (r : Rat) <= bound)
    (hall : forall p, p ∈ ps -> (p : Rat) <= bound) :
    (finalPrimeFrontier r ps : Rat) <= bound := by
  induction ps generalizing r with
  | nil => exact hstart
  | cons p ps ih =>
      apply ih (r := p) (hall p (by simp))
      intro q hq
      exact hall q (by simp [hq])

/-- The final frontier is at least the starting frontier. -/
theorem start_le_finalPrimeFrontier {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) :
    r ≤ finalPrimeFrontier r ps := by
  induction ps generalizing r with
  | nil => exact le_rfl
  | cons p ps ih =>
      exact hpath.1.lt.le.trans (ih hpath.2)

/-- Every label on a consecutive prime path is at most its final frontier. -/
theorem member_le_finalPrimeFrontier {r p : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) (hp : p ∈ ps) :
    p <= finalPrimeFrontier r ps := by
  induction ps generalizing r with
  | nil => simp at hp
  | cons q qs ih =>
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact IsConsecutivePrimePath.start_le_finalPrimeFrontier hpath.2
      · exact ih hpath.2 hp

end IsConsecutivePrimePath

/-- A finite initial consecutive scan whose labels all lie in the candidate
range of one fixed arithmetic parent. -/
structure FiniteCandidatePrimeScan (state : ArithmeticTreeState ctx) where
  primes : List Nat
  consecutive : IsConsecutivePrimePath state.frontier primes
  candidateRange : ∀ p ∈ primes, state.IsCandidatePrime p

namespace FiniteCandidatePrimeScan

/-- A scan is complete when it contains every eligible prime in the fixed
parent's candidate range. -/
def Complete {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state) : Prop :=
  ∀ p, state.EligibleChildPrime p → state.IsCandidatePrime p →
    p ∈ scan.primes

/-- The actual candidate child set obtained by deleting arithmetically
ineligible primes from the full consecutive scan. -/
def eligibleFinset {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state) : Finset Nat := by
  classical
  exact scan.primes.toFinset.filter state.EligibleChildPrime

theorem mem_eligibleFinset {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state) {p : Nat} :
    p ∈ scan.eligibleFinset ↔
      p ∈ scan.primes ∧ state.EligibleChildPrime p := by
  classical
  simp [eligibleFinset]

/-- For a complete scan, the filtered finset is exactly the full set of
eligible candidate-range primes. -/
theorem mem_eligibleFinset_iff_of_complete
    {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state) (hcomplete : scan.Complete)
    {p : Nat} :
    p ∈ scan.eligibleFinset ↔
      state.EligibleChildPrime p ∧ state.IsCandidatePrime p := by
  constructor
  · intro hp
    have hpData := scan.mem_eligibleFinset.mp hp
    exact ⟨hpData.2, scan.candidateRange p hpData.1⟩
  · rintro ⟨hpEligible, hpCandidate⟩
    exact scan.mem_eligibleFinset.mpr
      ⟨hcomplete p hpEligible hpCandidate, hpEligible⟩

/-- The eligible child set is a subset of the full scan set. -/
theorem eligibleFinset_subset {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state) :
    scan.eligibleFinset ⊆ scan.primes.toFinset := by
  classical
  exact Finset.filter_subset _ _

/-- Every scan label is prime. -/
theorem prime {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state) {p : Nat}
    (hp : p ∈ scan.primes) : p.Prime :=
  scan.consecutive.all_prime p hp

/-- The scan has no repeated labels. -/
theorem nodup {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state) : scan.primes.Nodup :=
  IsConsecutivePrimePath.nodup scan.consecutive

/-- The final scan frontier remains below the parent divisor sum. -/
theorem finalFrontier_le_sigma {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state)
    (hstart : state.frontier ≤ sigma state.current) :
    finalPrimeFrontier state.frontier scan.primes ≤ sigma state.current := by
  apply IsConsecutivePrimePath.finalPrimeFrontier_le hstart
  intro p hp
  exact state.candidatePrime_le_sigma (scan.candidateRange p hp)

/-- A candidate-mode scan stops no later than the exact rational threshold
`tau` of its arithmetic parent. -/
theorem finalFrontier_le_tau {state : ArithmeticTreeState ctx}
    (scan : FiniteCandidatePrimeScan state) (hmode : state.InCandidateMode) :
    (finalPrimeFrontier state.frontier scan.primes : Rat) <=
      tau state.current := by
  apply IsConsecutivePrimePath.natCast_finalPrimeFrontier_le hmode.le
  intro p hp
  exact (state.isCandidatePrime_iff_le_tau p).mp
    (scan.candidateRange p hp)

/-- Package matching and `K > H` make a finite candidate residual
nonnegative whenever its frontier lies between two and the divisor sum. -/
theorem finiteCandidateFrontier_potential_nonneg
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} {sigmaValue x : Nat}
    (hsigma : 0 < sigmaValue) (hx : 2 ≤ x)
    (hxsigma : x ≤ sigmaValue) (hKH : pkg.H < K) :
    0 ≤ (finiteCandidateFrontier
      (Real.log (sigmaValue : Real)) K x).potential := by
  rw [← packagedCandidateFrontier_eq_finiteCandidateFrontier
    pkg hmatch (Real.log (sigmaValue : Real)) K x]
  have hxReal : (3 / 2 : Real) ≤ x := by
    exact (by norm_num : (3 / 2 : Real) ≤ 2).trans (by exact_mod_cast hx)
  have hxPos : (0 : Real) < x := by exact_mod_cast (zero_lt_two.trans_le hx)
  have hsigmaReal : (0 : Real) < sigmaValue := by exact_mod_cast hsigma
  have hlog : Real.log (x : Real) ≤ Real.log (sigmaValue : Real) := by
    exact Real.log_le_log hxPos (by exact_mod_cast hxsigma)
  have hb := (candidateB_bounds pkg (K := K) (x := (x : Real)) hxReal).1
  have hbracket : 0 ≤
      Real.log (sigmaValue : Real) + candidateR pkg K (x : Real) := by
    simp only [candidateB, candidateR] at hb ⊢
    linarith
  exact mul_nonneg (pkg.C_nonneg (x : Real)) hbracket

/-- At a genuine candidate-mode state with frontier at least two, the exact
residual after any finite candidate scan is nonnegative. -/
theorem residual_nonneg_of_candidateMode
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : FiniteCandidatePrimeScan state)
    (hmode : state.InCandidateMode) (hfrontier : 2 ≤ state.frontier)
    (hKH : pkg.H < K) :
    0 ≤ (finiteCandidateFrontier
      (Real.log (sigma state.current : Real)) K
        (finalPrimeFrontier state.frontier scan.primes)).potential := by
  apply finiteCandidateFrontier_potential_nonneg pkg hmatch
    (lt_of_le_of_lt (Nat.zero_le (2 * state.current)) state.weird.1.2)
  · exact hfrontier.trans
      (IsConsecutivePrimePath.start_le_finalPrimeFrontier scan.consecutive)
  · exact scan.finalFrontier_le_sigma
      (state.frontier_lt_sigma_of_candidateMode hmode).le
  · exact hKH

/-- Pointwise comparison between an actual eligible classified edge and its
formal finite-prime telescoping term. -/
theorem classifiedEdgeCost_le_finitePrimeEdgeCost
    {state : ArithmeticTreeState ctx} {K : Real}
    (scan : FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K) {p : Nat}
    (hpScan : p ∈ scan.primes) (hpEligible : state.EligibleChildPrime p) :
    costs.classifiedCost p / (p : Real) ≤
      finitePrimeEdgeCost (Real.log (sigma state.current : Real)) K p := by
  have hpReal : (0 : Real) < p := by
    exact_mod_cast (scan.prime hpScan).pos
  rw [state.finitePrimeEdgeCost_eq_candidateChildEdgeCost K p]
  exact (div_le_div_iff_of_pos_right hpReal).mpr
    (costs.classifiedCost_le_candidateChildCharge hpEligible
      (scan.candidateRange p hpScan))

/-- Removing ineligible scan primes only lowers the actual candidate cost.
The formal terms for removed primes are nonnegative by package matching and
the terminal lower bound. -/
theorem eligibleCost_sum_le_telescope
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K) (hKH : pkg.H < K) :
    (∑ p ∈ scan.eligibleFinset,
        costs.classifiedCost p / (p : Real)) ≤
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K state.frontier).potential -
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K
          (finalPrimeFrontier state.frontier scan.primes)).potential := by
  classical
  let formalEdge : Nat → Real := fun p =>
    finitePrimeEdgeCost (Real.log (sigma state.current : Real)) K p
  have hpoint : ∀ p ∈ scan.eligibleFinset,
      costs.classifiedCost p / (p : Real) ≤ formalEdge p := by
    intro p hp
    have hpData := (scan.mem_eligibleFinset).mp hp
    exact scan.classifiedEdgeCost_le_finitePrimeEdgeCost costs hpData.1 hpData.2
  have hformalNonneg : ∀ p ∈ scan.primes.toFinset,
      p ∉ scan.eligibleFinset -> 0 ≤ formalEdge p := by
    intro p hpScan _
    have hpMem : p ∈ scan.primes := by simpa using hpScan
    exact state.finitePrimeEdgeCost_nonneg pkg hmatch
      (scan.prime hpMem) (scan.candidateRange p hpMem) hKH
  calc
    (∑ p ∈ scan.eligibleFinset,
        costs.classifiedCost p / (p : Real)) ≤
        ∑ p ∈ scan.eligibleFinset, formalEdge p := by
      exact Finset.sum_le_sum fun p hp => hpoint p hp
    _ ≤ ∑ p ∈ scan.primes.toFinset, formalEdge p := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        scan.eligibleFinset_subset hformalNonneg
    _ = (scan.primes.map formalEdge).sum := by
      exact List.sum_toFinset formalEdge scan.nodup
    _ = (finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K state.frontier).potential -
        (finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K
            (finalPrimeFrontier state.frontier scan.primes)).potential := by
      exact sum_finitePrimeEdgeCost_eq_potential_sub
        (Real.log (sigma state.current : Real)) K scan.consecutive

/-- If the exact residual is nonnegative, the eligible candidate children
alone satisfy the parent potential bound. -/
theorem eligibleCost_sum_le_parent
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K) (hKH : pkg.H < K)
    (hresidual : 0 ≤
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K
          (finalPrimeFrontier state.frontier scan.primes)).potential) :
    (∑ p ∈ scan.eligibleFinset,
        costs.classifiedCost p / (p : Real)) ≤
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K state.frontier).potential := by
  have htel := scan.eligibleCost_sum_le_telescope pkg hmatch state costs hKH
  linarith

/-- Candidate-mode version of the parent bound with the residual sign
discharged from the package estimates. -/
theorem eligibleCost_sum_le_parent_of_candidateMode
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K)
    (hmode : state.InCandidateMode) (hfrontier : 2 ≤ state.frontier)
    (hKH : pkg.H < K) :
    (∑ p ∈ scan.eligibleFinset,
        costs.classifiedCost p / (p : Real)) ≤
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K state.frontier).potential := by
  exact scan.eligibleCost_sum_le_parent pkg hmatch state costs hKH
    (scan.residual_nonneg_of_candidateMode pkg hmatch state hmode
      hfrontier hKH)

/-- Candidate-only `LocalChildBound` obtained from pointwise charge bounds and
the exact finite telescoping identity. -/
theorem localChildBound_candidateOnly
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K) (hKH : pkg.H < K)
    (budget : List Nat → Real) (stem : List Nat)
    (hchildBudget : ∀ p ∈ scan.eligibleFinset,
      budget (stem ++ [p]) = costs.classifiedCost p)
    (hparentBudget : budget stem =
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K state.frontier).potential)
    (hresidual : 0 ≤
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K
          (finalPrimeFrontier state.frontier scan.primes)).potential) :
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem
      scan.eligibleFinset := by
  unfold PrefixTree.LocalChildBound
  calc
    (∑ p ∈ scan.eligibleFinset,
        reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p])) =
        ∑ p ∈ scan.eligibleFinset,
          costs.classifiedCost p / (p : Real) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hchildBudget p hp]
      simp only [reciprocalPrimeEdgeWeight]
      ring
    _ ≤ (finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K state.frontier).potential :=
      scan.eligibleCost_sum_le_parent pkg hmatch state costs hKH hresidual
    _ = budget stem := hparentBudget.symm

/-- Candidate-mode `LocalChildBound` with the residual sign discharged
automatically. -/
theorem localChildBound_candidateOnly_of_candidateMode
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K)
    (hmode : state.InCandidateMode) (hfrontier : 2 ≤ state.frontier)
    (hKH : pkg.H < K)
    (budget : List Nat → Real) (stem : List Nat)
    (hchildBudget : ∀ p ∈ scan.eligibleFinset,
      budget (stem ++ [p]) = costs.classifiedCost p)
    (hparentBudget : budget stem =
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K state.frontier).potential) :
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem
      scan.eligibleFinset := by
  exact scan.localChildBound_candidateOnly pkg hmatch state costs hKH
    budget stem hchildBudget hparentBudget
    (scan.residual_nonneg_of_candidateMode pkg hmatch state hmode
      hfrontier hKH)

/-- Strong candidate boundary adapter. Candidate children are paid by exact
telescoping, while a disjoint set of forced starts may use at most the exact
residual. The forced-start inequality is the isolated excursion input. -/
theorem localChildBound_with_forcedResidual
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K) (hKH : pkg.H < K)
    (budget : List Nat → Real) (stem : List Nat)
    (forcedStarts : Finset Nat)
    (hdisjoint : Disjoint scan.eligibleFinset forcedStarts)
    (hcandidateBudget : ∀ p ∈ scan.eligibleFinset,
      budget (stem ++ [p]) = costs.classifiedCost p)
    (hforcedResidual :
      (∑ p ∈ forcedStarts,
        reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p])) ≤
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K
          (finalPrimeFrontier state.frontier scan.primes)).potential)
    (hparentBudget : budget stem =
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K state.frontier).potential) :
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem
      (scan.eligibleFinset ∪ forcedStarts) := by
  unfold PrefixTree.LocalChildBound
  rw [Finset.sum_union hdisjoint]
  have hcandidate :=
    scan.eligibleCost_sum_le_telescope pkg hmatch state costs hKH
  have hcandidateEq :
      (∑ p ∈ scan.eligibleFinset,
        reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p])) =
      ∑ p ∈ scan.eligibleFinset,
        costs.classifiedCost p / (p : Real) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hcandidateBudget p hp]
    simp only [reciprocalPrimeEdgeWeight]
    ring
  rw [hcandidateEq]
  calc
    (∑ p ∈ scan.eligibleFinset,
        costs.classifiedCost p / (p : Real)) +
        ∑ p ∈ forcedStarts,
          reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p]) ≤
      ((finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K state.frontier).potential -
        (finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K
            (finalPrimeFrontier state.frontier scan.primes)).potential) +
        (finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K
            (finalPrimeFrontier state.frontier scan.primes)).potential :=
      add_le_add hcandidate hforcedResidual
    _ = (finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K state.frontier).potential := by
      ring
    _ = budget stem := hparentBudget.symm

end FiniteCandidatePrimeScan

end ArithmeticTreeState

end

end LeanProofs.E469.Main
