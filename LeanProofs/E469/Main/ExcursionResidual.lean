-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ExcursionResidual.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ConstantSelection

/-!
# Forced excursion residual comparison

This module records the upper expression from (5.13), the lower expression
from (4.7), and the scalar comparison in (5.15). It then isolates the two
arithmetic comparisons needed to turn that scalar estimate into the exact
candidate residual bound used by the finite first-return adapter.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-! ## Manuscript scalar expressions -/

/-- The right side of the forced-excursion estimate (5.13). -/
def excursionFUpper {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (sigmaValue tauValue : Real) :
    Real :=
  selection.Q *
      (1 + Real.log sigmaValue / Real.log (2 * tauValue)) /
    Real.log (2 * tauValue)

/-- The explicit lower bound for the candidate residual in (4.7). -/
def candidateDLower {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (sigmaValue tauValue : Real) :
    Real :=
  matched.estimate.cLower *
      (Real.log sigmaValue - Real.log tauValue +
        (selection.K - matched.estimate.H)) /
    Real.log (2 * tauValue)

/-- The dependency-ordered choices of `K` and `T` prove the manuscript
comparison `FUpper <= DLower` throughout the large-candidate range. -/
theorem excursionFUpper_le_candidateDLower
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) {sigmaValue tauValue : Real}
    (htau : (selection.T : Real) <= tauValue)
    (hsigma : tauValue <= sigmaValue) :
    excursionFUpper selection sigmaValue tauValue <=
      candidateDLower selection sigmaValue tauValue := by
  let L := Real.log (2 * tauValue)
  have hTReal : (2 : Real) <= selection.T := by
    exact_mod_cast selection.T_two_le
  have htauTwo : (2 : Real) <= tauValue := hTReal.trans htau
  have htauPos : 0 < tauValue := by linarith
  have htwoTauOne : (1 : Real) < 2 * tauValue := by linarith
  have hL : 0 < L := by
    dsimp [L]
    exact Real.log_pos htwoTauOne
  have hlogRange : Real.log tauValue <= Real.log sigmaValue :=
    Real.log_le_log htauPos hsigma
  have hlogTauLeL : Real.log tauValue <= L := by
    dsimp [L]
    apply Real.log_le_log htauPos
    linarith
  have htwoTPos : (0 : Real) < 2 * (selection.T : Real) := by
    linarith
  have htwoTLe : (2 : Real) * selection.T <= 2 * tauValue := by
    nlinarith
  have hlogTLe :
      Real.log (2 * (selection.T : Real)) <= L := by
    dsimp [L]
    exact Real.log_le_log htwoTPos htwoTLe
  have hthreshold :
      2 * selection.Q / matched.estimate.cLower <= L :=
    selection.log_excursion_slope.trans hlogTLe
  have hscaled :
      2 * selection.Q <= L * matched.estimate.cLower :=
    (div_le_iff₀ matched.estimate.cLower_pos).mp hthreshold
  have hslope : selection.Q / L <= matched.estimate.cLower := by
    apply (div_le_iff₀ hL).2
    nlinarith [selection.Q_nonneg, matched.estimate.cLower_pos]
  have hratio : Real.log tauValue / L <= 1 := by
    exact (div_le_iff₀ hL).2 (by simpa using hlogTauLeL)
  have hFEndpoint :
      selection.Q * (1 + Real.log tauValue / L) <=
        2 * selection.Q := by
    calc
      selection.Q * (1 + Real.log tauValue / L) <=
          selection.Q * 2 := by
        exact mul_le_mul_of_nonneg_left (by linarith) selection.Q_nonneg
      _ = 2 * selection.Q := by ring
  have hcancel :
      matched.estimate.cLower *
          (2 * selection.Q / matched.estimate.cLower) =
        2 * selection.Q := by
    field_simp [ne_of_gt matched.estimate.cLower_pos]
  have hgapScaled :
      matched.estimate.cLower *
          (2 * selection.Q / matched.estimate.cLower + 1) <=
        matched.estimate.cLower *
          (selection.K - matched.estimate.H) :=
    mul_le_mul_of_nonneg_left selection.K_gap
      matched.estimate.cLower_pos.le
  have htwoQGap :
      2 * selection.Q <=
        matched.estimate.cLower *
          (selection.K - matched.estimate.H) := by
    calc
      2 * selection.Q <=
          matched.estimate.cLower *
            (2 * selection.Q / matched.estimate.cLower + 1) := by
        rw [mul_add, hcancel]
        linarith [matched.estimate.cLower_pos]
      _ <= matched.estimate.cLower *
          (selection.K - matched.estimate.H) := hgapScaled
  have hendpoint :
      selection.Q * (1 + Real.log tauValue / L) <=
        matched.estimate.cLower *
          (selection.K - matched.estimate.H) :=
    hFEndpoint.trans htwoQGap
  unfold excursionFUpper candidateDLower
  exact excursionUpper_le_deficitLower hL hlogRange hslope hendpoint

/-! ## Lower comparison with a natural candidate frontier -/

/-- At a natural frontier below `tau`, the package estimates dominate the
manuscript lower expression. -/
theorem candidateDLower_le_packagedCandidateFrontier_potential
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) {sigmaValue tauValue : Real}
    (x : Nat) (hx : 2 <= x) (hxtau : (x : Real) <= tauValue)
    (htausigma : tauValue <= sigmaValue) :
    candidateDLower selection sigmaValue tauValue <=
      (packagedCandidateFrontier matched.estimate
        (Real.log sigmaValue) selection.K x).potential := by
  let Lx := Real.log (2 * (x : Real))
  let Ltau := Real.log (2 * tauValue)
  let Bx := Real.log sigmaValue - Real.log (x : Real) +
    (selection.K - matched.estimate.H)
  let Btau := Real.log sigmaValue - Real.log tauValue +
    (selection.K - matched.estimate.H)
  have hxReal : (2 : Real) <= x := by exact_mod_cast hx
  have hxPos : (0 : Real) < x := by linarith
  have htauPos : 0 < tauValue := hxPos.trans_le hxtau
  have hsigmaPos : 0 < sigmaValue := htauPos.trans_le htausigma
  have hLx : 0 < Lx := by
    dsimp [Lx]
    apply Real.log_pos
    nlinarith
  have hLtau : 0 < Ltau := by
    dsimp [Ltau]
    apply Real.log_pos
    nlinarith
  have hLxLe : Lx <= Ltau := by
    dsimp [Lx, Ltau]
    apply Real.log_le_log
    · positivity
    · nlinarith
  have hQdiv :
      0 <= 2 * selection.Q / matched.estimate.cLower :=
    div_nonneg (mul_nonneg (by norm_num) selection.Q_nonneg)
      matched.estimate.cLower_pos.le
  have hKGap : 1 <= selection.K - matched.estimate.H := by
    linarith [selection.K_gap]
  have hlogTauSigma : Real.log tauValue <= Real.log sigmaValue :=
    Real.log_le_log htauPos htausigma
  have hlogXSigma : Real.log (x : Real) <= Real.log sigmaValue :=
    Real.log_le_log hxPos (hxtau.trans htausigma)
  have hBtau : 0 <= Btau := by
    dsimp [Btau]
    linarith
  have hBx : 0 <= Bx := by
    dsimp [Bx]
    linarith
  have hBtauLeBx : Btau <= Bx := by
    have hlogXtau : Real.log (x : Real) <= Real.log tauValue :=
      Real.log_le_log hxPos hxtau
    dsimp [Btau, Bx]
    linarith
  have hcNonneg : 0 <= matched.estimate.cLower :=
    matched.estimate.cLower_pos.le
  have hcoeffNonneg :
      0 <= matched.estimate.cLower / Lx :=
    div_nonneg hcNonneg hLx.le
  have hcoeff :
      matched.estimate.cLower / Ltau <=
        matched.estimate.cLower / Lx := by
    apply (div_le_iff₀ hLtau).2
    calc
      matched.estimate.cLower =
          (matched.estimate.cLower / Lx) * Lx := by
        field_simp [ne_of_gt hLx]
      _ <= (matched.estimate.cLower / Lx) * Ltau :=
        mul_le_mul_of_nonneg_left hLxLe hcoeffNonneg
  have hxThreeHalves : (3 / 2 : Real) <= x := by
    exact (by norm_num : (3 / 2 : Real) <= 2).trans hxReal
  have hCLower :
      matched.estimate.cLower / Lx <=
        matched.estimate.C (x : Real) := by
    simpa [Lx] using matched.estimate.C_lower (x : Real) hxThreeHalves
  have hBLower :=
    (candidateB_bounds matched.estimate (K := selection.K)
      hxThreeHalves).1
  have hBxLeActual :
      Bx <= Real.log sigmaValue +
        candidateR matched.estimate selection.K (x : Real) := by
    dsimp [Bx]
    simp only [candidateB, candidateR] at hBLower ⊢
    linarith
  unfold candidateDLower
  change matched.estimate.cLower * Btau / Ltau <= _
  calc
    matched.estimate.cLower * Btau / Ltau =
        (matched.estimate.cLower / Ltau) * Btau := by ring
    _ <= (matched.estimate.cLower / Lx) * Btau :=
      mul_le_mul_of_nonneg_right hcoeff hBtau
    _ <= (matched.estimate.cLower / Lx) * Bx :=
      mul_le_mul_of_nonneg_left hBtauLeBx hcoeffNonneg
    _ <= matched.estimate.C (x : Real) * Bx :=
      mul_le_mul_of_nonneg_right hCLower hBx
    _ <= matched.estimate.C (x : Real) *
        (Real.log sigmaValue +
          candidateR matched.estimate selection.K (x : Real)) :=
      mul_le_mul_of_nonneg_left hBxLeActual
        (matched.estimate.C_nonneg (x : Real))
    _ = (packagedCandidateFrontier matched.estimate
        (Real.log sigmaValue) selection.K x).potential := by
      rfl

/-- Agreement with the finite prime functions converts the packaged lower
bound into the exact natural-frontier candidate residual. -/
theorem candidateDLower_le_finiteCandidateFrontier_potential
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) {sigmaValue tauValue : Real}
    (x : Nat) (hx : 2 <= x) (hxtau : (x : Real) <= tauValue)
    (htausigma : tauValue <= sigmaValue) :
    candidateDLower selection sigmaValue tauValue <=
      (finiteCandidateFrontier
        (Real.log sigmaValue) selection.K x).potential := by
  rw [<- packagedCandidateFrontier_eq_finiteCandidateFrontier
    matched.estimate matched.agreement]
  exact candidateDLower_le_packagedCandidateFrontier_potential selection x
    hx hxtau htausigma

/-! ## Exact residual bridge -/

/-- Any first-step excursion cost below `FUpper` is bounded by the exact
finite candidate residual once the arithmetic range facts are supplied. -/
theorem excursionStartCost_le_exactCandidateResidual
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {ctx : ArithmeticTreeContext}
    (state : ArithmeticTreeState ctx)
    (scan : ArithmeticTreeState.FiniteCandidatePrimeScan state)
    (tauValue excursionCost : Real)
    (htau : (selection.T : Real) <= tauValue)
    (hsigma : tauValue <= (sigma state.current : Real))
    (hfinalTwo :
      2 <= finalPrimeFrontier state.frontier scan.primes)
    (hfinalLeTau :
      (finalPrimeFrontier state.frontier scan.primes : Real) <= tauValue)
    (hupper : excursionCost <=
      excursionFUpper selection (sigma state.current : Real) tauValue) :
    excursionCost <=
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) selection.K
          (finalPrimeFrontier state.frontier scan.primes)).potential := by
  exact hupper.trans
    ((excursionFUpper_le_candidateDLower selection htau hsigma).trans
      (candidateDLower_le_finiteCandidateFrontier_potential selection
        (finalPrimeFrontier state.frontier scan.primes) hfinalTwo
        hfinalLeTau hsigma))

/-- An upper estimate for the actual forced-start potentials and a lower
estimate for the exact finite candidate residual discharge precisely the
scalar premise of `localChildBound_with_forcedFirstReturn`. -/
theorem forcedPotentialSum_le_exactCandidateResidual
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {ctx : ArithmeticTreeContext}
    (state : ArithmeticTreeState ctx)
    (scan : ArithmeticTreeState.FiniteCandidatePrimeScan state)
    (firstReturn : ForcedFirstReturnPotentialPackage)
    (stem : List Nat) (forcedStarts : Finset Nat) (tauValue : Real)
    (htau : (selection.T : Real) <= tauValue)
    (hsigma : tauValue <= (sigma state.current : Real))
    (hfinalTwo :
      2 <= finalPrimeFrontier state.frontier scan.primes)
    (hfinalLeTau :
      (finalPrimeFrontier state.frontier scan.primes : Real) <= tauValue)
    (hforcedUpper :
      (∑ p ∈ forcedStarts,
        reciprocalPrimeEdgeWeight stem p *
          firstReturn.forcedPotential (stem ++ [p])) <=
      excursionFUpper selection (sigma state.current : Real) tauValue) :
    (∑ p ∈ forcedStarts,
      reciprocalPrimeEdgeWeight stem p *
        firstReturn.forcedPotential (stem ++ [p])) <=
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) selection.K
          (finalPrimeFrontier state.frontier scan.primes)).potential := by
  exact excursionStartCost_le_exactCandidateResidual selection state scan
    tauValue _ htau hsigma hfinalTwo hfinalLeTau hforcedUpper

/-- Candidate telescoping with immediate first-step exits separated from
continuing forced starts. The only scalar premise is their combined `FUpper`
estimate. -/
theorem ArithmeticTreeState.FiniteCandidatePrimeScan.localChildBound_with_excursionResidualSplit
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {ctx : ArithmeticTreeContext}
    (state : ArithmeticTreeState ctx)
    (scan : ArithmeticTreeState.FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges selection.K)
    (firstReturn : ForcedFirstReturnPotentialPackage)
    (budget : List Nat -> Real) (stem : List Nat)
    (immediateExits continuingStarts : Finset Nat) (tauValue : Real)
    (hscanExcursions :
      Disjoint scan.eligibleFinset (immediateExits ∪ continuingStarts))
    (hexitContinuing : Disjoint immediateExits continuingStarts)
    (hcandidateBudget : ∀ p ∈ scan.eligibleFinset,
      budget (stem ++ [p]) = costs.classifiedCost p)
    (hexitBudget : ∀ p ∈ immediateExits,
      budget (stem ++ [p]) = firstReturn.exitPotential (stem ++ [p]))
    (hcontinuingBudget : ∀ p ∈ continuingStarts,
      budget (stem ++ [p]) =
        firstReturn.forcedPotential (stem ++ [p]))
    (htau : (selection.T : Real) <= tauValue)
    (hsigma : tauValue <= (sigma state.current : Real))
    (hfinalTwo :
      2 <= finalPrimeFrontier state.frontier scan.primes)
    (hfinalLeTau :
      (finalPrimeFrontier state.frontier scan.primes : Real) <= tauValue)
    (hforcedUpper :
      (∑ p ∈ immediateExits,
          reciprocalPrimeEdgeWeight stem p *
            firstReturn.exitPotential (stem ++ [p])) +
        (∑ p ∈ continuingStarts,
          reciprocalPrimeEdgeWeight stem p *
            firstReturn.forcedPotential (stem ++ [p])) <=
      excursionFUpper selection (sigma state.current : Real) tauValue)
    (hparentBudget : budget stem =
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) selection.K
          state.frontier).potential) :
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem
      (scan.eligibleFinset ∪ (immediateExits ∪ continuingStarts)) := by
  apply scan.localChildBound_with_firstReturnSplit matched.estimate
    matched.agreement state costs selection.K_gt_H firstReturn budget stem
    immediateExits continuingStarts hscanExcursions hexitContinuing
    hcandidateBudget hexitBudget hcontinuingBudget
  · exact excursionStartCost_le_exactCandidateResidual selection state scan
      tauValue _ htau hsigma hfinalTwo hfinalLeTau hforcedUpper
  · exact hparentBudget

/-- Candidate telescoping and the finite forced first-return theorem combine
once the two explicit excursion comparisons have been supplied. -/
theorem ArithmeticTreeState.FiniteCandidatePrimeScan.localChildBound_with_excursionResidual
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {ctx : ArithmeticTreeContext}
    (state : ArithmeticTreeState ctx)
    (scan : ArithmeticTreeState.FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges selection.K)
    (firstReturn : ForcedFirstReturnPotentialPackage)
    (budget : List Nat -> Real) (stem : List Nat)
    (forcedStarts : Finset Nat) (tauValue : Real)
    (hdisjoint : Disjoint scan.eligibleFinset forcedStarts)
    (hcandidateBudget : ∀ p ∈ scan.eligibleFinset,
      budget (stem ++ [p]) = costs.classifiedCost p)
    (hforcedBudget : ∀ p ∈ forcedStarts,
      budget (stem ++ [p]) =
        firstReturn.forcedPotential (stem ++ [p]))
    (htau : (selection.T : Real) <= tauValue)
    (hsigma : tauValue <= (sigma state.current : Real))
    (hfinalTwo :
      2 <= finalPrimeFrontier state.frontier scan.primes)
    (hfinalLeTau :
      (finalPrimeFrontier state.frontier scan.primes : Real) <= tauValue)
    (hforcedUpper :
      (∑ p ∈ forcedStarts,
        reciprocalPrimeEdgeWeight stem p *
          firstReturn.forcedPotential (stem ++ [p])) <=
      excursionFUpper selection (sigma state.current : Real) tauValue)
    (hparentBudget : budget stem =
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) selection.K
          state.frontier).potential) :
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem
      (scan.eligibleFinset ∪ forcedStarts) := by
  apply scan.localChildBound_with_forcedFirstReturn matched.estimate
    matched.agreement state costs selection.K_gt_H firstReturn budget stem
    forcedStarts hdisjoint hcandidateBudget hforcedBudget
  · exact forcedPotentialSum_le_exactCandidateResidual selection state scan
      firstReturn stem forcedStarts tauValue htau hsigma hfinalTwo
      hfinalLeTau hforcedUpper
  · exact hparentBudget

end

end LeanProofs.E469.Main
