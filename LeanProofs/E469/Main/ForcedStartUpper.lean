-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ForcedStartUpper.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ExcursionResidual

/-!
# Candidate-state forced-start upper bound

This module proves the first-step estimate used when a forced excursion starts
at a candidate state. The forced-start primes are split into immediate returns
to candidate mode and children that remain forced. Immediate returns carry the
packaged candidate potential, while continuing children carry the exact forced
child potential.

The prime package states its short-interval estimate at a natural frontier,
while the excursion starts at the generally rational value `tau`. Rounding
`tau` down derives the needed reciprocal-prime comparison with a factor of
two, which is absorbed by the sharper pointwise candidate-exit estimate.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-! ## The finite first-step partition -/

/-- The exact first-step split of forced-start primes. -/
structure ForcedStartPartition (tauValue : Real)
    (forcedStarts exits continuing : Finset Nat) : Prop where
  cover : forcedStarts = exits ∪ continuing
  disjoint : Disjoint exits continuing
  exit_prime : forall p, p ∈ exits -> p.Prime
  exit_above : forall p, p ∈ exits -> tauValue < (p : Real)
  exit_returns : forall p, p ∈ exits -> rhoNext tauValue (p : Real) < 1
  continuing_prime : forall p, p ∈ continuing -> p.Prime
  continuing_above : forall p, p ∈ continuing -> tauValue < (p : Real)
  continuing_stays : forall p, p ∈ continuing ->
    1 <= rhoNext tauValue (p : Real)

/-- The rounded short-interval comparison at a real candidate frontier.
Passing to the natural floor costs a factor of at most two in the logarithmic
denominator. The sharper pointwise exit-potential estimate below absorbs this
factor without changing the selected coefficient `Q`. -/
structure RationalForcedStartExitComparison
    (pkg : PrimeEstimatePackage) (tauValue : Real)
    (exits : Finset Nat) : Prop where
  reciprocal_sum_le :
    (∑ p ∈ exits, ((p : Real)⁻¹)) <=
      2 * pkg.M3 / Real.log (2 * tauValue)

/-- At an actual natural frontier, the packaged short-interval estimate gives
the real-frontier comparison directly. -/
theorem rationalForcedStartExitComparison_of_natural_frontier
    (pkg : PrimeEstimatePackage) {frontier : Nat} {exits : Finset Nat}
    (hfrontier : 2 <= frontier)
    (hexits : exits ⊆ forcedExitInterval frontier) :
    RationalForcedStartExitComparison pkg (frontier : Real) exits := by
  refine ⟨?_⟩
  have hsubset :
      (∑ p ∈ exits, ((p : Real)⁻¹)) <=
        ∑ p ∈ forcedExitInterval frontier, ((p : Real)⁻¹) :=
    Finset.sum_le_sum_of_subset_of_nonneg hexits
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hshort := forcedExitInterval_reciprocal_sum_le pkg hfrontier
  have hlog : 0 < Real.log (2 * (frontier : Real)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * frontier by omega))
  have hnonneg :
      0 <= pkg.M3 / Real.log (2 * (frontier : Real)) :=
    div_nonneg pkg.M3_nonneg hlog.le
  apply hsubset.trans
  apply hshort.trans
  calc
    pkg.M3 / Real.log (2 * (frontier : Real)) <=
        2 * (pkg.M3 / Real.log (2 * (frontier : Real))) := by
      linarith
    _ = 2 * pkg.M3 / Real.log (2 * (frontier : Real)) := by ring

/-- Floor rounding derives the real-frontier reciprocal-prime comparison
from the packaged natural short-interval theorem. -/
theorem rationalForcedStartExitComparison_of_exit_conditions
    (pkg : PrimeEstimatePackage) {tauValue : Real} {exits : Finset Nat}
    (htau : 2 <= tauValue)
    (hprime : forall p, p ∈ exits -> p.Prime)
    (habove : forall p, p ∈ exits -> tauValue < (p : Real))
    (hexit : forall p, p ∈ exits -> rhoNext tauValue (p : Real) < 1) :
    RationalForcedStartExitComparison pkg tauValue exits := by
  refine ⟨?_⟩
  let frontier : Nat := ⌊tauValue⌋₊
  have htauNonneg : 0 <= tauValue := by linarith
  have hfrontier : 2 <= frontier := by
    dsimp [frontier]
    exact Nat.le_floor htau
  have hfrontierLe : (frontier : Real) <= tauValue := by
    dsimp [frontier]
    exact Nat.floor_le htauNonneg
  have hfrontierReal : (2 : Real) <= frontier := by exact_mod_cast hfrontier
  have htauLt : tauValue < (frontier : Real) + 1 := by
    dsimp [frontier]
    exact Nat.lt_floor_add_one tauValue
  have hsubset : exits ⊆ forcedExitInterval frontier := by
    intro p hp
    have hpRange := exit_range (by linarith : 0 < tauValue)
      (show (0 : Real) <= p by positivity) (hexit p hp)
    have hpUpperReal : (p : Real) < 3 * (frontier : Real) + 1 := by
      nlinarith
    have hpUpperNat : p < 3 * frontier + 1 := by exact_mod_cast hpUpperReal
    have hpAboveNat : frontier < p := by
      exact_mod_cast hfrontierLe.trans_lt (habove p hp)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨hpUpperNat, hprime p hp⟩, hpAboveNat⟩
  have hsum :
      (∑ p ∈ exits, ((p : Real)⁻¹)) <=
        pkg.M3 / Real.log (2 * (frontier : Real)) := by
    have hsubsetSum :
        (∑ p ∈ exits, ((p : Real)⁻¹)) <=
          ∑ p ∈ forcedExitInterval frontier, ((p : Real)⁻¹) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
    exact hsubsetSum.trans
      (forcedExitInterval_reciprocal_sum_le pkg hfrontier)
  have harg : 2 * tauValue <= (2 * (frontier : Real)) ^ 2 := by
    nlinarith [sq_nonneg ((frontier : Real) - 1)]
  have hlogFrontier : 0 < Real.log (2 * (frontier : Real)) :=
    Real.log_pos (by nlinarith)
  have hlogTau : 0 < Real.log (2 * tauValue) :=
    Real.log_pos (by nlinarith)
  have hlogCompare :
      Real.log (2 * tauValue) <=
        2 * Real.log (2 * (frontier : Real)) := by
    calc
      Real.log (2 * tauValue) <=
          Real.log ((2 * (frontier : Real)) ^ 2) :=
        Real.log_le_log (by nlinarith) harg
      _ = 2 * Real.log (2 * (frontier : Real)) := by
        rw [Real.log_pow]
        norm_num
  have hdivide :
      pkg.M3 / Real.log (2 * (frontier : Real)) <=
        2 * pkg.M3 / Real.log (2 * tauValue) := by
    apply (div_le_div_iff₀ hlogFrontier hlogTau).2
    calc
      pkg.M3 * Real.log (2 * tauValue) <=
          pkg.M3 * (2 * Real.log (2 * (frontier : Real))) :=
        mul_le_mul_of_nonneg_left hlogCompare pkg.M3_nonneg
      _ = (2 * pkg.M3) * Real.log (2 * (frontier : Real)) := by ring
  exact hsum.trans hdivide

/-! ## Actual first-step charges -/

/-- The arithmetic charge of a forced-start prime. Immediate exits use the
packaged candidate potential and continuing children use the forced potential. -/
def forcedStartCharge (pkg : PrimeEstimatePackage)
    (A a K : Real) (sigmaValue : Nat) (tauValue : Real)
    (exits : Finset Nat) (p : Nat) : Real :=
  if p ∈ exits then
    packagedCandidateTerminalPotential pkg K sigmaValue p
  else
    forcedChildPotential A a sigmaValue tauValue p

/-- Reciprocal-prime weighted cost of an explicit finite forced-start set. -/
def finiteForcedStartCost (pkg : PrimeEstimatePackage)
    (A a K : Real) (sigmaValue : Nat) (tauValue : Real)
    (stem : List Nat) (forcedStarts exits : Finset Nat) : Real :=
  ∑ p ∈ forcedStarts,
    reciprocalPrimeEdgeWeight stem p *
      forcedStartCharge pkg A a K sigmaValue tauValue exits p

/-- The union presentation is exactly the sum of the packaged exit cost and
the finite continuing forced cost. -/
theorem finiteForcedStartCost_eq_branchCost
    (pkg : PrimeEstimatePackage)
    {A a K tauValue : Real} {sigmaValue : Nat} {stem : List Nat}
    {forcedStarts exits continuing : Finset Nat}
    (partition : ForcedStartPartition tauValue forcedStarts exits continuing) :
    finiteForcedStartCost pkg A a K sigmaValue tauValue stem
        forcedStarts exits =
      forcedExitCandidateCost pkg K sigmaValue exits +
        finiteContinuingForcedCost A a sigmaValue tauValue continuing := by
  classical
  rw [finiteForcedStartCost, partition.cover,
    Finset.sum_union partition.disjoint]
  congr 1
  · rw [forcedExitCandidateCost]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [forcedStartCharge, hp, if_true, reciprocalPrimeEdgeWeight]
    ring
  · rw [finiteContinuingForcedCost]
    apply Finset.sum_congr rfl
    intro p hp
    have hpNotExit : p ∉ exits := by
      intro hpExit
      exact Finset.disjoint_left.mp partition.disjoint hpExit hp
    simp only [forcedStartCharge, hpNotExit, if_false,
      reciprocalPrimeEdgeWeight]
    ring

/-! ## Real-frontier exit and continuation estimates -/

/-- Real-frontier version of the pointwise candidate-exit estimate. This is
the part of the natural-frontier proof that does not use a finite interval. -/
theorem packagedCandidateExitPotential_le_two_real_frontier
    (pkg : PrimeEstimatePackage) {K tauValue : Real}
    {sigmaValue p : Nat}
    (hsigma : 1 <= sigmaValue) (htau : 2 <= tauValue)
    (habove : tauValue < (p : Real)) (hp : p.Prime)
    (hKH : pkg.H < K)
    (hthreshold : K + pkg.H + 1 <= Real.log (2 * tauValue)) :
    packagedCandidateTerminalPotential pkg K sigmaValue p <=
      2 * pkg.cUpper * forcedZ (sigmaValue : Real) tauValue := by
  have hbracketNonneg := candidateExitBracket_nonneg pkg hsigma hp hKH
  have hbracketUpper := candidateExitBracket_le pkg (K := K) hsigma hp
  have hsigmaReal : (1 : Real) <= sigmaValue := by exact_mod_cast hsigma
  have hlogSigmaNonneg : 0 <= Real.log (sigmaValue : Real) :=
    Real.log_nonneg hsigmaReal
  have hlogTau : 0 < Real.log (2 * tauValue) :=
    Real.log_pos (by nlinarith)
  have hargLe : 2 * tauValue <= 2 * (p : Real) := by nlinarith
  have hlogLe : Real.log (2 * tauValue) <=
      Real.log (2 * (p : Real)) :=
    Real.log_le_log (by positivity) hargLe
  have hC := pkg.C_upper (p : Real) (three_halves_le_prime_cast hp)
  have hdenom : pkg.cUpper / Real.log (2 * (p : Real)) <=
      pkg.cUpper / Real.log (2 * tauValue) :=
    div_le_div_of_nonneg_left pkg.cUpper_nonneg hlogTau hlogLe
  have hcoefficient :
      0 <= pkg.cUpper / Real.log (2 * tauValue) :=
    div_nonneg pkg.cUpper_nonneg hlogTau.le
  have hratio :
      (K + pkg.H + 1) / Real.log (2 * tauValue) <= 1 := by
    exact (div_le_iff₀ hlogTau).2 (by simpa using hthreshold)
  have hsigmaRatioNonneg :
      0 <= Real.log (sigmaValue : Real) / Real.log (2 * tauValue) :=
    div_nonneg hlogSigmaNonneg hlogTau.le
  rw [packagedCandidateTerminalPotential_eq_expanded]
  calc
    pkg.C (p : Real) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) <=
      (pkg.cUpper / Real.log (2 * (p : Real))) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) :=
      mul_le_mul_of_nonneg_right hC hbracketNonneg
    _ <= (pkg.cUpper / Real.log (2 * tauValue)) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) :=
      mul_le_mul_of_nonneg_right hdenom hbracketNonneg
    _ <= (pkg.cUpper / Real.log (2 * tauValue)) *
        (Real.log (sigmaValue : Real) + K + pkg.H + 1) :=
      mul_le_mul_of_nonneg_left hbracketUpper hcoefficient
    _ <= 2 * pkg.cUpper * forcedZ (sigmaValue : Real) tauValue := by
      simp only [forcedZ]
      have hrewrite :
          (pkg.cUpper / Real.log (2 * tauValue)) *
              (Real.log (sigmaValue : Real) + K + pkg.H + 1) =
            pkg.cUpper *
              (Real.log (sigmaValue : Real) / Real.log (2 * tauValue) +
                (K + pkg.H + 1) / Real.log (2 * tauValue)) := by
        ring
      rw [hrewrite]
      calc
        pkg.cUpper *
            (Real.log (sigmaValue : Real) / Real.log (2 * tauValue) +
              (K + pkg.H + 1) / Real.log (2 * tauValue)) <=
          pkg.cUpper *
            (Real.log (sigmaValue : Real) / Real.log (2 * tauValue) + 1) :=
          mul_le_mul_of_nonneg_left (by
            simpa [add_comm] using
              (add_le_add_left hratio
                (Real.log (sigmaValue : Real) / Real.log (2 * tauValue))))
            pkg.cUpper_nonneg
        _ <= 2 * pkg.cUpper *
            (1 + Real.log (sigmaValue : Real) / Real.log (2 * tauValue)) := by
          have hz : 0 <=
              1 + Real.log (sigmaValue : Real) / Real.log (2 * tauValue) :=
            add_nonneg zero_le_one hsigmaRatioNonneg
          nlinarith [mul_nonneg pkg.cUpper_nonneg hz]


theorem packagedCandidateExitPotential_le_real_frontier
    (pkg : PrimeEstimatePackage) {K tauValue : Real}
    {sigmaValue p : Nat}
    (hsigma : 1 <= sigmaValue) (htau : 2 <= tauValue)
    (habove : tauValue < (p : Real)) (hp : p.Prime)
    (hKH : pkg.H < K)
    (hthreshold : K + pkg.H + 1 <= Real.log (2 * tauValue)) :
    packagedCandidateTerminalPotential pkg K sigmaValue p <=
      pkg.cUpper * forcedZ (sigmaValue : Real) tauValue := by
  have hbracketNonneg := candidateExitBracket_nonneg pkg hsigma hp hKH
  have hbracketUpper := candidateExitBracket_le pkg (K := K) hsigma hp
  have hlogTau : 0 < Real.log (2 * tauValue) :=
    Real.log_pos (by nlinarith)
  have hargLe : 2 * tauValue <= 2 * (p : Real) := by nlinarith
  have hlogLe : Real.log (2 * tauValue) <=
      Real.log (2 * (p : Real)) :=
    Real.log_le_log (by positivity) hargLe
  have hC := pkg.C_upper (p : Real) (three_halves_le_prime_cast hp)
  have hdenom : pkg.cUpper / Real.log (2 * (p : Real)) <=
      pkg.cUpper / Real.log (2 * tauValue) :=
    div_le_div_of_nonneg_left pkg.cUpper_nonneg hlogTau hlogLe
  have hcoefficient :
      0 <= pkg.cUpper / Real.log (2 * tauValue) :=
    div_nonneg pkg.cUpper_nonneg hlogTau.le
  have hratio :
      (K + pkg.H + 1) / Real.log (2 * tauValue) <= 1 := by
    exact (div_le_iff₀ hlogTau).2 (by simpa using hthreshold)
  rw [packagedCandidateTerminalPotential_eq_expanded]
  calc
    pkg.C (p : Real) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) <=
      (pkg.cUpper / Real.log (2 * (p : Real))) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) :=
      mul_le_mul_of_nonneg_right hC hbracketNonneg
    _ <= (pkg.cUpper / Real.log (2 * tauValue)) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) :=
      mul_le_mul_of_nonneg_right hdenom hbracketNonneg
    _ <= (pkg.cUpper / Real.log (2 * tauValue)) *
        (Real.log (sigmaValue : Real) + K + pkg.H + 1) :=
      mul_le_mul_of_nonneg_left hbracketUpper hcoefficient
    _ <= pkg.cUpper * forcedZ (sigmaValue : Real) tauValue := by
      simp only [forcedZ]
      have hrewrite :
          (pkg.cUpper / Real.log (2 * tauValue)) *
              (Real.log (sigmaValue : Real) + K + pkg.H + 1) =
            pkg.cUpper *
              (Real.log (sigmaValue : Real) / Real.log (2 * tauValue) +
                (K + pkg.H + 1) / Real.log (2 * tauValue)) := by
        ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left (by linarith) pkg.cUpper_nonneg

/-- The named real short-interval comparison converts the pointwise exit
bound into the exact finite exit contribution. -/
theorem forcedExitCandidateCost_le_real_short_interval
    (pkg : PrimeEstimatePackage) {K tauValue : Real}
    {sigmaValue : Nat} {exits : Finset Nat}
    (hsigma : 1 <= sigmaValue) (htau : 2 <= tauValue)
    (hKH : pkg.H < K)
    (hthreshold : K + pkg.H + 1 <= Real.log (2 * tauValue))
    (hprime : forall p, p ∈ exits -> p.Prime)
    (habove : forall p, p ∈ exits -> tauValue < (p : Real))
    (short : RationalForcedStartExitComparison pkg tauValue exits) :
    forcedExitCandidateCost pkg K sigmaValue exits <=
      2 * (pkg.cUpper * pkg.M3) / Real.log (2 * tauValue) *
        forcedZ (sigmaValue : Real) tauValue := by
  let upper := pkg.cUpper * forcedZ (sigmaValue : Real) tauValue
  have hz : 0 <= forcedZ (sigmaValue : Real) tauValue :=
    forcedZ_nonneg_of_one_le
      (show (1 : Real) <= sigmaValue by exact_mod_cast hsigma)
      (one_le_two.trans htau)
  have hupper : 0 <= upper := by
    dsimp [upper]
    exact mul_nonneg pkg.cUpper_nonneg hz
  have hpoint : forall p, p ∈ exits ->
      packagedCandidateTerminalPotential pkg K sigmaValue p / (p : Real) <=
        upper * ((p : Real)⁻¹) := by
    intro p hpMem
    have hpPotential := packagedCandidateExitPotential_le_real_frontier
      pkg hsigma htau (habove p hpMem) (hprime p hpMem) hKH hthreshold
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpPotential
      (inv_nonneg.mpr (Nat.cast_nonneg p))
  rw [forcedExitCandidateCost]
  calc
    (∑ p ∈ exits,
        packagedCandidateTerminalPotential pkg K sigmaValue p / (p : Real)) <=
      ∑ p ∈ exits, upper * ((p : Real)⁻¹) :=
        Finset.sum_le_sum fun p hp => hpoint p hp
    _ = upper * (∑ p ∈ exits, ((p : Real)⁻¹)) := by
      rw [Finset.mul_sum]
    _ <= upper * (2 * pkg.M3 / Real.log (2 * tauValue)) :=
      mul_le_mul_of_nonneg_left short.reciprocal_sum_le hupper
    _ = 2 * (pkg.cUpper * pkg.M3) / Real.log (2 * tauValue) *
        forcedZ (sigmaValue : Real) tauValue := by
      dsimp [upper]
      ring

/-- A finite set of continuing children is bounded by the real-frontier
continuing `tsum`. -/
theorem finiteContinuingForcedCost_le_real_frontier
    {A a sigma tauValue frontier : Real} {continuing : Finset Nat}
    (hA : 0 <= A) (ha : 0 < a) (hsigma : 1 <= sigma)
    (htau : 1 <= tauValue) (hfrontier : 2 <= frontier)
    (hprime : forall p, p ∈ continuing -> p.Prime)
    (habove : forall p, p ∈ continuing -> frontier < (p : Real))
    (hcontinue : forall p, p ∈ continuing ->
      1 <= rhoNext tauValue (p : Real)) :
    finiteContinuingForcedCost A a sigma tauValue continuing <=
      continuingForcedCost A a sigma tauValue frontier := by
  have hsummable := continuingForcedTerm_summable hA ha hsigma htau hfrontier
  have hnonneg : forall p,
      0 <= continuingForcedTerm A a sigma tauValue frontier p :=
    continuingForcedTerm_nonneg hA hsigma (one_le_two.trans hfrontier)
  rw [finiteContinuingForcedCost, continuingForcedCost]
  calc
    (∑ p ∈ continuing,
        forcedChildPotential A a sigma tauValue p / (p : Real)) =
      ∑ p ∈ continuing,
        continuingForcedTerm A a sigma tauValue frontier p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpData : p.Prime ∧ frontier < (p : Real) ∧
          1 <= rhoNext tauValue (p : Real) :=
        ⟨hprime p hp, habove p hp, hcontinue p hp⟩
      rw [continuingForcedTerm, if_pos hpData]
    _ <= ∑' p,
        continuingForcedTerm A a sigma tauValue frontier p :=
      hsummable.sum_le_tsum continuing (fun p _ => hnonneg p)

/-! ## Selected constants and the excursion upper bound -/

/-- The explicit selected coefficient `Q` bounds all actual first-step
forced-start charges. The only non-algebraic bridge not already supplied by
the prime package is `short`, which is stated at the real value `tauValue`. -/
theorem finiteForcedStartCost_le_excursionFUpper
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {sigmaValue : Nat} {tauValue : Real} {stem : List Nat}
    {forcedStarts exits continuing : Finset Nat}
    (hsigma : 1 <= sigmaValue)
    (htau : (selection.T : Real) <= tauValue)
    (partition : ForcedStartPartition tauValue forcedStarts exits continuing)
    (short : RationalForcedStartExitComparison matched.estimate tauValue exits) :
    finiteForcedStartCost matched.estimate selection.A selection.a selection.K
        sigmaValue tauValue stem forcedStarts exits <=
      excursionFUpper selection (sigmaValue : Real) tauValue := by
  let pkg := matched.estimate
  have hTTwo : (2 : Real) <= selection.T := by
    exact_mod_cast selection.T_two_le
  have htauTwo : (2 : Real) <= tauValue := hTTwo.trans htau
  have htauOne : (1 : Real) <= tauValue := one_le_two.trans htauTwo
  have htauPos : 0 < tauValue := zero_lt_one.trans_le htauOne
  have hsigmaReal : (1 : Real) <= sigmaValue := by exact_mod_cast hsigma
  have hlogMonotone :
      Real.log (2 * (selection.T : Real)) <= Real.log (2 * tauValue) := by
    apply Real.log_le_log
    · positivity
    · nlinarith
  have hcandidateThreshold :
      selection.K + pkg.H + 1 <= Real.log (2 * tauValue) :=
    selection.log_candidate_exit.trans hlogMonotone
  have hexit := forcedExitCandidateCost_le_real_short_interval pkg hsigma
    htauTwo selection.K_gt_H hcandidateThreshold partition.exit_prime
    partition.exit_above short
  have hfiniteContinue := finiteContinuingForcedCost_le_real_frontier
    selection.A_nonneg selection.a_pos hsigmaReal htauOne htauTwo
    partition.continuing_prime partition.continuing_above
    partition.continuing_stays
  have hcontinue := continuingForcedCost_le pkg selection.A_nonneg
    selection.a_pos hsigmaReal htauOne (le_refl tauValue) htauTwo
  have hratio : tauValue / tauValue = 1 := div_self (ne_of_gt htauPos)
  have hcontinueCombined :
      finiteContinuingForcedCost selection.A selection.a sigmaValue tauValue
          continuing <=
        (2 * selection.A * Real.exp (2 * selection.a) *
          forcedZ (sigmaValue : Real) tauValue) *
          (pkg.tailConstant selection.a * Real.exp (-selection.a) /
            Real.log (2 * tauValue)) := by
    exact hfiniteContinue.trans (by simpa [hratio] using hcontinue)
  rw [finiteForcedStartCost_eq_branchCost pkg partition]
  calc
    forcedExitCandidateCost pkg selection.K sigmaValue exits +
        finiteContinuingForcedCost selection.A selection.a sigmaValue
          tauValue continuing <=
      2 * (pkg.cUpper * pkg.M3) / Real.log (2 * tauValue) *
          forcedZ (sigmaValue : Real) tauValue +
        (2 * selection.A * Real.exp (2 * selection.a) *
          forcedZ (sigmaValue : Real) tauValue) *
          (pkg.tailConstant selection.a * Real.exp (-selection.a) /
            Real.log (2 * tauValue)) :=
      add_le_add hexit hcontinueCombined
    _ = excursionFUpper selection (sigmaValue : Real) tauValue := by
      unfold excursionFUpper forcedZ
      rw [selection.Q_eq]
      dsimp [pkg]
      ring

/-- The selected excursion upper bound needs no per-node analytic witness.
The partition's arithmetic exit conditions and the packaged natural
short-interval theorem generate the rounded real-frontier comparison. -/
theorem finiteForcedStartCost_le_excursionFUpper_from_natural_short_mass
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {sigmaValue : Nat} {tauValue : Real} {stem : List Nat}
    {forcedStarts exits continuing : Finset Nat}
    (hsigma : 1 <= sigmaValue)
    (htau : (selection.T : Real) <= tauValue)
    (partition : ForcedStartPartition tauValue forcedStarts exits continuing) :
    finiteForcedStartCost matched.estimate selection.A selection.a selection.K
        sigmaValue tauValue stem forcedStarts exits <=
      excursionFUpper selection (sigmaValue : Real) tauValue := by
  have hTTwo : (2 : Real) <= selection.T := by
    exact_mod_cast selection.T_two_le
  exact finiteForcedStartCost_le_excursionFUpper selection hsigma htau partition
    (rationalForcedStartExitComparison_of_exit_conditions matched.estimate
      (hTTwo.trans htau) partition.exit_prime partition.exit_above
      partition.exit_returns)

/-- Direct split-potential form used by candidate boundary constructors.
Immediate exits and continuing forced starts retain their distinct potential
functions in the conclusion. -/
theorem splitForcedStartPotential_sum_le_excursionFUpper
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {sigmaValue : Nat} {tauValue : Real} {stem : List Nat}
    {forcedStarts exits continuing : Finset Nat}
    (exitPotential forcedPotential : List Nat -> Real)
    (hsigma : 1 <= sigmaValue)
    (htau : (selection.T : Real) <= tauValue)
    (partition : ForcedStartPartition tauValue forcedStarts exits continuing)
    (short : RationalForcedStartExitComparison matched.estimate tauValue exits)
    (hexitPotential : forall p, p ∈ exits ->
      exitPotential (stem ++ [p]) =
        packagedCandidateTerminalPotential matched.estimate selection.K
          sigmaValue p)
    (hcontinuingPotential : forall p, p ∈ continuing ->
      forcedPotential (stem ++ [p]) =
        forcedChildPotential selection.A selection.a sigmaValue tauValue p) :
    (∑ p ∈ exits,
        reciprocalPrimeEdgeWeight stem p * exitPotential (stem ++ [p])) +
      (∑ p ∈ continuing,
        reciprocalPrimeEdgeWeight stem p * forcedPotential (stem ++ [p])) <=
      excursionFUpper selection (sigmaValue : Real) tauValue := by
  have heq :
      (∑ p ∈ exits,
          reciprocalPrimeEdgeWeight stem p * exitPotential (stem ++ [p])) +
        (∑ p ∈ continuing,
          reciprocalPrimeEdgeWeight stem p * forcedPotential (stem ++ [p])) =
      forcedExitCandidateCost matched.estimate selection.K sigmaValue exits +
        finiteContinuingForcedCost selection.A selection.a sigmaValue tauValue
          continuing := by
    congr 1
    · rw [forcedExitCandidateCost]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hexitPotential p hp]
      simp only [reciprocalPrimeEdgeWeight]
      ring
    · rw [finiteContinuingForcedCost]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hcontinuingPotential p hp]
      simp only [reciprocalPrimeEdgeWeight]
      ring
  calc
    (∑ p ∈ exits,
        reciprocalPrimeEdgeWeight stem p * exitPotential (stem ++ [p])) +
        (∑ p ∈ continuing,
          reciprocalPrimeEdgeWeight stem p * forcedPotential (stem ++ [p])) =
      forcedExitCandidateCost matched.estimate selection.K sigmaValue exits +
        finiteContinuingForcedCost selection.A selection.a sigmaValue tauValue
          continuing := heq
    _ = finiteForcedStartCost matched.estimate selection.A selection.a
        selection.K sigmaValue tauValue stem forcedStarts exits :=
      (finiteForcedStartCost_eq_branchCost matched.estimate partition).symm
    _ <= excursionFUpper selection (sigmaValue : Real) tauValue :=
      finiteForcedStartCost_le_excursionFUpper selection hsigma htau
        partition short

/-- Split-potential form with the real-frontier comparison derived by floor
rounding from the natural short-prime estimate. -/
theorem splitForcedStartPotential_sum_le_excursionFUpper_from_natural_short_mass
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {sigmaValue : Nat} {tauValue : Real} {stem : List Nat}
    {forcedStarts exits continuing : Finset Nat}
    (exitPotential forcedPotential : List Nat -> Real)
    (hsigma : 1 <= sigmaValue)
    (htau : (selection.T : Real) <= tauValue)
    (partition : ForcedStartPartition tauValue forcedStarts exits continuing)
    (hexitPotential : forall p, p ∈ exits ->
      exitPotential (stem ++ [p]) =
        packagedCandidateTerminalPotential matched.estimate selection.K
          sigmaValue p)
    (hcontinuingPotential : forall p, p ∈ continuing ->
      forcedPotential (stem ++ [p]) =
        forcedChildPotential selection.A selection.a sigmaValue tauValue p) :
    (∑ p ∈ exits,
        reciprocalPrimeEdgeWeight stem p * exitPotential (stem ++ [p])) +
      (∑ p ∈ continuing,
        reciprocalPrimeEdgeWeight stem p * forcedPotential (stem ++ [p])) <=
      excursionFUpper selection (sigmaValue : Real) tauValue := by
  have hTTwo : (2 : Real) <= selection.T := by
    exact_mod_cast selection.T_two_le
  apply splitForcedStartPotential_sum_le_excursionFUpper selection
    exitPotential forcedPotential hsigma htau partition
  · exact rationalForcedStartExitComparison_of_exit_conditions
      matched.estimate (hTTwo.trans htau) partition.exit_prime
      partition.exit_above partition.exit_returns
  · exact hexitPotential
  · exact hcontinuingPotential

/-- The direct split theorem specialized to a forced first-return potential
package. -/
theorem forcedFirstReturnPotential_sum_le_excursionFUpper
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (firstReturn : ForcedFirstReturnPotentialPackage)
    {sigmaValue : Nat} {tauValue : Real} {stem : List Nat}
    {forcedStarts exits continuing : Finset Nat}
    (hsigma : 1 <= sigmaValue)
    (htau : (selection.T : Real) <= tauValue)
    (partition : ForcedStartPartition tauValue forcedStarts exits continuing)
    (short : RationalForcedStartExitComparison matched.estimate tauValue exits)
    (hexitPotential : forall p, p ∈ exits ->
      firstReturn.exitPotential (stem ++ [p]) =
        packagedCandidateTerminalPotential matched.estimate selection.K
          sigmaValue p)
    (hcontinuingPotential : forall p, p ∈ continuing ->
      firstReturn.forcedPotential (stem ++ [p]) =
        forcedChildPotential selection.A selection.a sigmaValue tauValue p) :
    (∑ p ∈ exits,
        reciprocalPrimeEdgeWeight stem p *
          firstReturn.exitPotential (stem ++ [p])) +
      (∑ p ∈ continuing,
        reciprocalPrimeEdgeWeight stem p *
          firstReturn.forcedPotential (stem ++ [p])) <=
      excursionFUpper selection (sigmaValue : Real) tauValue :=
  splitForcedStartPotential_sum_le_excursionFUpper selection
    firstReturn.exitPotential firstReturn.forcedPotential hsigma htau partition
    short hexitPotential hcontinuingPotential

/-- First-return specialization with its rational-frontier comparison fully
derived from the natural short-prime estimate. -/
theorem forcedFirstReturnPotential_sum_le_excursionFUpper_from_natural_short_mass
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (firstReturn : ForcedFirstReturnPotentialPackage)
    {sigmaValue : Nat} {tauValue : Real} {stem : List Nat}
    {forcedStarts exits continuing : Finset Nat}
    (hsigma : 1 <= sigmaValue)
    (htau : (selection.T : Real) <= tauValue)
    (partition : ForcedStartPartition tauValue forcedStarts exits continuing)
    (hexitPotential : forall p, p ∈ exits ->
      firstReturn.exitPotential (stem ++ [p]) =
        packagedCandidateTerminalPotential matched.estimate selection.K
          sigmaValue p)
    (hcontinuingPotential : forall p, p ∈ continuing ->
      firstReturn.forcedPotential (stem ++ [p]) =
        forcedChildPotential selection.A selection.a sigmaValue tauValue p) :
    (∑ p ∈ exits,
        reciprocalPrimeEdgeWeight stem p *
          firstReturn.exitPotential (stem ++ [p])) +
      (∑ p ∈ continuing,
        reciprocalPrimeEdgeWeight stem p *
          firstReturn.forcedPotential (stem ++ [p])) <=
      excursionFUpper selection (sigmaValue : Real) tauValue :=
  splitForcedStartPotential_sum_le_excursionFUpper_from_natural_short_mass
    selection firstReturn.exitPotential firstReturn.forcedPotential hsigma htau
    partition hexitPotential hcontinuingPotential

/-- Adapter for any tree potential that is identified with the actual
packaged exit and forced child charges on the two parts of the start set. -/
theorem forcedStartPotential_sum_le_excursionFUpper
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {sigmaValue : Nat} {tauValue : Real} {stem : List Nat}
    {forcedStarts exits continuing : Finset Nat}
    (startPotential : List Nat -> Real)
    (hsigma : 1 <= sigmaValue)
    (htau : (selection.T : Real) <= tauValue)
    (partition : ForcedStartPartition tauValue forcedStarts exits continuing)
    (short : RationalForcedStartExitComparison matched.estimate tauValue exits)
    (hexitPotential : forall p, p ∈ exits ->
      startPotential (stem ++ [p]) =
        packagedCandidateTerminalPotential matched.estimate selection.K
          sigmaValue p)
    (hcontinuingPotential : forall p, p ∈ continuing ->
      startPotential (stem ++ [p]) =
        forcedChildPotential selection.A selection.a sigmaValue tauValue p) :
    (∑ p ∈ forcedStarts,
      reciprocalPrimeEdgeWeight stem p * startPotential (stem ++ [p])) <=
      excursionFUpper selection (sigmaValue : Real) tauValue := by
  have heq :
      (∑ p ∈ forcedStarts,
        reciprocalPrimeEdgeWeight stem p * startPotential (stem ++ [p])) =
      finiteForcedStartCost matched.estimate selection.A selection.a selection.K
        sigmaValue tauValue stem forcedStarts exits := by
    classical
    rw [finiteForcedStartCost, partition.cover,
      Finset.sum_union partition.disjoint]
    rw [Finset.sum_union partition.disjoint]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      rw [hexitPotential p hp]
      simp only [forcedStartCharge, hp, if_true]
    · apply Finset.sum_congr rfl
      intro p hp
      have hpNotExit : p ∉ exits := by
        intro hpExit
        exact Finset.disjoint_left.mp partition.disjoint hpExit hp
      rw [hcontinuingPotential p hp]
      simp only [forcedStartCharge, hpNotExit, if_false]
  rw [heq]
  exact finiteForcedStartCost_le_excursionFUpper selection hsigma htau
    partition short

end

end LeanProofs.E469.Main
