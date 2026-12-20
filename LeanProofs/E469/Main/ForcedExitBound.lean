-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ForcedExitBound.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.TerminalPotential
import LeanProofs.E469.Main.TreeBoundary

/-!
# Short-interval forced exit bound

This module derives the exit-child estimate in equation (5.9) from the
packaged short reciprocal-prime mass bound. Eligible exit sets remain explicit
finite subsets of the full short prime interval.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-! ## The natural short interval -/

/-- The full prime interval used by `PrimeEstimatePackage.short_prime_mass`. -/
def forcedExitInterval (frontier : Nat) : Finset Nat :=
  (Nat.primesBelow (3 * frontier + 1)).filter (frontier < ·)

/-- The recurrence exit condition places every eligible prime in the natural
short interval. This theorem performs the real-to-natural frontier conversion
explicitly. -/
theorem forcedExitEligible_subset_interval
    {tau : Real} {frontier : Nat} {eligible : Finset Nat}
    (htau : 0 < tau) (hforced : tau <= (frontier : Real))
    (hprime : forall p, p ∈ eligible -> p.Prime)
    (hgt : forall p, p ∈ eligible -> frontier < p)
    (hexit : forall p, p ∈ eligible -> rhoNext tau (p : Real) < 1) :
    eligible ⊆ forcedExitInterval frontier := by
  intro p hp
  have hexitRange := exit_range htau (by positivity : (0 : Real) <= p)
    (hexit p hp)
  have hpRangeReal : (p : Real) < 3 * (frontier : Real) + 1 := by
    nlinarith [show (0 : Real) <= frontier by positivity]
  have hpRangeNat : p < 3 * frontier + 1 := by exact_mod_cast hpRangeReal
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_primesBelow.mpr ⟨hpRangeNat, hprime p hp⟩, hgt p hp⟩

/-- The packaged short-prime estimate in the notation of this module. -/
theorem forcedExitInterval_reciprocal_sum_le
    (pkg : PrimeEstimatePackage) {frontier : Nat} (hfrontier : 2 <= frontier) :
    (∑ p ∈ forcedExitInterval frontier, ((p : Real)⁻¹)) <=
      pkg.M3 / Real.log (2 * (frontier : Real)) := by
  simpa only [forcedExitInterval, Nat.cast_ofNat, Nat.cast_mul] using
    pkg.short_prime_mass frontier hfrontier

/-! ## Exit candidate charges -/

/-- The candidate charge of an explicit finite set of forced exit primes. -/
def forcedExitCandidateCost (pkg : PrimeEstimatePackage) (K : Real)
    (sigmaValue : Nat) (eligible : Finset Nat) : Real :=
  eligible.sum fun p =>
    packagedCandidateTerminalPotential pkg K sigmaValue p / (p : Real)

/-- The pointwise upper expression in equation (5.7). -/
def candidateExitPointwiseUpper (pkg : PrimeEstimatePackage) (K : Real)
    (sigmaValue frontier : Nat) : Real :=
  pkg.cUpper *
    (forcedZ (sigmaValue : Real) (frontier : Real) +
      (K + pkg.H + 1) / Real.log (2 * (frontier : Real)))

/-- The logarithmic cost of passing from `p` to `p + 1` is at most one. -/
theorem log_prime_succ_le_log_prime_add_one {p : Nat} (hp : p.Prime) :
    Real.log ((p + 1 : Nat) : Real) <= Real.log (p : Real) + 1 := by
  have hpRealPos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hsuccPos : (0 : Real) < (p + 1 : Nat) := by positivity
  have hpOne : 1 <= p := hp.one_lt.le
  have hnat : p + 1 <= 2 * p := by omega
  have hcast : ((p + 1 : Nat) : Real) <= 2 * (p : Real) := by
    exact_mod_cast hnat
  have hlog := Real.log_le_log hsuccPos hcast
  have hlogTwo : Real.log (2 : Real) <= 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    norm_num at this ⊢
    exact this
  rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) hpRealPos.ne'] at hlog
  linarith

/-- The candidate bracket of an exit child is nonnegative once `K > H`. -/
theorem candidateExitBracket_nonneg
    (pkg : PrimeEstimatePackage) {K : Real} {sigmaValue p : Nat}
    (hsigma : 1 <= sigmaValue) (hp : p.Prime) (hKH : pkg.H < K) :
    0 <= Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
      candidateR pkg K (p : Real) := by
  have hb := (candidateB_bounds pkg (K := K) (x := (p : Real))
    (three_halves_le_prime_cast hp)).1
  have hnat : p <= sigmaValue * (p + 1) := by
    have hmul := Nat.mul_le_mul hsigma (Nat.le_succ p)
    simpa using hmul
  have hpRealPos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hcast : (p : Real) <=
      ((sigmaValue * (p + 1) : Nat) : Real) := by exact_mod_cast hnat
  have hlogChild := Real.log_le_log hpRealPos hcast
  simp only [candidateB, candidateR] at hb ⊢
  linarith

/-- The candidate bracket of an exit child has the uniform upper bound used
in equation (5.7). -/
theorem candidateExitBracket_le
    (pkg : PrimeEstimatePackage) {K : Real} {sigmaValue p : Nat}
    (hsigma : 1 <= sigmaValue) (hp : p.Prime) :
    Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
        candidateR pkg K (p : Real) <=
      Real.log (sigmaValue : Real) + K + pkg.H + 1 := by
  have hb := (candidateB_bounds pkg (K := K) (x := (p : Real))
    (three_halves_le_prime_cast hp)).2
  have hsigmaNe : (sigmaValue : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hsigma))
  have hpSuccNe : ((p + 1 : Nat) : Real) ≠ 0 := by positivity
  have hlogProduct :
      Real.log ((sigmaValue * (p + 1) : Nat) : Real) =
        Real.log (sigmaValue : Real) + Real.log ((p + 1 : Nat) : Real) := by
    simp only [Nat.cast_mul]
    rw [Real.log_mul hsigmaNe hpSuccNe]
  have hstep := log_prime_succ_le_log_prime_add_one hp
  rw [hlogProduct]
  simp only [candidateB, candidateR] at hb ⊢
  linarith

/-- Pointwise candidate-potential upper bound for an exit prime. -/
theorem packagedCandidateExitPotential_le
    (pkg : PrimeEstimatePackage) {K : Real}
    {sigmaValue frontier p : Nat}
    (hsigma : 1 <= sigmaValue) (hfrontier : 2 <= frontier)
    (hfrontierLt : frontier < p) (hp : p.Prime) (hKH : pkg.H < K) :
    packagedCandidateTerminalPotential pkg K sigmaValue p <=
      candidateExitPointwiseUpper pkg K sigmaValue frontier := by
  have hbracketNonneg := candidateExitBracket_nonneg pkg hsigma hp hKH
  have hbracketUpper := candidateExitBracket_le pkg (K := K) hsigma hp
  have hlogFrontier : 0 < Real.log (2 * (frontier : Real)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * frontier by omega))
  have hlogP : 0 < Real.log (2 * (p : Real)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * p by omega))
  have hargLe : (2 : Real) * frontier <= 2 * (p : Real) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 hfrontierLt.le)
  have hlogLe : Real.log (2 * (frontier : Real)) <=
      Real.log (2 * (p : Real)) :=
    Real.log_le_log (by positivity) hargLe
  have hC := pkg.C_upper (p : Real) (three_halves_le_prime_cast hp)
  have hdenom : pkg.cUpper / Real.log (2 * (p : Real)) <=
      pkg.cUpper / Real.log (2 * (frontier : Real)) :=
    div_le_div_of_nonneg_left pkg.cUpper_nonneg hlogFrontier hlogLe
  have hcoefficient :
      0 <= pkg.cUpper / Real.log (2 * (frontier : Real)) :=
    div_nonneg pkg.cUpper_nonneg hlogFrontier.le
  rw [packagedCandidateTerminalPotential_eq_expanded]
  calc
    pkg.C (p : Real) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) <=
      (pkg.cUpper / Real.log (2 * (p : Real))) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) :=
      mul_le_mul_of_nonneg_right hC hbracketNonneg
    _ <= (pkg.cUpper / Real.log (2 * (frontier : Real))) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) :=
      mul_le_mul_of_nonneg_right hdenom hbracketNonneg
    _ <= (pkg.cUpper / Real.log (2 * (frontier : Real))) *
        (Real.log (sigmaValue : Real) + K + pkg.H + 1) :=
      mul_le_mul_of_nonneg_left hbracketUpper hcoefficient
    _ <= candidateExitPointwiseUpper pkg K sigmaValue frontier := by
      have heq :
          candidateExitPointwiseUpper pkg K sigmaValue frontier =
            (pkg.cUpper / Real.log (2 * (frontier : Real))) *
              (Real.log (sigmaValue : Real) + K + pkg.H + 1) +
                pkg.cUpper := by
        simp only [candidateExitPointwiseUpper, forcedZ]
        ring
      rw [heq]
      exact le_add_of_nonneg_right pkg.cUpper_nonneg

/-- Once the threshold absorbs `K + H + 1`, the pointwise candidate exit
potential is at most `2 * cUpper * Z`. -/
theorem packagedCandidateExitPotential_le_two
    (pkg : PrimeEstimatePackage) {K : Real}
    {sigmaValue frontier p : Nat}
    (hsigma : 1 <= sigmaValue) (hfrontier : 2 <= frontier)
    (hfrontierLt : frontier < p) (hp : p.Prime) (hKH : pkg.H < K)
    (hthreshold : K + pkg.H + 1 <=
      Real.log (2 * (frontier : Real))) :
    packagedCandidateTerminalPotential pkg K sigmaValue p <=
      2 * pkg.cUpper * forcedZ (sigmaValue : Real) (frontier : Real) := by
  have hpoint := packagedCandidateExitPotential_le pkg hsigma hfrontier
    hfrontierLt hp hKH
  have hlog : 0 < Real.log (2 * (frontier : Real)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * frontier by omega))
  have hratio :
      (K + pkg.H + 1) / Real.log (2 * (frontier : Real)) <= 1 := by
    apply (div_le_iff₀ hlog).2
    simpa using hthreshold
  have hzOne : 1 <= forcedZ (sigmaValue : Real) (frontier : Real) := by
    simp only [forcedZ]
    apply le_add_of_nonneg_right
    exact div_nonneg (Real.log_natCast_nonneg sigmaValue) hlog.le
  calc
    packagedCandidateTerminalPotential pkg K sigmaValue p <=
        candidateExitPointwiseUpper pkg K sigmaValue frontier := hpoint
    _ <= 2 * pkg.cUpper *
        forcedZ (sigmaValue : Real) (frontier : Real) := by
      simp only [candidateExitPointwiseUpper]
      have hinside :
          forcedZ (sigmaValue : Real) (frontier : Real) +
              (K + pkg.H + 1) / Real.log (2 * (frontier : Real)) <=
            2 * forcedZ (sigmaValue : Real) (frontier : Real) := by
        linarith
      nlinarith [mul_nonneg pkg.cUpper_nonneg
        (sub_nonneg.mpr hinside)]

/-! ## The finite exit sum -/

/-- Equation (5.9) for any actual eligible subset of the full short prime
interval. -/
theorem forcedExitCandidateCost_le_short_interval
    (pkg : PrimeEstimatePackage) {K : Real}
    {sigmaValue frontier : Nat} {eligible : Finset Nat}
    (hsigma : 1 <= sigmaValue) (hfrontier : 2 <= frontier)
    (hKH : pkg.H < K)
    (hthreshold : K + pkg.H + 1 <=
      Real.log (2 * (frontier : Real)))
    (heligible : eligible ⊆ forcedExitInterval frontier) :
    forcedExitCandidateCost pkg K sigmaValue eligible <=
      2 * (pkg.cUpper * pkg.M3) /
        Real.log (2 * (frontier : Real)) *
          forcedZ (sigmaValue : Real) (frontier : Real) := by
  let upper :=
    2 * pkg.cUpper * forcedZ (sigmaValue : Real) (frontier : Real)
  have hsigmaReal : (1 : Real) <= sigmaValue := by exact_mod_cast hsigma
  have hfrontierReal : (1 : Real) <= frontier := by
    exact_mod_cast (one_le_two.trans hfrontier)
  have hz : 0 <= forcedZ (sigmaValue : Real) (frontier : Real) :=
    forcedZ_nonneg_of_one_le hsigmaReal hfrontierReal
  have hupper : 0 <= upper := by
    dsimp [upper]
    exact mul_nonneg (mul_nonneg (by norm_num) pkg.cUpper_nonneg) hz
  have hpoint : forall p, p ∈ eligible ->
      packagedCandidateTerminalPotential pkg K sigmaValue p / (p : Real) <=
        upper * ((p : Real)⁻¹) := by
    intro p hpEligible
    have hpInterval := heligible hpEligible
    have hpPrime : p.Prime :=
      Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hpInterval).1
    have hpGt : frontier < p := (Finset.mem_filter.mp hpInterval).2
    have hpPotential := packagedCandidateExitPotential_le_two pkg hsigma
      hfrontier hpGt hpPrime hKH hthreshold
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpPotential
      (inv_nonneg.mpr (Nat.cast_nonneg p))
  have hreciprocalSubset :
      (∑ p ∈ eligible, ((p : Real)⁻¹)) <=
        ∑ p ∈ forcedExitInterval frontier, ((p : Real)⁻¹) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg heligible
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hshort := forcedExitInterval_reciprocal_sum_le pkg hfrontier
  rw [forcedExitCandidateCost]
  calc
    (∑ p ∈ eligible,
        packagedCandidateTerminalPotential pkg K sigmaValue p / (p : Real)) <=
      ∑ p ∈ eligible, upper * ((p : Real)⁻¹) :=
        Finset.sum_le_sum fun p hp => hpoint p hp
    _ = upper * (∑ p ∈ eligible, ((p : Real)⁻¹)) := by
      rw [Finset.mul_sum]
    _ <= upper *
        (∑ p ∈ forcedExitInterval frontier, ((p : Real)⁻¹)) :=
      mul_le_mul_of_nonneg_left hreciprocalSubset hupper
    _ <= upper *
        (pkg.M3 / Real.log (2 * (frontier : Real))) :=
      mul_le_mul_of_nonneg_left hshort hupper
    _ = 2 * (pkg.cUpper * pkg.M3) /
        Real.log (2 * (frontier : Real)) *
          forcedZ (sigmaValue : Real) (frontier : Real) := by
      dsimp [upper]
      ring

/-- Equation (5.9) directly from prime, frontier, and recurrence conditions
on the actual eligible exit set. -/
theorem forcedExitCandidateCost_le_of_exit_conditions
    (pkg : PrimeEstimatePackage) {K tau : Real}
    {sigmaValue frontier : Nat} {eligible : Finset Nat}
    (hsigma : 1 <= sigmaValue) (hfrontier : 2 <= frontier)
    (htau : 0 < tau) (hforced : tau <= (frontier : Real))
    (hprime : forall p, p ∈ eligible -> p.Prime)
    (hgt : forall p, p ∈ eligible -> frontier < p)
    (hexit : forall p, p ∈ eligible -> rhoNext tau (p : Real) < 1)
    (hKH : pkg.H < K)
    (hthreshold : K + pkg.H + 1 <=
      Real.log (2 * (frontier : Real))) :
    forcedExitCandidateCost pkg K sigmaValue eligible <=
      2 * (pkg.cUpper * pkg.M3) /
        Real.log (2 * (frontier : Real)) *
          forcedZ (sigmaValue : Real) (frontier : Real) := by
  apply forcedExitCandidateCost_le_short_interval pkg hsigma hfrontier
    hKH hthreshold
  exact forcedExitEligible_subset_interval htau hforced hprime hgt hexit

/-! ## Direct forced-boundary feeders -/

/-- If an actual exit child exists above the current frontier, then the
current forced ratio is strictly less than three.  This is the implication
used after equation (5.10) in the manuscript. -/
theorem frontier_div_tau_lt_three_of_exit
    {tau : Real} {frontier p : Nat}
    (htau : 1 <= tau) (hgt : frontier < p)
    (hexit : rhoNext tau (p : Real) < 1) :
    (frontier : Real) / tau < 3 := by
  have htauPos : 0 < tau := lt_of_lt_of_le zero_lt_one htau
  have hpNonneg : (0 : Real) <= p := by positivity
  have hpRange := exit_range htauPos hpNonneg hexit
  have hfrontierLt : (frontier : Real) < p := by exact_mod_cast hgt
  have hfrontierRange : (frontier : Real) < 2 * tau + 1 :=
    hfrontierLt.trans hpRange
  have hdiv : (frontier : Real) / tau < (2 * tau + 1) / tau :=
    div_lt_div_of_pos_right hfrontierRange htauPos
  have honeDiv : 1 / tau <= 1 := by
    exact (div_le_one htauPos).2 htau
  calc
    (frontier : Real) / tau < (2 * tau + 1) / tau := hdiv
    _ = 2 + 1 / tau := by
      field_simp [ne_of_gt htauPos]
    _ <= 3 := by linarith

/-- The existing forced Bellman boundary with its exit premise discharged by
the short-interval theorem. -/
theorem forcedBoundaryCost_le_parent_of_exit_subset
    (pkg : PrimeEstimatePackage)
    {A a tau K : Real} {sigmaValue frontier : Nat}
    {eligible : Finset Nat}
    (hA0 : 0 <= A) (ha : 0 < a) (hsigma : 1 <= sigmaValue)
    (htau : 1 <= tau) (hforced : tau <= (frontier : Real))
    (hfrontier : 2 <= frontier)
    (hratio : (frontier : Real) / tau <= 3)
    (hlog : 1 <= Real.log (2 * (frontier : Real)))
    (hcontinuingThreshold :
      8 * Real.exp (2 * a) * pkg.tailConstant a <=
        Real.log (2 * (frontier : Real)))
    (hA : 8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a) <= A)
    (hKH : pkg.H < K)
    (hcandidateThreshold : K + pkg.H + 1 <=
      Real.log (2 * (frontier : Real)))
    (heligible : eligible ⊆ forcedExitInterval frontier) :
    forcedExitCandidateCost pkg K sigmaValue eligible +
        continuingForcedCost A a (sigmaValue : Real) tau (frontier : Real) <=
      forcedW A a (sigmaValue : Real) tau (frontier : Real) := by
  have hsigmaReal : (1 : Real) <= sigmaValue := by exact_mod_cast hsigma
  have hfrontierReal : (2 : Real) <= frontier := by exact_mod_cast hfrontier
  have hexiting := forcedExitCandidateCost_le_short_interval pkg hsigma
    hfrontier hKH hcandidateThreshold heligible
  exact forcedBoundaryCost_le_parent pkg hA0 ha hsigmaReal htau hforced
    hfrontierReal hratio hlog hcontinuingThreshold hA hexiting

/-- Direct forced Bellman boundary from the actual prime and recurrence
conditions defining the eligible exit family. -/
theorem forcedBoundaryCost_le_parent_of_exit_conditions
    (pkg : PrimeEstimatePackage)
    {A a tau K : Real} {sigmaValue frontier : Nat}
    {eligible : Finset Nat}
    (hA0 : 0 <= A) (ha : 0 < a) (hsigma : 1 <= sigmaValue)
    (htau : 1 <= tau) (hforced : tau <= (frontier : Real))
    (hfrontier : 2 <= frontier)
    (hlog : 1 <= Real.log (2 * (frontier : Real)))
    (hcontinuingThreshold :
      8 * Real.exp (2 * a) * pkg.tailConstant a <=
        Real.log (2 * (frontier : Real)))
    (hA : 8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a) <= A)
    (hKH : pkg.H < K)
    (hcandidateThreshold : K + pkg.H + 1 <=
      Real.log (2 * (frontier : Real)))
    (hprime : forall p, p ∈ eligible -> p.Prime)
    (hgt : forall p, p ∈ eligible -> frontier < p)
    (hexit : forall p, p ∈ eligible -> rhoNext tau (p : Real) < 1) :
    forcedExitCandidateCost pkg K sigmaValue eligible +
        continuingForcedCost A a (sigmaValue : Real) tau (frontier : Real) <=
      forcedW A a (sigmaValue : Real) tau (frontier : Real) := by
  classical
  by_cases hnonempty : eligible.Nonempty
  · obtain ⟨p, hp⟩ := hnonempty
    have hratio : (frontier : Real) / tau <= 3 :=
      (frontier_div_tau_lt_three_of_exit htau (hgt p hp) (hexit p hp)).le
    apply forcedBoundaryCost_le_parent_of_exit_subset pkg hA0 ha hsigma htau
      hforced hfrontier hratio hlog hcontinuingThreshold hA hKH
      hcandidateThreshold
    exact forcedExitEligible_subset_interval
      (lt_of_lt_of_le zero_lt_one htau) hforced hprime hgt hexit
  · have hempty : eligible = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    subst eligible
    simp only [forcedExitCandidateCost, Finset.sum_empty, zero_add]
    have hsigmaReal : (1 : Real) <= sigmaValue := by exact_mod_cast hsigma
    have hfrontierReal : (2 : Real) <= frontier := by exact_mod_cast hfrontier
    have hparent : 0 <=
        forcedW A a (sigmaValue : Real) tau (frontier : Real) :=
      forcedW_nonneg hA0 hsigmaReal (one_le_two.trans hfrontierReal)
    have hcontinuing := continuingForcedCost_le_quarter_of_threshold pkg
      hA0 ha hsigmaReal htau hforced hfrontierReal hcontinuingThreshold
    linarith

/-! ## Concrete finite-prime potential adapter -/

/-- Exit cost formed with the concrete finite candidate potential. -/
def finiteForcedExitCandidateCost (K : Real) (sigmaValue : Nat)
    (eligible : Finset Nat) : Real :=
  eligible.sum fun p =>
    finiteCandidateTerminalPotential K sigmaValue p / (p : Real)

/-- Explicit package matching identifies packaged and concrete exit costs. -/
theorem forcedExitCandidateCost_eq_finite
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    (K : Real) (sigmaValue : Nat) (eligible : Finset Nat) :
    forcedExitCandidateCost pkg K sigmaValue eligible =
      finiteForcedExitCandidateCost K sigmaValue eligible := by
  apply Finset.sum_congr rfl
  intro p _
  rw [packagedCandidateTerminalPotential_eq_finite pkg hmatch]

/-- Concrete finite-prime form of equation (5.9). -/
theorem finiteForcedExitCandidateCost_le_short_interval
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} {sigmaValue frontier : Nat} {eligible : Finset Nat}
    (hsigma : 1 <= sigmaValue) (hfrontier : 2 <= frontier)
    (hKH : pkg.H < K)
    (hthreshold : K + pkg.H + 1 <=
      Real.log (2 * (frontier : Real)))
    (heligible : eligible ⊆ forcedExitInterval frontier) :
    finiteForcedExitCandidateCost K sigmaValue eligible <=
      2 * (pkg.cUpper * pkg.M3) /
        Real.log (2 * (frontier : Real)) *
          forcedZ (sigmaValue : Real) (frontier : Real) := by
  rw [← forcedExitCandidateCost_eq_finite pkg hmatch]
  exact forcedExitCandidateCost_le_short_interval pkg hsigma hfrontier
    hKH hthreshold heligible

end

end LeanProofs.E469.Main
