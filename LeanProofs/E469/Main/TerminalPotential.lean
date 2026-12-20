-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/TerminalPotential.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PrimeFunctions
import LeanProofs.E469.Main.TreeInstantiation

/-!
# Uniform candidate terminal potential

This module proves the positive candidate-terminal charge used to convert the
potential-weighted prefix-tree estimate into an unweighted reciprocal bound.
The analytic package and the concrete finite prime functions are related only
through an explicit matching hypothesis.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-! ## Packaged and concrete terminal potentials -/

/-- The candidate potential at the child produced by adjoining `p` to a
parent whose divisor sum is `sigmaValue`. -/
def packagedCandidateTerminalPotential (pkg : PrimeEstimatePackage)
    (K : Real) (sigmaValue p : Nat) : Real :=
  (packagedCandidateFrontier pkg
    (Real.log ((sigmaValue * (p + 1) : Nat) : Real)) K p).potential

/-- The same candidate terminal potential using the concrete finite prime
functions. -/
def finiteCandidateTerminalPotential
    (K : Real) (sigmaValue p : Nat) : Real :=
  (finiteCandidateFrontier
    (Real.log ((sigmaValue * (p + 1) : Nat) : Real)) K p).potential

/-- Explicit package matching identifies the packaged and concrete terminal
potentials. -/
theorem packagedCandidateTerminalPotential_eq_finite
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    (K : Real) (sigmaValue p : Nat) :
    packagedCandidateTerminalPotential pkg K sigmaValue p =
      finiteCandidateTerminalPotential K sigmaValue p := by
  unfold packagedCandidateTerminalPotential finiteCandidateTerminalPotential
  rw [packagedCandidateFrontier_eq_finiteCandidateFrontier pkg hmatch]

/-- The universal terminal lower constant supplied by a prime-estimate
package. -/
def candidateTerminalLower (pkg : PrimeEstimatePackage) : Real :=
  pkg.cLower / 2

/-- The terminal lower constant is strictly positive. -/
theorem candidateTerminalLower_pos (pkg : PrimeEstimatePackage) :
    0 < candidateTerminalLower pkg := by
  exact div_pos pkg.cLower_pos (by norm_num)

/-! ## Elementary logarithmic estimates -/

/-- A prime frontier automatically lies in the range of the packaged
`C_lower` estimate. -/
theorem three_halves_le_prime_cast {p : Nat} (hp : p.Prime) :
    (3 / 2 : Real) <= (p : Real) := by
  have hpTwo : (2 : Real) <= p := by exact_mod_cast hp.two_le
  exact (by norm_num : (3 / 2 : Real) <= 2).trans hpTwo

/-- The ratio `log p / log (2p)` is at least one half for every prime `p`. -/
theorem half_le_log_div_log_two_mul {p : Nat} (hp : p.Prime) :
    (1 / 2 : Real) <= Real.log (p : Real) / Real.log (2 * (p : Real)) := by
  have hpReal : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hlogP : 0 < Real.log (p : Real) := Real.log_pos hpReal
  have htwoLe : (2 : Real) <= p := by exact_mod_cast hp.two_le
  have hmulLe : (2 : Real) * p <= (p : Real) * p :=
    mul_le_mul_of_nonneg_right htwoLe (by positivity)
  have htwoPPos : (0 : Real) < 2 * (p : Real) := by positivity
  have hlogTwoP : 0 < Real.log (2 * (p : Real)) :=
    Real.log_pos (by nlinarith [hpReal])
  have hlogMul :
      Real.log (2 * (p : Real)) <= Real.log ((p : Real) * p) :=
    Real.log_le_log htwoPPos hmulLe
  have hlogBound : Real.log (2 * (p : Real)) <= 2 * Real.log (p : Real) := by
    rw [Real.log_mul (ne_of_gt (by exact_mod_cast hp.pos : (0 : Real) < p))
      (ne_of_gt (by exact_mod_cast hp.pos : (0 : Real) < p))] at hlogMul
    linarith
  apply (le_div_iff₀ hlogTwoP).2
  linarith

/-- The child divisor sum is large enough to contribute at least twice the
prime logarithm when `p <= sigmaValue`. -/
theorem two_log_prime_le_child_log {sigmaValue p : Nat}
    (hp : p.Prime) (hpSigma : p <= sigmaValue) :
    2 * Real.log (p : Real) <=
      Real.log ((sigmaValue * (p + 1) : Nat) : Real) := by
  have hnat : p * p <= sigmaValue * (p + 1) :=
    Nat.mul_le_mul hpSigma (Nat.le_succ p)
  have hcast : (p : Real) * p <=
      (sigmaValue : Real) * (p + 1 : Nat) := by
    exact_mod_cast hnat
  have hpRealPos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log (mul_pos hpRealPos hpRealPos) hcast
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.log_mul hpRealPos.ne' hpRealPos.ne', two_mul] using hlog

/-! ## The uniform terminal lower bound -/

/-- Expanded form of the packaged candidate terminal potential. -/
theorem packagedCandidateTerminalPotential_eq_expanded
    (pkg : PrimeEstimatePackage) (K : Real) (sigmaValue p : Nat) :
    packagedCandidateTerminalPotential pkg K sigmaValue p =
      pkg.C (p : Real) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) := by
  rfl

/-- The bracket in a candidate terminal child is at least `log p`. -/
theorem log_prime_le_candidate_terminal_bracket
    (pkg : PrimeEstimatePackage) {K : Real} {sigmaValue p : Nat}
    (hp : p.Prime) (hpSigma : p <= sigmaValue) (hKH : pkg.H < K) :
    Real.log (p : Real) <=
      Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
        candidateR pkg K (p : Real) := by
  have hb := (candidateB_bounds pkg (K := K) (x := (p : Real))
    (three_halves_le_prime_cast hp)).1
  have hchild := two_log_prime_le_child_log hp hpSigma
  simp only [candidateB, candidateR] at hb ⊢
  linarith

/-- The packaged lower estimate for `C` gives a universal positive lower
bound for `C(p) * log p`. -/
theorem candidateTerminalLower_le_C_mul_log
    (pkg : PrimeEstimatePackage) {p : Nat} (hp : p.Prime) :
    candidateTerminalLower pkg <=
      pkg.C (p : Real) * Real.log (p : Real) := by
  have hlogP : 0 <= Real.log (p : Real) :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).le
  have hratio := half_le_log_div_log_two_mul hp
  have hC := pkg.C_lower (p : Real) (three_halves_le_prime_cast hp)
  calc
    candidateTerminalLower pkg = pkg.cLower * (1 / 2 : Real) := by
      simp only [candidateTerminalLower]
      ring
    _ <= pkg.cLower *
        (Real.log (p : Real) / Real.log (2 * (p : Real))) :=
      mul_le_mul_of_nonneg_left hratio pkg.cLower_pos.le
    _ = (pkg.cLower / Real.log (2 * (p : Real))) *
        Real.log (p : Real) := by ring
    _ <= pkg.C (p : Real) * Real.log (p : Real) :=
      mul_le_mul_of_nonneg_right hC hlogP

/-- Every candidate terminal child has potential at least `cLower / 2`.
No identification of the packaged functions with finite prime functions is
needed for this analytic statement. -/
theorem packagedCandidateTerminalPotential_lower
    (pkg : PrimeEstimatePackage) {K : Real} {sigmaValue p : Nat}
    (hp : p.Prime) (hpSigma : p <= sigmaValue) (hKH : pkg.H < K) :
    candidateTerminalLower pkg <=
      packagedCandidateTerminalPotential pkg K sigmaValue p := by
  have hbracket :=
    log_prime_le_candidate_terminal_bracket pkg hp hpSigma hKH
  calc
    candidateTerminalLower pkg <=
        pkg.C (p : Real) * Real.log (p : Real) :=
      candidateTerminalLower_le_C_mul_log pkg hp
    _ <= pkg.C (p : Real) *
        (Real.log ((sigmaValue * (p + 1) : Nat) : Real) +
          candidateR pkg K (p : Real)) :=
      mul_le_mul_of_nonneg_left hbracket (pkg.C_nonneg (p : Real))
    _ = packagedCandidateTerminalPotential pkg K sigmaValue p :=
      (packagedCandidateTerminalPotential_eq_expanded
        pkg K sigmaValue p).symm

/-- Concrete finite prime functions inherit the same lower bound when their
agreement with the package is supplied explicitly. -/
theorem finiteCandidateTerminalPotential_lower
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} {sigmaValue p : Nat}
    (hp : p.Prime) (hpSigma : p <= sigmaValue) (hKH : pkg.H < K) :
    candidateTerminalLower pkg <=
      finiteCandidateTerminalPotential K sigmaValue p := by
  rw [← packagedCandidateTerminalPotential_eq_finite
    pkg hmatch K sigmaValue p]
  exact packagedCandidateTerminalPotential_lower pkg hp hpSigma hKH

/-! ## Prefix-closure adapters -/

namespace PrefixClosureModel

variable {ι : Type*} [DecidableEq ι]

/-- Pointwise adapter from packaged candidate terminal data to the terminal
charge lower hypothesis consumed by `reciprocalPrimeProduct_summable_of_prefixClosure`. -/
theorem candidateTerminalCharge_lower
    (model : PrefixClosureModel ι Nat)
    (pkg : PrimeEstimatePackage) (K : Real)
    (sigmaValue terminalPrime : ι -> Nat)
    (hprime : forall i, (terminalPrime i).Prime)
    (hprimeLe : forall i, terminalPrime i <= sigmaValue i)
    (hcharge : forall i,
      model.terminalCharge (model.word i) =
        packagedCandidateTerminalPotential pkg K
          (sigmaValue i) (terminalPrime i))
    (hKH : pkg.H < K) :
    forall i,
      candidateTerminalLower pkg <=
        model.terminalCharge (model.word i) := by
  intro i
  rw [hcharge i]
  exact packagedCandidateTerminalPotential_lower pkg
    (hprime i) (hprimeLe i) hKH

/-- Concrete finite-function version of the terminal-charge adapter. Package
matching is an explicit argument. -/
theorem finiteCandidateTerminalCharge_lower
    (model : PrefixClosureModel ι Nat)
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    (K : Real) (sigmaValue terminalPrime : ι -> Nat)
    (hprime : forall i, (terminalPrime i).Prime)
    (hprimeLe : forall i, terminalPrime i <= sigmaValue i)
    (hcharge : forall i,
      model.terminalCharge (model.word i) =
        finiteCandidateTerminalPotential K
          (sigmaValue i) (terminalPrime i))
    (hKH : pkg.H < K) :
    forall i,
      candidateTerminalLower pkg <=
        model.terminalCharge (model.word i) := by
  intro i
  rw [hcharge i]
  exact finiteCandidateTerminalPotential_lower pkg hmatch
    (hprime i) (hprimeLe i) hKH

/-- Candidate terminal data discharge the terminal lower-bound field in the
prime-word prefix-closure summability theorem. -/
theorem reciprocalPrimeProduct_summable_of_candidateTerminals
    (model : PrefixClosureModel ι Nat)
    (hweight : model.edgeWeight = reciprocalPrimeEdgeWeight)
    (pkg : PrimeEstimatePackage) (K : Real)
    (sigmaValue terminalPrime : ι -> Nat)
    (hprime : forall i, (terminalPrime i).Prime)
    (hprimeLe : forall i, terminalPrime i <= sigmaValue i)
    (hcharge : forall i,
      model.terminalCharge (model.word i) =
        packagedCandidateTerminalPotential pkg K
          (sigmaValue i) (terminalPrime i))
    (hKH : pkg.H < K) :
    Summable (fun i => (((model.word i).prod : Nat) : Real)⁻¹) ∧
      (∑' i, (((model.word i).prod : Nat) : Real)⁻¹) <=
        model.budget [] / candidateTerminalLower pkg := by
  exact reciprocalPrimeProduct_summable_of_prefixClosure
    model hweight (candidateTerminalLower pkg)
      (candidateTerminalLower_pos pkg)
      (model.candidateTerminalCharge_lower pkg K sigmaValue terminalPrime
        hprime hprimeLe hcharge hKH)

end PrefixClosureModel

end

end LeanProofs.E469.Main
