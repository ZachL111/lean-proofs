-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PrimeFunctions.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CandidatePotential
import LeanProofs.E469.Main.PrimeEstimates
import Mathlib.NumberTheory.PrimeCounting

/-!
# Concrete finite prime functions

This module realizes the functions `C` and `S` from Section 3 of the
manuscript as a finite product and a finite sum over the primes at or below a
natural-number frontier. It also connects these functions to
`CandidateFrontier` and proves the exact telescoping identity along a finite
path of consecutive primes.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-- The finite set of primes at or below the natural-number frontier `x`. -/
def primesThrough (x : Nat) : Finset Nat :=
  (Finset.range (x + 1)).filter Nat.Prime

/-- Membership in `primesThrough` is primality together with the frontier
bound. -/
@[simp] theorem mem_primesThrough {p x : Nat} :
    p ∈ primesThrough x ↔ Nat.Prime p ∧ p ≤ x := by
  simp [primesThrough, and_comm]

/-- The factor `p / (p + 1)` contributed by a prime to `C`. -/
def finitePrimeFactor (p : Nat) : Real :=
  (p : Real) / ((p : Real) + 1)

/-- The summand `log (p + 1) / (p + 1)` contributed by a prime to `S`. -/
def finitePrimeLogTerm (p : Nat) : Real :=
  Real.log ((p : Real) + 1) / ((p : Real) + 1)

/-- The concrete finite product `C(x)` over all primes at or below `x`. -/
def finitePrimeC (x : Nat) : Real :=
  (primesThrough x).prod finitePrimeFactor

/-- The concrete finite sum `S(x)` over all primes at or below `x`. -/
def finitePrimeS (x : Nat) : Real :=
  (primesThrough x).sum finitePrimeLogTerm

/-- The concrete remainder `R(x) = K - S(x)`. -/
def finitePrimeR (K : Real) (x : Nat) : Real :=
  K - finitePrimeS x

/-- The analytic package agrees with the concrete finite prime functions at
every natural-number frontier. -/
def PrimeEstimatePackage.MatchesFinitePrimeFunctions
    (pkg : PrimeEstimatePackage) : Prop :=
  ∀ x : Nat,
    pkg.C (x : Real) = finitePrimeC x ∧
      pkg.S (x : Real) = finitePrimeS x

/-- The concrete numeric candidate frontier at `x`. -/
def finiteCandidateFrontier (logSigma K : Real) (x : Nat) :
    CandidateFrontier where
  c := finitePrimeC x
  r := finitePrimeR K x
  logSigma := logSigma

/-- The candidate frontier obtained directly from a prime-estimate package. -/
def packagedCandidateFrontier (pkg : PrimeEstimatePackage)
    (logSigma K : Real) (x : Nat) : CandidateFrontier where
  c := pkg.C (x : Real)
  r := candidateR pkg K (x : Real)
  logSigma := logSigma

/-- Agreement of the packaged functions with the finite functions gives the
same candidate frontier. -/
theorem packagedCandidateFrontier_eq_finiteCandidateFrontier
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    (logSigma K : Real) (x : Nat) :
    packagedCandidateFrontier pkg logSigma K x =
      finiteCandidateFrontier logSigma K x := by
  rcases hmatch x with ⟨hC, hS⟩
  simp [packagedCandidateFrontier, finiteCandidateFrontier,
    finitePrimeR, candidateR, hC, hS]

/-- `p` is the first prime strictly after the natural-number frontier `r`. -/
structure IsNextPrime (r p : Nat) : Prop where
  lt : r < p
  prime : Nat.Prime p
  noPrimeBetween : ∀ q : Nat, Nat.Prime q → r < q → q < p → False

/-- Passing to the next prime inserts exactly that prime into the finite prime
set. -/
theorem primesThrough_nextPrime {r p : Nat} (hnext : IsNextPrime r p) :
    primesThrough p = insert p (primesThrough r) := by
  ext q
  simp only [mem_primesThrough, Finset.mem_insert]
  constructor
  · rintro ⟨hqPrime, hqp⟩
    by_cases hEq : q = p
    · exact Or.inl hEq
    · right
      refine ⟨hqPrime, ?_⟩
      by_contra hqr
      have hrq : r < q := Nat.lt_of_not_ge hqr
      have hqp' : q < p := Nat.lt_of_le_of_ne hqp hEq
      exact hnext.noPrimeBetween q hqPrime hrq hqp'
  · rintro (rfl | ⟨hqPrime, hqr⟩)
    · exact ⟨hnext.prime, le_rfl⟩
    · exact ⟨hqPrime, hqr.trans hnext.lt.le⟩

/-- The new prime is not present at the preceding frontier. -/
theorem nextPrime_not_mem_primesThrough {r p : Nat}
    (hnext : IsNextPrime r p) :
    p ∉ primesThrough r := by
  rw [mem_primesThrough]
  exact fun hmem => (not_le_of_gt hnext.lt) hmem.2

/-- Exact consecutive-prime update for the finite product `C`. -/
theorem finitePrimeC_nextPrime {r p : Nat} (hnext : IsNextPrime r p) :
    finitePrimeC p = finitePrimeC r * finitePrimeFactor p := by
  rw [finitePrimeC, finitePrimeC, primesThrough_nextPrime hnext,
    Finset.prod_insert (nextPrime_not_mem_primesThrough hnext)]
  ring

/-- Exact consecutive-prime update for the finite sum `S`. -/
theorem finitePrimeS_nextPrime {r p : Nat} (hnext : IsNextPrime r p) :
    finitePrimeS p = finitePrimeS r + finitePrimeLogTerm p := by
  rw [finitePrimeS, finitePrimeS, primesThrough_nextPrime hnext,
    Finset.sum_insert (nextPrime_not_mem_primesThrough hnext)]
  ring

/-- Exact consecutive-prime update for `R = K - S`. -/
theorem finitePrimeR_nextPrime (K : Real) {r p : Nat}
    (hnext : IsNextPrime r p) :
    finitePrimeR K p = finitePrimeR K r - finitePrimeLogTerm p := by
  rw [finitePrimeR, finitePrimeR, finitePrimeS_nextPrime hnext]
  ring

/-- The concrete next-prime update is exactly `CandidateFrontier.advance`. -/
theorem finiteCandidateFrontier_nextPrime (logSigma K : Real) {r p : Nat}
    (hnext : IsNextPrime r p) :
    finiteCandidateFrontier logSigma K p =
      (finiteCandidateFrontier logSigma K r).advance (p : Real) := by
  simp [finiteCandidateFrontier, CandidateFrontier.advance,
    finitePrimeC_nextPrime hnext, finitePrimeR_nextPrime K hnext,
    finitePrimeFactor, finitePrimeLogTerm]
  ring

/-- The concrete candidate potential at a natural-number frontier. -/
theorem finiteCandidateFrontier_potential (logSigma K : Real) (x : Nat) :
    (finiteCandidateFrontier logSigma K x).potential =
      finitePrimeC x * (logSigma + finitePrimeR K x) := by
  rfl

/-- The explicit cost of the candidate edge indexed by `p`. -/
def finitePrimeEdgeCost (logSigma K : Real) (p : Nat) : Real :=
  finitePrimeC p / (p : Real) *
    (logSigma + Real.log ((p : Real) + 1) + finitePrimeR K p)

/-- A concrete candidate edge has the manuscript's explicit edge cost. -/
theorem edgeCost_eq_finitePrimeEdgeCost (logSigma K : Real) {r p : Nat}
    (hnext : IsNextPrime r p) :
    (finiteCandidateFrontier logSigma K r).edgeCost (p : Real) =
      finitePrimeEdgeCost logSigma K p := by
  rw [CandidateFrontier.edgeCost, CandidateFrontier.childPotential]
  rw [<- finiteCandidateFrontier_nextPrime logSigma K hnext]
  simp [finitePrimeEdgeCost, finiteCandidateFrontier]
  ring

/-- The one-edge concrete cost is exactly the drop in concrete potential. -/
theorem finitePrimeEdgeCost_eq_potential_sub (logSigma K : Real)
    {r p : Nat} (hnext : IsNextPrime r p) :
    finitePrimeEdgeCost logSigma K p =
      (finiteCandidateFrontier logSigma K r).potential -
        (finiteCandidateFrontier logSigma K p).potential := by
  rw [<- edgeCost_eq_finitePrimeEdgeCost logSigma K hnext]
  rw [CandidateFrontier.edgeCost_eq_potential_sub_advance _
    (by exact_mod_cast hnext.prime.pos)]
  rw [<- finiteCandidateFrontier_nextPrime logSigma K hnext]

/-- A list that successively takes the first prime after each current
frontier. -/
def IsConsecutivePrimePath : Nat -> List Nat -> Prop
  | _, [] => True
  | r, p :: ps => IsNextPrime r p ∧ IsConsecutivePrimePath p ps

/-- The last natural-number frontier reached by a finite path. -/
def finalPrimeFrontier : Nat -> List Nat -> Nat
  | r, [] => r
  | _, p :: ps => finalPrimeFrontier p ps

/-- Every member of a consecutive prime path is prime. -/
theorem IsConsecutivePrimePath.all_prime {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) :
    ∀ p ∈ ps, Nat.Prime p := by
  induction ps generalizing r with
  | nil => simp
  | cons p ps ih =>
      rcases hpath with ⟨hnext, htail⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hnext.prime
      · exact ih htail q hq

/-- Advancing a concrete candidate frontier along a consecutive prime path
lands at the concrete final frontier. -/
theorem advancePath_eq_finiteCandidateFrontier
    (logSigma K : Real) {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) :
    (finiteCandidateFrontier logSigma K r).advancePath
        (List.map (fun p : Nat => (p : Real)) ps) =
      finiteCandidateFrontier logSigma K (finalPrimeFrontier r ps) := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
      rcases hpath with ⟨hnext, htail⟩
      simp only [List.map_cons, CandidateFrontier.advancePath,
        finalPrimeFrontier]
      rw [<- finiteCandidateFrontier_nextPrime logSigma K hnext]
      exact ih htail

/-- Candidate path cost equals the explicit sum of its concrete prime-edge
costs. -/
theorem pathCost_eq_sum_finitePrimeEdgeCost
    (logSigma K : Real) {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) :
    (finiteCandidateFrontier logSigma K r).pathCost
        (List.map (fun p : Nat => (p : Real)) ps) =
      (ps.map (finitePrimeEdgeCost logSigma K)).sum := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
      rcases hpath with ⟨hnext, htail⟩
      simp only [List.map_cons, CandidateFrontier.pathCost, List.sum_cons]
      rw [edgeCost_eq_finitePrimeEdgeCost logSigma K hnext]
      rw [<- finiteCandidateFrontier_nextPrime logSigma K hnext]
      rw [ih htail]

/-- Exact finite telescoping for the concrete prime functions. This is the
finite natural-frontier form of equation (4.4). -/
theorem sum_finitePrimeEdgeCost_eq_potential_sub
    (logSigma K : Real) {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) :
    (ps.map (finitePrimeEdgeCost logSigma K)).sum =
      (finiteCandidateFrontier logSigma K r).potential -
        (finiteCandidateFrontier logSigma K
          (finalPrimeFrontier r ps)).potential := by
  rw [<- pathCost_eq_sum_finitePrimeEdgeCost logSigma K hpath]
  rw [CandidateFrontier.pathCost_eq_potential_sub_advancePath]
  · rw [advancePath_eq_finiteCandidateFrontier logSigma K hpath]
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact_mod_cast (hpath.all_prime q hq).pos

/-- The expanded finite telescoping identity in terms of concrete `C` and
`R`. -/
theorem sum_finitePrimeEdgeCost_eq_expanded
    (logSigma K : Real) {r : Nat} {ps : List Nat}
    (hpath : IsConsecutivePrimePath r ps) :
    (ps.map (finitePrimeEdgeCost logSigma K)).sum =
      finitePrimeC r * (logSigma + finitePrimeR K r) -
        finitePrimeC (finalPrimeFrontier r ps) *
          (logSigma + finitePrimeR K (finalPrimeFrontier r ps)) := by
  rw [sum_finitePrimeEdgeCost_eq_potential_sub logSigma K hpath]
  rw [finiteCandidateFrontier_potential,
    finiteCandidateFrontier_potential]

end

end LeanProofs.E469.Main
