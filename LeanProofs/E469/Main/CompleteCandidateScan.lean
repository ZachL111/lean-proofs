-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CompleteCandidateScan.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CandidateBoundary
import Mathlib.Data.Finset.Sort

/-!
# Canonical complete candidate scans

Every candidate range is a finite initial interval of the primes above the
current artificial frontier. This module constructs that interval directly
and proves both the consecutive-prime and completeness fields required by the
candidate telescoping theorem.
-/

namespace LeanProofs.E469.Main

noncomputable section

namespace ArithmeticTreeState

variable {ctx : ArithmeticTreeContext}

/-- Candidate membership is downward closed in the prime label. -/
theorem isCandidatePrime_of_le (state : ArithmeticTreeState ctx)
    {q p : Nat} (hqp : q <= p) (hp : state.IsCandidatePrime p) :
    state.IsCandidatePrime q := by
  exact (Nat.mul_le_mul_right (leastGap state.current) hqp).trans hp

/-- A strictly sorted list containing exactly the candidate primes above a
frontier is a consecutive prime path from that frontier. -/
theorem isConsecutivePrimePath_of_mem_iff
    (state : ArithmeticTreeState ctx) (frontier : Nat) (ps : List Nat)
    (hsorted : ps.Pairwise (fun p q => p < q))
    (hmem : forall p, p ∈ ps <->
      p.Prime ∧ frontier < p ∧ state.IsCandidatePrime p) :
    IsConsecutivePrimePath frontier ps := by
  induction ps generalizing frontier with
  | nil => trivial
  | cons p ps ih =>
      have hpData : p.Prime ∧ frontier < p ∧ state.IsCandidatePrime p :=
        (hmem p).mp (by simp)
      have hsortedParts := List.pairwise_cons.mp hsorted
      refine ⟨?_, ih p hsortedParts.2 ?_⟩
      · refine {
          lt := hpData.2.1
          prime := hpData.1
          noPrimeBetween := ?_
        }
        intro q hqPrime hfrontierQ hqp
        have hqCandidate : state.IsCandidatePrime q :=
          state.isCandidatePrime_of_le hqp.le hpData.2.2
        have hqMem : q ∈ p :: ps :=
          (hmem q).mpr ⟨hqPrime, hfrontierQ, hqCandidate⟩
        have hqNe : q ≠ p := Nat.ne_of_lt hqp
        have hqTail : q ∈ ps := (List.mem_cons.mp hqMem).resolve_left hqNe
        exact (not_lt_of_ge hqp.le) (hsortedParts.1 q hqTail)
      · intro q
        constructor
        · intro hq
          have hqAll := (hmem q).mp (by simp [hq])
          exact ⟨hqAll.1, hsortedParts.1 q hq, hqAll.2.2⟩
        · rintro ⟨hqPrime, hpq, hqCandidate⟩
          have hqAll : q ∈ p :: ps :=
            (hmem q).mpr ⟨hqPrime, hpData.2.1.trans hpq, hqCandidate⟩
          exact (List.mem_cons.mp hqAll).resolve_left (Nat.ne_of_gt hpq)

/-- The finite set of all prime labels above the frontier in the candidate
range. The divisor-sum bound is a convenient finite ambient interval. -/
def candidatePrimeFinset (state : ArithmeticTreeState ctx) : Finset Nat :=
  by
    classical
    exact (primesThrough (sigma state.current)).filter fun p =>
      state.frontier < p ∧ state.IsCandidatePrime p

/-- The candidate prime set in increasing order. -/
def candidatePrimeList (state : ArithmeticTreeState ctx) : List Nat :=
  state.candidatePrimeFinset.sort

@[simp]
theorem mem_candidatePrimeFinset (state : ArithmeticTreeState ctx) {p : Nat} :
    p ∈ state.candidatePrimeFinset <->
      p.Prime ∧ state.frontier < p ∧ state.IsCandidatePrime p := by
  classical
  unfold candidatePrimeFinset
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hpThrough, hpRange⟩
    exact ⟨(mem_primesThrough.mp hpThrough).1, hpRange.1, hpRange.2⟩
  · rintro ⟨hpPrime, hpFrontier, hpCandidate⟩
    apply Finset.mem_filter.mpr
    exact ⟨mem_primesThrough.mpr
      ⟨hpPrime, state.candidatePrime_le_sigma hpCandidate⟩,
      hpFrontier, hpCandidate⟩

@[simp]
theorem mem_candidatePrimeList (state : ArithmeticTreeState ctx) {p : Nat} :
    p ∈ state.candidatePrimeList <->
      p.Prime ∧ state.frontier < p ∧ state.IsCandidatePrime p := by
  rw [candidatePrimeList, Finset.mem_sort,
    state.mem_candidatePrimeFinset]

/-- The constructed list is a consecutive prime path from the state's
artificial frontier. -/
theorem candidatePrimeList_consecutive (state : ArithmeticTreeState ctx) :
    IsConsecutivePrimePath state.frontier state.candidatePrimeList := by
  apply state.isConsecutivePrimePath_of_mem_iff state.frontier
    state.candidatePrimeList
  · simpa only [candidatePrimeList] using
      (Finset.sortedLT_sort state.candidatePrimeFinset).pairwise
  · intro p
    exact state.mem_candidatePrimeList

/-- The canonical finite scan used at every candidate node. -/
def completeCandidateScan (state : ArithmeticTreeState ctx) :
    FiniteCandidatePrimeScan state where
  primes := state.candidatePrimeList
  consecutive := state.candidatePrimeList_consecutive
  candidateRange := by
    intro p hp
    exact (state.mem_candidatePrimeList.mp hp).2.2

/-- The canonical scan contains every eligible candidate-range prime. -/
theorem completeCandidateScan_complete (state : ArithmeticTreeState ctx) :
    state.completeCandidateScan.Complete := by
  intro p hpEligible hpCandidate
  exact state.mem_candidatePrimeList.mpr
    ⟨hpEligible.prime, hpEligible.frontier_lt, hpCandidate⟩

end ArithmeticTreeState

end

end LeanProofs.E469.Main
