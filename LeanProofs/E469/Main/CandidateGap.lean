-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CandidateGap.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.SubsetSums

/-!
# Candidate gaps

This module formalizes the state introduced in equations (1.2) and (1.3) of
the manuscript. For a nondeficient integer `n`, a candidate gap is a positive
integer `t` for which the abundance offset plus `t` is a subset sum of the
proper divisors. The least gap is defined by well-ordering, with value zero
only when the candidate set is empty.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The natural-number abundance offset `sigma n - 2 * n`. -/
def abundanceOffset (n : ℕ) : ℕ := sigma n - 2 * n

/-- A positive offset from the abundance offset that is a proper-divisor
subset sum. This is membership in the manuscript's set `C_n`. -/
def IsCandidateGap (n t : ℕ) : Prop :=
  0 < t ∧ abundanceOffset n + t ∈ n.properDivisors.subsetSum

/-- The set `C_n` of positive candidate gaps. -/
def candidateGaps (n : ℕ) : Set ℕ := {t | IsCandidateGap n t}

/-- The sum of all proper divisors is itself a proper-divisor subset sum. -/
theorem sum_properDivisors_mem_subsetSum (n : ℕ) :
    (∑ d ∈ n.properDivisors, d) ∈ n.properDivisors.subsetSum := by
  exact Finset.mem_subsetSum_iff.mpr
    ⟨n.properDivisors, Finset.Subset.rfl, rfl⟩

/-- For a nondeficient integer, `n` itself is a candidate gap. -/
theorem self_mem_candidateGaps {n : ℕ} (hnd : Nondeficient n) :
    n ∈ candidateGaps n := by
  have hbound : 2 * n ≤ sigma n := hnd.2
  refine ⟨hnd.1, ?_⟩
  have hoffset : abundanceOffset n + n = sigma n - n := by
    simp only [abundanceOffset]
    omega
  rw [hoffset, ← sum_properDivisors_eq_sigma_sub]
  exact sum_properDivisors_mem_subsetSum n

/-- The candidate-gap set of a nondeficient integer is nonempty. -/
theorem candidateGaps_nonempty_of_nondeficient {n : ℕ}
    (hnd : Nondeficient n) :
    (candidateGaps n).Nonempty :=
  ⟨n, self_mem_candidateGaps hnd⟩

/-- The least candidate gap. The fallback value zero applies only outside the
nonempty state on which the manuscript uses this definition. -/
def leastGap (n : ℕ) : ℕ := by
  classical
  exact if h : (candidateGaps n).Nonempty then Nat.find h else 0

/-- The least gap belongs to the candidate-gap set whenever that set is
nonempty. -/
theorem leastGap_mem {n : ℕ} (h : (candidateGaps n).Nonempty) :
    leastGap n ∈ candidateGaps n := by
  classical
  rw [leastGap, dif_pos h]
  exact Nat.find_spec h

/-- The least gap is no larger than any candidate gap. -/
theorem leastGap_minimal {n t : ℕ} (h : (candidateGaps n).Nonempty)
    (ht : t ∈ candidateGaps n) :
    leastGap n ≤ t := by
  classical
  rw [leastGap, dif_pos h]
  exact Nat.find_min' h ht

/-- The least gap is positive whenever the candidate-gap set is nonempty. -/
theorem leastGap_pos {n : ℕ} (h : (candidateGaps n).Nonempty) :
    0 < leastGap n :=
  (leastGap_mem h).1

/-- Every candidate gap of a nondeficient integer is at most `n`. -/
theorem candidateGap_le_self {n t : ℕ} (hnd : Nondeficient n)
    (ht : t ∈ candidateGaps n) :
    t ≤ n := by
  change IsCandidateGap n t at ht
  have hsum := subsetSum_mem_le_sum ht.2
  rw [sum_properDivisors_eq_sigma_sub] at hsum
  simp only [abundanceOffset] at hsum
  simp only [IsCandidateGap, abundanceOffset] at ht
  have hbound : 2 * n ≤ sigma n := hnd.2
  omega

/-- The least candidate gap of a nondeficient integer is at most `n`. -/
theorem leastGap_le_self {n : ℕ} (hnd : Nondeficient n) :
    leastGap n ≤ n :=
  leastGap_minimal (candidateGaps_nonempty_of_nondeficient hnd)
    (self_mem_candidateGaps hnd)

/-- A positive nondeficient non-semiperfect integer is abundant. -/
theorem abundant_of_nondeficient_not_semiperfect {n : ℕ}
    (hnd : Nondeficient n) (hnot : ¬Semiperfect n) :
    Abundant n := by
  refine ⟨hnd.1, ?_⟩
  by_contra hlt
  have heq : sigma n = 2 * n :=
    Nat.le_antisymm (Nat.le_of_not_gt hlt) hnd.2
  apply hnot
  refine ⟨hnd.1, ?_⟩
  apply Finset.mem_subsetSum_iff.mpr
  refine ⟨n.properDivisors, Finset.Subset.rfl, ?_⟩
  rw [sum_properDivisors_eq_sigma_sub, heq]
  omega

/-- The exact rational threshold `tau(n) = sigma(n) / g(n)`. -/
def tau (n : ℕ) : ℚ := (sigma n : ℚ) / (leastGap n : ℚ)

/-- Equation (1.3): the rational threshold of a nondeficient
non-semiperfect integer is strictly greater than two. -/
theorem tau_gt_two {n : ℕ} (hnd : Nondeficient n)
    (hnot : ¬Semiperfect n) :
    2 < tau n := by
  have hnonempty := candidateGaps_nonempty_of_nondeficient hnd
  have hgpos := leastGap_pos hnonempty
  have hgle := leastGap_le_self hnd
  have habundant := (abundant_of_nondeficient_not_semiperfect hnd hnot).2
  have hgap : 2 * leastGap n < sigma n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 hgle) habundant
  have hgposQ : (0 : ℚ) < (leastGap n : ℚ) := by
    exact_mod_cast hgpos
  rw [tau, lt_div_iff₀ hgposQ]
  exact_mod_cast hgap

/-- A weird integer has a nonempty candidate-gap set. -/
theorem Weird.candidateGaps_nonempty {n : ℕ} (h : Weird n) :
    (candidateGaps n).Nonempty :=
  candidateGaps_nonempty_of_nondeficient ⟨h.1.1, h.1.2.le⟩

/-- The least gap of a weird integer is positive. -/
theorem Weird.leastGap_pos {n : ℕ} (h : Weird n) :
    0 < leastGap n :=
  LeanProofs.E469.Main.leastGap_pos h.candidateGaps_nonempty

/-- The least gap of a weird integer is at most the integer itself. -/
theorem Weird.leastGap_le_self {n : ℕ} (h : Weird n) :
    leastGap n ≤ n :=
  LeanProofs.E469.Main.leastGap_le_self ⟨h.1.1, h.1.2.le⟩

/-- The rational threshold of a weird integer is strictly greater than two. -/
theorem Weird.tau_gt_two {n : ℕ} (h : Weird n) :
    2 < tau n :=
  LeanProofs.E469.Main.tau_gt_two ⟨h.1.1, h.1.2.le⟩ h.2

end

end LeanProofs.E469.Main
