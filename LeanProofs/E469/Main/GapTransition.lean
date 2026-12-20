-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/GapTransition.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CandidateGap
import LeanProofs.E469.Main.Transition
import Mathlib.Tactic

/-!
# Candidate and forced gap transitions

This module completes the exact arithmetic transition in manuscript Section 2.
It first characterizes semiperfect prime extensions and then identifies every
positive offset of a non-semiperfect child.
-/

namespace LeanProofs.E469.Main

noncomputable section

theorem abundanceExcess_eq_abundanceOffset (n : ℕ) :
    abundanceExcess n = abundanceOffset n := rfl

/-- Zero is a subset sum of every finite set. -/
theorem zero_mem_subsetSum (s : Finset ℕ) : 0 ∈ s.subsetSum := by
  exact Finset.mem_subsetSum_iff.mpr ⟨∅, Finset.empty_subset _, by simp⟩

/-- The sum of all generators is a subset sum. -/
theorem sum_mem_subsetSum (s : Finset ℕ) : (∑ a ∈ s, a) ∈ s.subsetSum := by
  exact Finset.mem_subsetSum_iff.mpr ⟨s, Finset.Subset.rfl, rfl⟩

/-- The full divisor sum is a subset sum of the divisors. -/
theorem sigma_mem_divisorSubsetSum (n : ℕ) :
    sigma n ∈ n.divisors.subsetSum := by
  simpa [sigma_eq_sum_divisors] using sum_mem_subsetSum n.divisors

/-- Subset sums of all divisors are symmetric about the divisor sum. -/
theorem mem_divisorSubsetSum_complement_iff {n x : ℕ} (hx : x ≤ sigma n) :
    x ∈ n.divisors.subsetSum ↔ sigma n - x ∈ n.divisors.subsetSum := by
  simpa [sigma_eq_sum_divisors] using
    (mem_subsetSum_iff_sum_sub_mem (s := n.divisors) (x := x) (by
      simpa [sigma_eq_sum_divisors] using hx))

/-- A prime extension of an abundant number is abundant. -/
theorem abundant_mul_prime {n p : ℕ} (hn : Abundant n) (hp : p.Prime)
    (hcop : n.Coprime p) : Abundant (n * p) := by
  refine ⟨Nat.mul_pos hn.1 hp.pos, ?_⟩
  rw [sigma_mul_prime hp hcop]
  calc
    2 * (n * p) = (2 * n) * p := by ring
    _ < sigma n * p := (Nat.mul_lt_mul_right hp.pos).mpr hn.2
    _ ≤ sigma n * (p + 1) := Nat.mul_le_mul_left (sigma n) (Nat.le_succ p)

/-- Equation (2.1): a coprime prime extension is semiperfect exactly when a
positive old gap has its prime multiple among the old divisor subset sums. -/
theorem semiperfect_mul_prime_iff_exists_candidate_hit {n p : ℕ}
    (hn : Weird n) (hp : p.Prime) (hcop : n.Coprime p) :
    Semiperfect (n * p) ↔
      ∃ t : ℕ, 0 < t ∧
        abundanceExcess n + t ∈ n.properDivisors.subsetSum ∧
        p * t ∈ n.divisors.subsetSum := by
  have hnnd : 2 * n ≤ sigma n := Nat.le_of_lt hn.1.2
  have hchildAbundant := abundant_mul_prime hn.1 hp hcop
  have hA_not : abundanceExcess n ∉ n.properDivisors.subsetSum := by
    intro hA
    exact hn.2 ((semiperfect_iff_abundance_offset_mem hn.1.1 hnnd).mpr hA)
  constructor
  · intro hsemi
    have hmem := hsemi.abundance_offset_mem
    change abundanceExcess (n * p) ∈ (n * p).properDivisors.subsetSum at hmem
    rw [abundanceExcess_mul_prime hp hcop hnnd,
      properDivisorSubsetSums_mul_prime hn.1.1 hp hcop] at hmem
    obtain ⟨x, hx, z, hz, hsum⟩ := Finset.mem_add.mp hmem
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have hxle : x ≤ sigma n := by
      simpa [sigma_eq_sum_divisors] using subsetSum_mem_le_sum hx
    have hygt : abundanceExcess n < y := by
      by_contra hnot
      have hyle : y ≤ abundanceExcess n := Nat.le_of_not_gt hnot
      have hyne : y ≠ abundanceExcess n := by
        intro heq
        exact hA_not (heq ▸ hy)
      have hylt : y < abundanceExcess n := lt_of_le_of_ne hyle hyne
      have hpyl : p * y < p * abundanceExcess n :=
        (Nat.mul_lt_mul_left hp.pos).mpr hylt
      have : x + p * y < sigma n + p * abundanceExcess n :=
        Nat.add_lt_add_of_le_of_lt hxle hpyl
      omega
    let t := y - abundanceExcess n
    have htpos : 0 < t := Nat.sub_pos_of_lt hygt
    have hyt : y = abundanceExcess n + t := by
      dsimp [t]
      omega
    have hbalance : x + p * t = sigma n := by
      rw [hyt, Nat.mul_add] at hsum
      omega
    refine ⟨t, htpos, ?_, ?_⟩
    · simpa [← hyt] using hy
    · have hcomp := (mem_divisorSubsetSum_complement_iff hxle).mp hx
      have hsub : sigma n - x = p * t := by omega
      simpa [hsub] using hcomp
  · rintro ⟨t, htpos, ht, hpt⟩
    have hptle : p * t ≤ sigma n := by
      simpa [sigma_eq_sum_divisors] using subsetSum_mem_le_sum hpt
    have hx : sigma n - p * t ∈ n.divisors.subsetSum :=
      (mem_divisorSubsetSum_complement_iff hptle).mp hpt
    apply (semiperfect_iff_abundance_offset_mem hchildAbundant.1
      (Nat.le_of_lt hchildAbundant.2)).mpr
    change abundanceExcess (n * p) ∈ (n * p).properDivisors.subsetSum
    rw [abundanceExcess_mul_prime hp hcop hnnd,
      properDivisorSubsetSums_mul_prime hn.1.1 hp hcop]
    apply Finset.mem_add.mpr
    refine ⟨sigma n - p * t, hx, p * (abundanceExcess n + t), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨abundanceExcess n + t, ht, rfl⟩
    · rw [Nat.mul_add]
      omega

/-- Set-theoretic form of equation (2.1). -/
theorem semiperfect_mul_prime_iff_candidate_hit {n p : ℕ}
    (hn : Weird n) (hp : p.Prime) (hcop : n.Coprime p) :
    Semiperfect (n * p) ↔
      ∃ t ∈ candidateGaps n, p * t ∈ n.divisors.subsetSum := by
  rw [semiperfect_mul_prime_iff_exists_candidate_hit hn hp hcop]
  constructor
  · rintro ⟨t, htpos, ht, hpt⟩
    exact ⟨t, ⟨htpos, by simpa [abundanceExcess_eq_abundanceOffset] using ht⟩, hpt⟩
  · rintro ⟨t, ⟨htpos, ht⟩, hpt⟩
    exact ⟨t, htpos, by simpa [abundanceExcess_eq_abundanceOffset] using ht, hpt⟩

/-- Every positive child gap is a difference `p * t - x`, and every positive
such difference is a child gap. This is the pointwise content of (2.2). -/
theorem isCandidateGap_mul_prime_iff_exists_difference {n p s : ℕ}
    (hn : Weird n) (hp : p.Prime) (hcop : n.Coprime p) :
    IsCandidateGap (n * p) s ↔
      ∃ t ∈ candidateGaps n, ∃ x ∈ n.divisors.subsetSum,
        x < p * t ∧ s = p * t - x := by
  have hnnd : 2 * n ≤ sigma n := Nat.le_of_lt hn.1.2
  have hA_not : abundanceExcess n ∉ n.properDivisors.subsetSum := by
    intro hA
    exact hn.2 ((semiperfect_iff_abundance_offset_mem hn.1.1 hnnd).mpr hA)
  constructor
  · rintro ⟨hspos, hs⟩
    change abundanceExcess (n * p) + s ∈
      (n * p).properDivisors.subsetSum at hs
    rw [abundanceExcess_mul_prime hp hcop hnnd,
      properDivisorSubsetSums_mul_prime hn.1.1 hp hcop] at hs
    obtain ⟨u, hu, z, hz, hsum⟩ := Finset.mem_add.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have hule : u ≤ sigma n := by
      simpa [sigma_eq_sum_divisors] using subsetSum_mem_le_sum hu
    have hygt : abundanceExcess n < y := by
      by_contra hnot
      have hyle : y ≤ abundanceExcess n := Nat.le_of_not_gt hnot
      have hyne : y ≠ abundanceExcess n := by
        intro heq
        exact hA_not (heq ▸ hy)
      have hylt : y < abundanceExcess n := lt_of_le_of_ne hyle hyne
      have hpyl : p * y < p * abundanceExcess n :=
        (Nat.mul_lt_mul_left hp.pos).mpr hylt
      have : u + p * y < sigma n + p * abundanceExcess n :=
        Nat.add_lt_add_of_le_of_lt hule hpyl
      omega
    let t := y - abundanceExcess n
    have htpos : 0 < t := Nat.sub_pos_of_lt hygt
    have hyt : y = abundanceExcess n + t := by
      dsimp [t]
      omega
    have hbalance : u + p * t = sigma n + s := by
      rw [hyt, Nat.mul_add] at hsum
      omega
    let x := sigma n - u
    have hx : x ∈ n.divisors.subsetSum := by
      dsimp [x]
      exact (mem_divisorSubsetSum_complement_iff hule).mp hu
    have hpx : x + s = p * t := by
      dsimp [x]
      omega
    refine ⟨t, ?_, x, hx, ?_, ?_⟩
    · refine ⟨htpos, ?_⟩
      change abundanceExcess n + t ∈ n.properDivisors.subsetSum
      simpa [← hyt] using hy
    · omega
    · omega
  · rintro ⟨t, ht, x, hx, hxlt, rfl⟩
    have hxle : x ≤ sigma n := by
      simpa [sigma_eq_sum_divisors] using subsetSum_mem_le_sum hx
    have hu : sigma n - x ∈ n.divisors.subsetSum :=
      (mem_divisorSubsetSum_complement_iff hxle).mp hx
    refine ⟨Nat.sub_pos_of_lt hxlt, ?_⟩
    change abundanceExcess (n * p) + (p * t - x) ∈
      (n * p).properDivisors.subsetSum
    rw [abundanceExcess_mul_prime hp hcop hnnd,
      properDivisorSubsetSums_mul_prime hn.1.1 hp hcop]
    apply Finset.mem_add.mpr
    refine ⟨sigma n - x, hu, p * (abundanceExcess n + t), ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨abundanceExcess n + t, by
        simpa [abundanceExcess_eq_abundanceOffset] using ht.2, rfl⟩
    · rw [Nat.mul_add]
      omega

/-- The candidate-gap set of a prime extension is exactly the set of positive
differences appearing in equation (2.2). -/
theorem candidateGaps_mul_prime {n p : ℕ} (hn : Weird n) (hp : p.Prime)
    (hcop : n.Coprime p) :
    candidateGaps (n * p) =
      {s | ∃ t ∈ candidateGaps n, ∃ x ∈ n.divisors.subsetSum,
        x < p * t ∧ s = p * t - x} := by
  ext s
  exact isCandidateGap_mul_prime_iff_exists_difference hn hp hcop

/-- The least child gap is one of the positive differences in (2.2). -/
theorem leastGap_mul_prime_mem_difference {n p : ℕ} (hn : Weird n)
    (hchild : Weird (n * p)) (hp : p.Prime) (hcop : n.Coprime p) :
    ∃ t ∈ candidateGaps n, ∃ x ∈ n.divisors.subsetSum,
      x < p * t ∧ leastGap (n * p) = p * t - x := by
  exact (isCandidateGap_mul_prime_iff_exists_difference hn hp hcop).mp
    (leastGap_mem hchild.candidateGaps_nonempty)

/-- The least child gap is no larger than any positive difference in (2.2). -/
theorem leastGap_mul_prime_le_difference {n p t x : ℕ} (hn : Weird n)
    (hchild : Weird (n * p)) (hp : p.Prime) (hcop : n.Coprime p)
    (ht : t ∈ candidateGaps n) (hx : x ∈ n.divisors.subsetSum)
    (hxlt : x < p * t) :
    leastGap (n * p) ≤ p * t - x := by
  apply leastGap_minimal hchild.candidateGaps_nonempty
  exact (isCandidateGap_mul_prime_iff_exists_difference hn hp hcop).mpr
    ⟨t, ht, x, hx, hxlt, rfl⟩

/-- Equation (2.2), expressed without introducing a partial minimum operator. -/
theorem leastGap_mul_prime_eq_min_differences {n p : ℕ} (hn : Weird n)
    (hchild : Weird (n * p)) (hp : p.Prime) (hcop : n.Coprime p) :
    (∃ t ∈ candidateGaps n, ∃ x ∈ n.divisors.subsetSum,
        x < p * t ∧ leastGap (n * p) = p * t - x) ∧
      ∀ t ∈ candidateGaps n, ∀ x ∈ n.divisors.subsetSum,
        x < p * t → leastGap (n * p) ≤ p * t - x := by
  refine ⟨leastGap_mul_prime_mem_difference hn hchild hp hcop, ?_⟩
  intro t ht x hx hxlt
  exact leastGap_mul_prime_le_difference hn hchild hp hcop ht hx hxlt

/-- The rational condition `tau(n) < p` is exactly the integral forced-mode
condition `sigma(n) < p * g(n)`. -/
theorem tau_lt_prime_iff_sigma_lt_mul_leastGap {n p : ℕ} (hn : Weird n) :
    tau n < (p : ℚ) ↔ sigma n < p * leastGap n := by
  have hgposQ : (0 : ℚ) < (leastGap n : ℚ) := by
    exact_mod_cast hn.leastGap_pos
  rw [tau, div_lt_iff₀ hgposQ]
  exact_mod_cast Iff.rfl

/-- The rational condition `p ≤ tau(n)` is exactly the integral candidate-mode
condition `p * g(n) ≤ sigma(n)`. -/
theorem prime_le_tau_iff_mul_le_sigma {n p : ℕ} (hn : Weird n) :
    (p : ℚ) ≤ tau n ↔ p * leastGap n ≤ sigma n := by
  have hgposQ : (0 : ℚ) < (leastGap n : ℚ) := by
    exact_mod_cast hn.leastGap_pos
  rw [tau, le_div_iff₀ hgposQ]
  exact_mod_cast Iff.rfl

/-- A prime in forced mode produces another weird number. -/
theorem weird_mul_prime_of_sigma_lt_mul_leastGap {n p : ℕ} (hn : Weird n)
    (hp : p.Prime) (hcop : n.Coprime p)
    (hforced : sigma n < p * leastGap n) : Weird (n * p) := by
  refine ⟨abundant_mul_prime hn.1 hp hcop, ?_⟩
  intro hsemi
  obtain ⟨t, ht, hpt⟩ :=
    (semiperfect_mul_prime_iff_candidate_hit hn hp hcop).mp hsemi
  have hgle : leastGap n ≤ t :=
    leastGap_minimal hn.candidateGaps_nonempty ht
  have hmulle : p * leastGap n ≤ p * t := Nat.mul_le_mul_left p hgle
  have hptle : p * t ≤ sigma n := by
    simpa [sigma_eq_sum_divisors] using subsetSum_mem_le_sum hpt
  omega

/-- Forced mode in the manuscript's rational notation. -/
theorem weird_mul_prime_of_tau_lt_prime {n p : ℕ} (hn : Weird n)
    (hp : p.Prime) (hcop : n.Coprime p) (hforced : tau n < (p : ℚ)) :
    Weird (n * p) :=
  weird_mul_prime_of_sigma_lt_mul_leastGap hn hp hcop
    ((tau_lt_prime_iff_sigma_lt_mul_leastGap hn).mp hforced)

/-- The natural-number part of equation (2.3). -/
theorem leastGap_mul_prime_forced {n p : ℕ} (hn : Weird n)
    (hp : p.Prime) (hcop : n.Coprime p)
    (hforced : sigma n < p * leastGap n) :
    leastGap (n * p) = p * leastGap n - sigma n := by
  have hchild := weird_mul_prime_of_sigma_lt_mul_leastGap hn hp hcop hforced
  apply Nat.le_antisymm
  · apply leastGap_mul_prime_le_difference hn hchild hp hcop
      (leastGap_mem hn.candidateGaps_nonempty) (sigma_mem_divisorSubsetSum n)
      hforced
  · obtain ⟨t, ht, x, hx, hxlt, heq⟩ :=
      leastGap_mul_prime_mem_difference hn hchild hp hcop
    have hgle : leastGap n ≤ t :=
      leastGap_minimal hn.candidateGaps_nonempty ht
    have hmulle : p * leastGap n ≤ p * t := Nat.mul_le_mul_left p hgle
    have hxle : x ≤ sigma n := by
      simpa [sigma_eq_sum_divisors] using subsetSum_mem_le_sum hx
    rw [heq]
    omega

/-- The forced child threshold written directly with natural numerator and
denominator. -/
theorem tau_mul_prime_forced_direct {n p : ℕ} (hn : Weird n)
    (hp : p.Prime) (hcop : n.Coprime p)
    (hforced : sigma n < p * leastGap n) :
    tau (n * p) =
      ((sigma n * (p + 1) : ℕ) : ℚ) /
        ((p * leastGap n - sigma n : ℕ) : ℚ) := by
  rw [tau, leastGap_mul_prime_forced hn hp hcop hforced,
    sigma_mul_prime hp hcop]

/-- The rational threshold identity in equation (2.3). -/
theorem tau_mul_prime_forced {n p : ℕ} (hn : Weird n)
    (hp : p.Prime) (hcop : n.Coprime p)
    (hforced : sigma n < p * leastGap n) :
    tau (n * p) = tau n * (p + 1 : ℚ) / ((p : ℚ) - tau n) := by
  unfold tau
  rw [leastGap_mul_prime_forced hn hp hcop hforced,
    sigma_mul_prime hp hcop]
  have hgpos : 0 < leastGap n := hn.leastGap_pos
  have hgQ : (leastGap n : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hsuble : sigma n ≤ p * leastGap n := Nat.le_of_lt hforced
  rw [Nat.cast_sub hsuble, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

/-- The natural-number gap bound in equation (2.4). -/
theorem leastGap_mul_prime_le_prime_mul {n p : ℕ} (hn : Weird n)
    (hchild : Weird (n * p)) (hp : p.Prime) (hcop : n.Coprime p) :
    leastGap (n * p) ≤ p * leastGap n := by
  apply leastGap_mul_prime_le_difference hn hchild hp hcop
      (leastGap_mem hn.candidateGaps_nonempty) (zero_mem_subsetSum n.divisors)
  exact Nat.mul_pos hp.pos hn.leastGap_pos

/-- The rational lower bound in equation (2.4). It only needs the child to be
weird; the candidate-mode inequality is used in the following strict bound. -/
theorem tau_mul_prime_candidate_lower {n p : ℕ} (hn : Weird n)
    (hchild : Weird (n * p)) (hp : p.Prime) (hcop : n.Coprime p) :
    tau n * (1 + 1 / (p : ℚ)) ≤ tau (n * p) := by
  have hgap := leastGap_mul_prime_le_prime_mul hn hchild hp hcop
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hgQ : (0 : ℚ) < (leastGap n : ℚ) := by
    exact_mod_cast hn.leastGap_pos
  have hchildgQ : (0 : ℚ) < (leastGap (n * p) : ℚ) := by
    exact_mod_cast hchild.leastGap_pos
  have hgapQ : (leastGap (n * p) : ℚ) ≤
      (p : ℚ) * leastGap n := by
    exact_mod_cast hgap
  have hnumQ : (0 : ℚ) ≤ (sigma n : ℚ) * ((p : ℚ) + 1) := by
    positivity
  have hdiv :
      (sigma n : ℚ) * ((p : ℚ) + 1) /
          ((p : ℚ) * leastGap n) ≤
        (sigma n : ℚ) * ((p : ℚ) + 1) /
          (leastGap (n * p) : ℚ) := by
    rw [div_le_div_iff₀ (mul_pos hpQ hgQ) hchildgQ]
    exact mul_le_mul_of_nonneg_left hgapQ hnumQ
  calc
    tau n * (1 + 1 / (p : ℚ)) =
        (sigma n : ℚ) * ((p : ℚ) + 1) /
          ((p : ℚ) * leastGap n) := by
            rw [tau]
            field_simp
    _ ≤ (sigma n : ℚ) * ((p : ℚ) + 1) /
          (leastGap (n * p) : ℚ) := hdiv
    _ = tau (n * p) := by
      rw [tau, sigma_mul_prime hp hcop]
      push_cast
      ring

/-- The strict final inequality in equation (2.4). -/
theorem prime_lt_tau_mul_prime_of_candidate {n p : ℕ} (hn : Weird n)
    (hchild : Weird (n * p)) (hp : p.Prime) (hcop : n.Coprime p)
    (hcandidate : p * leastGap n ≤ sigma n) :
    (p : ℚ) < tau (n * p) := by
  have hple : (p : ℚ) ≤ tau n :=
    (prime_le_tau_iff_mul_le_sigma hn).mpr hcandidate
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have htaupos : (0 : ℚ) < tau n := lt_trans (by norm_num) hn.tau_gt_two
  have hfactor : tau n < tau n * (1 + 1 / (p : ℚ)) := by
    have hinv : (0 : ℚ) < 1 / (p : ℚ) := one_div_pos.mpr hpQ
    nlinarith
  calc
    (p : ℚ) ≤ tau n := hple
    _ < tau n * (1 + 1 / (p : ℚ)) := hfactor
    _ ≤ tau (n * p) := tau_mul_prime_candidate_lower hn hchild hp hcop

end

end LeanProofs.E469.Main
