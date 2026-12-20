import LeanProofs.E469.Main.Statements
import LeanProofs.E469.Main.Sanity
import LeanProofs.E469.Main.ProblemStatement

/-! Proof of `Lemma_2_1` (the coprime-prime transition lemma) from the ported formalization's
`GapTransition.lean` (ZachL111/erdos469-preprint at commit 7cbf74e). The bridge lemmas identify the statement's
`Nat.Weird`, `paperC`, `paperG`, `paperTau` with the formalization's `Weird`, `candidateGaps`, `leastGap`, `tau`. -/

namespace LeanProofs.E469.Main

/-- Mathlib's `Nat.Weird` is the formalization's `Weird`. -/
theorem natWeird_iff_weird (n : ℕ) : n.Weird ↔ Weird n := by
  have hsig : sigma n = ∑ d ∈ n.properDivisors, d + n := by
    rw [sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hsemi : n.Pseudoperfect ↔ Semiperfect n :=
    (isSemiperfect_iff_pseudoperfect n).symm.trans (problemSemiperfect_iff_semiperfect n)
  have hab : n.Abundant ↔ Abundant n := by
    unfold Nat.Abundant Abundant
    constructor
    · intro h
      have h0 : 0 < n := Nat.Abundant.pos h
      exact ⟨h0, by omega⟩
    · rintro ⟨_, h⟩
      omega
  unfold Nat.Weird Weird
  rw [hab, hsemi]

/-- For nondeficient `n`, the paper's `C_n` is the formalization's `candidateGaps n`. -/
theorem paperC_eq_candidateGaps {n : ℕ} (hn : 2 * n ≤ sigma n) : paperC n = candidateGaps n := by
  ext t
  simp only [paperC, candidateGaps, IsCandidateGap, paperY, paperA, abundanceOffset]
  have hs : (ArithmeticFunction.sigma 1 n : ℤ) = (sigma n : ℤ) := rfl
  constructor
  · rintro ⟨ht, y, hy, hyeq⟩
    refine ⟨ht, ?_⟩
    have : y = sigma n - 2 * n + t := by omega
    rwa [← this]
  · rintro ⟨ht, hmem⟩
    exact ⟨ht, _, hmem, by push_cast [Nat.cast_sub hn]; rw [hs]⟩

/-- For nondeficient `n`, `g(n)` is the formalization's `leastGap n`. -/
theorem paperG_eq_leastGap {n : ℕ} (hn : 2 * n ≤ sigma n) : paperG n = leastGap n := by
  unfold paperG
  rw [paperC_eq_candidateGaps hn]
  by_cases h : (candidateGaps n).Nonempty
  · exact le_antisymm (Nat.sInf_le (leastGap_mem h)) (leastGap_minimal h (Nat.sInf_mem h))
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
    unfold leastGap
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

/-- For nondeficient `n`, `τ(n)` is the formalization's `tau n`. -/
theorem paperTau_eq_tau {n : ℕ} (hn : 2 * n ≤ sigma n) : paperTau n = tau n := by
  unfold paperTau tau
  rw [paperG_eq_leastGap hn]
  rfl

/-- Lemma 2.1 of the paper. -/
theorem lemma_2_1 : Lemma_2_1 := by
  intro n p hnW hp hpn
  have hn : Weird n := (natWeird_iff_weird n).mp hnW
  have hcop : n.Coprime p := hpn.symm
  have hnd : 2 * n ≤ sigma n := hn.1.2.le
  have hC := paperC_eq_candidateGaps hnd
  have hG := paperG_eq_leastGap hnd
  have hT := paperTau_eq_tau hnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- part 1
    rw [show IsSemiperfect (n * p) ↔ Semiperfect (n * p) from problemSemiperfect_iff_semiperfect _,
      semiperfect_mul_prime_iff_candidate_hit hn hp hcop, hC]
    rfl
  · -- part 2
    intro hchildW
    have hchild : Weird (n * p) := (natWeird_iff_weird _).mp hchildW
    rw [paperG_eq_leastGap hchild.1.2.le, hC]
    obtain ⟨⟨t, ht, x, hx, hxlt, heq⟩, hle⟩ :=
      leastGap_mul_prime_eq_min_differences hn hchild hp hcop
    refine ⟨⟨t, ht, x, hx, hxlt, heq⟩, ?_⟩
    rintro s ⟨t', ht', x', hx', hxlt', rfl⟩
    exact hle t' ht' x' hx' hxlt'
  · -- part 3
    intro hforcedQ
    rw [hT] at hforcedQ
    have hforced : sigma n < p * leastGap n := (tau_lt_prime_iff_sigma_lt_mul_leastGap hn).mp hforcedQ
    have hchild : Weird (n * p) := weird_mul_prime_of_tau_lt_prime hn hp hcop hforcedQ
    have hchildnd : 2 * (n * p) ≤ sigma (n * p) := hchild.1.2.le
    refine ⟨(natWeird_iff_weird _).mpr hchild, ?_, ?_⟩
    · rw [paperG_eq_leastGap hchildnd, hG, leastGap_mul_prime_forced hn hp hcop hforced,
        Nat.cast_sub hforced.le]
      push_cast
      rfl
    · rw [paperTau_eq_tau hchildnd, hT, tau_mul_prime_forced hn hp hcop hforced]
  · -- part 4
    intro hcandQ hchildW
    have hchild : Weird (n * p) := (natWeird_iff_weird _).mp hchildW
    have hchildnd : 2 * (n * p) ≤ sigma (n * p) := hchild.1.2.le
    rw [paperG_eq_leastGap hchildnd, hG, paperTau_eq_tau hchildnd, hT]
    rw [hT] at hcandQ
    refine ⟨leastGap_mul_prime_le_prime_mul hn hchild hp hcop,
      tau_mul_prime_candidate_lower hn hchild hp hcop, ?_⟩
    have h2 := hn.tau_gt_two
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have hdiv : 0 < tau n / p := div_pos (by linarith) hp0
    rw [mul_add, mul_one, mul_one_div]
    linarith

end LeanProofs.E469.Main
