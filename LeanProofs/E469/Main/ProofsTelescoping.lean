import LeanProofs.E469.Main.Statements
import LeanProofs.E469.Main.PrimeFunctions

/-! Proof of `Lemma_4_1` (exact telescoping) from the ported formalization's `PrimeFunctions.lean`
(ZachL111/erdos469-preprint at commit 7cbf74e), whose one-edge identity `finitePrimeEdgeCost_eq_potential_sub`
is the step `(4.5)` of the paper's proof. The paper states the lemma for real `P ≥ 3/2` and `X > P`; the
formalization works at natural frontiers, and the real functions here agree with it at `⌊x⌋₊`. -/

namespace LeanProofs.E469.Main

open Finset

/-- The primes `q ≤ x` (with `x ≥ 0` real) are the primes `q ≤ ⌊x⌋₊`. -/
theorem filter_prime_le_real {x : ℝ} (hx : 0 ≤ x) :
    (range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) ≤ x) = primesThrough ⌊x⌋₊ := by
  ext q
  simp only [mem_filter, mem_range, mem_primesThrough]
  constructor
  · rintro ⟨_, hq, hqx⟩
    exact ⟨hq, (Nat.le_floor_iff hx).mpr hqx⟩
  · rintro ⟨hq, hqx⟩
    exact ⟨by omega, hq, (Nat.le_floor_iff hx).mp hqx⟩

theorem paperPrimeC_eq {x : ℝ} (hx : 0 ≤ x) : paperPrimeC x = finitePrimeC ⌊x⌋₊ := by
  unfold paperPrimeC finitePrimeC finitePrimeFactor
  rw [filter_prime_le_real hx]

theorem paperPrimeS_eq {x : ℝ} (hx : 0 ≤ x) : paperPrimeS x = finitePrimeS ⌊x⌋₊ := by
  unfold paperPrimeS finitePrimeS finitePrimeLogTerm
  rw [filter_prime_le_real hx]

/-- With no prime at `s + 1`, the prime set does not change. -/
theorem primesThrough_succ_of_not_prime {s : ℕ} (h : ¬(s + 1).Prime) :
    primesThrough (s + 1) = primesThrough s := by
  ext q
  simp only [mem_primesThrough]
  constructor
  · rintro ⟨hq, hqs⟩
    refine ⟨hq, ?_⟩
    rcases Nat.lt_or_ge q (s + 1) with hlt | hge
    · omega
    · exact absurd (show q = s + 1 by omega ▸ hq) h
  · rintro ⟨hq, hqs⟩
    exact ⟨hq, by omega⟩

/-- Telescoping at natural frontiers `r ≤ s`, by induction on `s` from the formalization's one-edge identity. -/
theorem sum_edgeCost_Ioc (L K : ℝ) {r s : ℕ} (hrs : r ≤ s) :
    ∑ p ∈ (Ioc r s).filter Nat.Prime, finitePrimeEdgeCost L K p =
      finitePrimeC r * (L + finitePrimeR K r) - finitePrimeC s * (L + finitePrimeR K s) := by
  induction s, hrs using Nat.le_induction with
  | base => simp
  | succ s hrs ih =>
      rw [sum_filter, sum_Ioc_succ_top hrs, ← sum_filter, ih]
      by_cases hp : (s + 1).Prime
      · have hnext : IsNextPrime s (s + 1) :=
          ⟨Nat.lt_succ_self s, hp, fun q _ h1 h2 => by omega⟩
        rw [if_pos hp, finitePrimeEdgeCost_eq_potential_sub L K hnext,
          finiteCandidateFrontier_potential, finiteCandidateFrontier_potential]
        ring
      · have hC : finitePrimeC (s + 1) = finitePrimeC s := by
          unfold finitePrimeC; rw [primesThrough_succ_of_not_prime hp]
        have hR : finitePrimeR K (s + 1) = finitePrimeR K s := by
          unfold finitePrimeR finitePrimeS; rw [primesThrough_succ_of_not_prime hp]
        rw [if_neg hp, hC, hR]
        ring

/-- Lemma 4.1 of the paper. -/
theorem lemma_4_1 : Lemma_4_1 := by
  intro K Sig P X hSig hP hPX
  have hP0 : 0 ≤ P := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hrs : ⌊P⌋₊ ≤ ⌊X⌋₊ := Nat.floor_le_floor hPX.le
  have hset : (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ P < (p : ℝ) ∧ (p : ℝ) ≤ X) =
      (Ioc ⌊P⌋₊ ⌊X⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Ioc]
    rw [← Nat.floor_lt hP0, ← Nat.le_floor_iff hX0]
    constructor
    · rintro ⟨_, hp, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨by omega, hp, h1, h2⟩
  have hterm : ∀ p ∈ (Ioc ⌊P⌋₊ ⌊X⌋₊).filter Nat.Prime,
      paperV K (Sig * ((p : ℝ) + 1)) p / p = finitePrimeEdgeCost (Real.log Sig) K p := by
    intro p _
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    unfold paperV paperR finitePrimeEdgeCost finitePrimeR
    rw [paperPrimeC_eq (Nat.cast_nonneg p), paperPrimeS_eq (Nat.cast_nonneg p), Nat.floor_natCast,
      Real.log_mul hSig.ne' hp1.ne']
    ring
  rw [hset, sum_congr rfl hterm, sum_edgeCost_Ioc _ _ hrs]
  unfold paperV paperR finitePrimeR
  rw [paperPrimeC_eq hP0, paperPrimeC_eq hX0, paperPrimeS_eq hP0, paperPrimeS_eq hX0]

end LeanProofs.E469.Main
