import LeanProofs.OCP.Erdos470IStructure.Seed315T0
import LeanProofs.OCP.Erdos470IStructure.Seed315T1
import LeanProofs.OCP.Erdos470IStructure.Seed315T2
import LeanProofs.OCP.Erdos470IStructure.SeedElig

/-!
# Lemma 3 of `erdos470-i/structure` for the base `h = 315`

No pair with `p ≥ 520` or `q ≥ 628` is eligible (`seed_not_eligible`, one evaluation of the eligibility
product each); every prime pair `311 ≤ p < q` below these bounds passes `pairOK` (the kernel tables); so
`seed_of_pairOK` gives the interval at `48·315` and `G ≤ 6` for `315 p^a q^b`.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

theorem seed_table315 : pairTable 315 seedDs315 624 seedPp315 seedPq315 = true := by
  unfold seedPp315
  exact pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (seed_table315_0) seed_table315_1) seed_table315_2) seed_table315_3) seed_table315_4) seed_table315_5) seed_table315_6) seed_table315_7) seed_table315_8) seed_table315_9) seed_table315_10) seed_table315_11) seed_table315_12

/-- Lemma 3 for the base `315`: every eligible pair of primes `311 ≤ p < q` (with `5` new primes allowed). -/
theorem seed_lemma3_315 : ∀ p q : ℕ, p.Prime → q.Prime → 311 ≤ p → p < q → Eligible 315 5 p q →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      HasIntervalAt (48 * 315) (315 * p ^ a * q ^ b) ∧ gapP (315 * p ^ a * q ^ b) ≤ 6 := by
  intro p q hp hq hp0 hpq hel
  have hq' : q < 628 := by
    by_contra hc
    exact seed_not_eligible (X := 311) (Y := 628) (by norm_num) (by norm_num) hp0 (by omega) (by norm_num)
      (by norm_num [Finset.prod_range_succ]) hel
  have hp' : p < 520 := by
    by_contra hc
    exact seed_not_eligible (X := 520) (Y := 521) (by norm_num) (by norm_num) (by omega) (by omega)
      (by norm_num) (by norm_num [Finset.prod_range_succ]) hel
  have hpP := mem_of_primesComplete seed_Pp315_complete hp hp0 (by omega)
  have hqP := mem_of_primesComplete seed_Pq315_complete hq (by omega) (by omega)
  exact seed_of_pairOK (by norm_num) seed_ds315 seed_ds315_nodup seed_properSum315 seed_holes315_card seed_D315
    seed_small315 seed_gap315 seed_ds315_sum hp hq (by omega) (pairOK_of_table seed_table315 hpP hqP hpq)

end LeanProofs.OCP.Erdos470IStructure
