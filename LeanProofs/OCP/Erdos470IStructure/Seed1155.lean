import LeanProofs.OCP.Erdos470IStructure.Seed1155T0
import LeanProofs.OCP.Erdos470IStructure.Seed1155T1
import LeanProofs.OCP.Erdos470IStructure.Seed1155T2
import LeanProofs.OCP.Erdos470IStructure.Seed1155T3
import LeanProofs.OCP.Erdos470IStructure.Seed1155T4
import LeanProofs.OCP.Erdos470IStructure.Seed1155T5
import LeanProofs.OCP.Erdos470IStructure.Seed1155T6
import LeanProofs.OCP.Erdos470IStructure.SeedElig

/-!
# Lemma 3 of `erdos470-i/structure` for the base `h = 1155`

No pair with `p ≥ 1537` or `q ≥ 1732` is eligible (`seed_not_eligible`, one evaluation of the eligibility
product each); every prime pair `1151 ≤ p < q` below these bounds passes `pairOK` (the kernel tables); so
`seed_of_pairOK` gives the interval at `48·1155` and `G ≤ 6` for `1155 p^a q^b`.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

theorem seed_table1155 : pairTable 1155 seedDs1155 2304 seedPp1155 seedPq1155 = true := by
  unfold seedPp1155
  exact pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (pairTable_append (seed_table1155_0) seed_table1155_1) seed_table1155_2) seed_table1155_3) seed_table1155_4) seed_table1155_5) seed_table1155_6) seed_table1155_7) seed_table1155_8) seed_table1155_9) seed_table1155_10) seed_table1155_11) seed_table1155_12) seed_table1155_13) seed_table1155_14) seed_table1155_15) seed_table1155_16) seed_table1155_17) seed_table1155_18) seed_table1155_19) seed_table1155_20) seed_table1155_21) seed_table1155_22) seed_table1155_23) seed_table1155_24) seed_table1155_25) seed_table1155_26) seed_table1155_27) seed_table1155_28) seed_table1155_29) seed_table1155_30) seed_table1155_31) seed_table1155_32) seed_table1155_33) seed_table1155_34) seed_table1155_35) seed_table1155_36) seed_table1155_37) seed_table1155_38) seed_table1155_39

/-- Lemma 3 for the base `1155`: every eligible pair of primes `1151 ≤ p < q` (with `4` new primes allowed). -/
theorem seed_lemma3_1155 : ∀ p q : ℕ, p.Prime → q.Prime → 1151 ≤ p → p < q → Eligible 1155 4 p q →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      HasIntervalAt (48 * 1155) (1155 * p ^ a * q ^ b) ∧ gapP (1155 * p ^ a * q ^ b) ≤ 6 := by
  intro p q hp hq hp0 hpq hel
  have hq' : q < 1732 := by
    by_contra hc
    exact seed_not_eligible (X := 1151) (Y := 1732) (by norm_num) (by norm_num) hp0 (by omega) (by norm_num)
      (by norm_num [Finset.prod_range_succ]) hel
  have hp' : p < 1537 := by
    by_contra hc
    exact seed_not_eligible (X := 1537) (Y := 1538) (by norm_num) (by norm_num) (by omega) (by omega)
      (by norm_num) (by norm_num [Finset.prod_range_succ]) hel
  have hpP := mem_of_primesComplete seed_Pp1155_complete hp hp0 (by omega)
  have hqP := mem_of_primesComplete seed_Pq1155_complete hq (by omega) (by omega)
  exact seed_of_pairOK (by norm_num) seed_ds1155 seed_ds1155_nodup seed_properSum1155 seed_holes1155_card seed_D1155
    seed_small1155 seed_gap1155 seed_ds1155_sum hp hq (by omega) (pairOK_of_table seed_table1155 hpP hqP hpq)

end LeanProofs.OCP.Erdos470IStructure
