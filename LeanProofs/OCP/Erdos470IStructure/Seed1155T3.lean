import LeanProofs.OCP.Erdos470IStructure.Seed1155Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `1155`: kernel table, rows 18 to 23

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table1155_18 : pairTable 1155 seedDs1155 2304 seedPp1155_18 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_19 : pairTable 1155 seedDs1155 2304 seedPp1155_19 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_20 : pairTable 1155 seedDs1155 2304 seedPp1155_20 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_21 : pairTable 1155 seedDs1155 2304 seedPp1155_21 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_22 : pairTable 1155 seedDs1155 2304 seedPp1155_22 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_23 : pairTable 1155 seedDs1155 2304 seedPp1155_23 seedPq1155 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
