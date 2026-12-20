import LeanProofs.OCP.Erdos470IStructure.Seed1155Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `1155`: kernel table, rows 12 to 17

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table1155_12 : pairTable 1155 seedDs1155 2304 seedPp1155_12 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_13 : pairTable 1155 seedDs1155 2304 seedPp1155_13 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_14 : pairTable 1155 seedDs1155 2304 seedPp1155_14 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_15 : pairTable 1155 seedDs1155 2304 seedPp1155_15 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_16 : pairTable 1155 seedDs1155 2304 seedPp1155_16 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_17 : pairTable 1155 seedDs1155 2304 seedPp1155_17 seedPq1155 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
