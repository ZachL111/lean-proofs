import LeanProofs.OCP.Erdos470IStructure.Seed1155Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `1155`: kernel table, rows 6 to 11

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table1155_6 : pairTable 1155 seedDs1155 2304 seedPp1155_6 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_7 : pairTable 1155 seedDs1155 2304 seedPp1155_7 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_8 : pairTable 1155 seedDs1155 2304 seedPp1155_8 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_9 : pairTable 1155 seedDs1155 2304 seedPp1155_9 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_10 : pairTable 1155 seedDs1155 2304 seedPp1155_10 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_11 : pairTable 1155 seedDs1155 2304 seedPp1155_11 seedPq1155 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
