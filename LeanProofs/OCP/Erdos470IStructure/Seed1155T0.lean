import LeanProofs.OCP.Erdos470IStructure.Seed1155Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `1155`: kernel table, rows 0 to 5

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table1155_0 : pairTable 1155 seedDs1155 2304 seedPp1155_0 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_1 : pairTable 1155 seedDs1155 2304 seedPp1155_1 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_2 : pairTable 1155 seedDs1155 2304 seedPp1155_2 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_3 : pairTable 1155 seedDs1155 2304 seedPp1155_3 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_4 : pairTable 1155 seedDs1155 2304 seedPp1155_4 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_5 : pairTable 1155 seedDs1155 2304 seedPp1155_5 seedPq1155 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
