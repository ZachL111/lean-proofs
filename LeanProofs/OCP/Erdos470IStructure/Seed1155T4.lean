import LeanProofs.OCP.Erdos470IStructure.Seed1155Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `1155`: kernel table, rows 24 to 29

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table1155_24 : pairTable 1155 seedDs1155 2304 seedPp1155_24 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_25 : pairTable 1155 seedDs1155 2304 seedPp1155_25 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_26 : pairTable 1155 seedDs1155 2304 seedPp1155_26 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_27 : pairTable 1155 seedDs1155 2304 seedPp1155_27 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_28 : pairTable 1155 seedDs1155 2304 seedPp1155_28 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_29 : pairTable 1155 seedDs1155 2304 seedPp1155_29 seedPq1155 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
