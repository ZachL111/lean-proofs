import LeanProofs.OCP.Erdos470IStructure.Seed1155Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `1155`: kernel table, rows 30 to 35

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table1155_30 : pairTable 1155 seedDs1155 2304 seedPp1155_30 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_31 : pairTable 1155 seedDs1155 2304 seedPp1155_31 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_32 : pairTable 1155 seedDs1155 2304 seedPp1155_32 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_33 : pairTable 1155 seedDs1155 2304 seedPp1155_33 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_34 : pairTable 1155 seedDs1155 2304 seedPp1155_34 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_35 : pairTable 1155 seedDs1155 2304 seedPp1155_35 seedPq1155 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
