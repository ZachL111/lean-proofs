import LeanProofs.OCP.Erdos470IStructure.Seed1155Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `1155`: kernel table, rows 36 to 39

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table1155_36 : pairTable 1155 seedDs1155 2304 seedPp1155_36 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_37 : pairTable 1155 seedDs1155 2304 seedPp1155_37 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_38 : pairTable 1155 seedDs1155 2304 seedPp1155_38 seedPq1155 = true := by
  decide +kernel

theorem seed_table1155_39 : pairTable 1155 seedDs1155 2304 seedPp1155_39 seedPq1155 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
