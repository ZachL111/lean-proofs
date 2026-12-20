import LeanProofs.OCP.Erdos470IStructure.Seed315Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `315`: kernel table, rows 0 to 5

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table315_0 : pairTable 315 seedDs315 624 seedPp315_0 seedPq315 = true := by
  decide +kernel

theorem seed_table315_1 : pairTable 315 seedDs315 624 seedPp315_1 seedPq315 = true := by
  decide +kernel

theorem seed_table315_2 : pairTable 315 seedDs315 624 seedPp315_2 seedPq315 = true := by
  decide +kernel

theorem seed_table315_3 : pairTable 315 seedDs315 624 seedPp315_3 seedPq315 = true := by
  decide +kernel

theorem seed_table315_4 : pairTable 315 seedDs315 624 seedPp315_4 seedPq315 = true := by
  decide +kernel

theorem seed_table315_5 : pairTable 315 seedDs315 624 seedPp315_5 seedPq315 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
