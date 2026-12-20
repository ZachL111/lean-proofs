import LeanProofs.OCP.Erdos470IStructure.Seed315Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `315`: kernel table, rows 6 to 11

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table315_6 : pairTable 315 seedDs315 624 seedPp315_6 seedPq315 = true := by
  decide +kernel

theorem seed_table315_7 : pairTable 315 seedDs315 624 seedPp315_7 seedPq315 = true := by
  decide +kernel

theorem seed_table315_8 : pairTable 315 seedDs315 624 seedPp315_8 seedPq315 = true := by
  decide +kernel

theorem seed_table315_9 : pairTable 315 seedDs315 624 seedPp315_9 seedPq315 = true := by
  decide +kernel

theorem seed_table315_10 : pairTable 315 seedDs315 624 seedPp315_10 seedPq315 = true := by
  decide +kernel

theorem seed_table315_11 : pairTable 315 seedDs315 624 seedPp315_11 seedPq315 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
