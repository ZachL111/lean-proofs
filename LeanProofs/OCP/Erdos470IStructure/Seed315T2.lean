import LeanProofs.OCP.Erdos470IStructure.Seed315Data

/-!
# Lemma 3 of `erdos470-i/structure`, base `315`: kernel table, rows 12 to 12

`pairOK` (the checks of the proof of Lemma 3) for every prime pair `p < q` with `p` in these rows.
-/

namespace LeanProofs.OCP.Erdos470IStructure

theorem seed_table315_12 : pairTable 315 seedDs315 624 seedPp315_12 seedPq315 = true := by
  decide +kernel

end LeanProofs.OCP.Erdos470IStructure
