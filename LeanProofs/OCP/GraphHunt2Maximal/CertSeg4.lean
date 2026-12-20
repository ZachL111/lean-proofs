import LeanProofs.OCP.GraphHunt2Maximal.Cert

/-! Kernel run of passes 129–160 of Lemma 2 (`decide +kernel`; no `native_decide`). -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem seg4 : chain 32 zs128 = some zs160 := by decide +kernel

end LeanProofs.OCP.GraphHunt2Maximal
