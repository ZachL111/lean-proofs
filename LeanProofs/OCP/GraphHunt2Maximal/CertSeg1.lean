import LeanProofs.OCP.GraphHunt2Maximal.Cert

/-! Kernel run of passes 33–64 of Lemma 2 (`decide +kernel`; no `native_decide`). -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem seg1 : chain 32 zs32 = some zs64 := by decide +kernel

end LeanProofs.OCP.GraphHunt2Maximal
