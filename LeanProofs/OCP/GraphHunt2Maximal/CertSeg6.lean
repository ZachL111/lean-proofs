import LeanProofs.OCP.GraphHunt2Maximal.Cert

/-! Kernel run of passes 193–224 of Lemma 2 (`decide +kernel`; no `native_decide`). -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem seg6 : chain 32 zs192 = some zs224 := by decide +kernel

end LeanProofs.OCP.GraphHunt2Maximal
