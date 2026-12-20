import LeanProofs.OCP.GraphHunt2Maximal.Cert

/-! Kernel run of passes 225–256 of Lemma 2 (`decide +kernel`; no `native_decide`). -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem seg7 : chain 32 zs224 = some zs256 := by decide +kernel

end LeanProofs.OCP.GraphHunt2Maximal
