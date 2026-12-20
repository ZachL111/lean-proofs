import LeanProofs.OCP.GraphHunt2Maximal.Cert

/-! Kernel run of passes 161–192 of Lemma 2 (`decide +kernel`; no `native_decide`). -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem seg5 : chain 32 zs160 = some zs192 := by decide +kernel

end LeanProofs.OCP.GraphHunt2Maximal
