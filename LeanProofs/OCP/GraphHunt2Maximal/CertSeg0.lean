import LeanProofs.OCP.GraphHunt2Maximal.Cert

/-! Kernel run of passes 1–32 of Lemma 2 (`decide +kernel`; no `native_decide`). -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem seg0 : chain 32 zs0 = some zs32 := by decide +kernel

end LeanProofs.OCP.GraphHunt2Maximal
