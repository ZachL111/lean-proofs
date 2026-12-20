import LeanProofs.OCP.GraphHunt2Maximal.Cert

/-! Kernel run of passes 65–96 of Lemma 2 (`decide +kernel`; no `native_decide`). -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem seg2 : chain 32 zs64 = some zs96 := by decide +kernel

end LeanProofs.OCP.GraphHunt2Maximal
