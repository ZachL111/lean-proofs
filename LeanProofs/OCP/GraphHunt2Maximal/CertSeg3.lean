import LeanProofs.OCP.GraphHunt2Maximal.Cert

/-! Kernel run of passes 97–128 of Lemma 2 (`decide +kernel`; no `native_decide`). -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem seg3 : chain 32 zs96 = some zs128 := by decide +kernel

end LeanProofs.OCP.GraphHunt2Maximal
