import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_act0_0 : allR (fun k => chkAct 0 (21311 + k)) 0 3000 = true := by decide +kernel
theorem cert_act0_1 : allR (fun k => chkAct 0 (21311 + k)) 3000 3000 = true := by decide +kernel
theorem cert_act0_2 : allR (fun k => chkAct 0 (21311 + k)) 6000 3000 = true := by decide +kernel
theorem cert_act0_3 : allR (fun k => chkAct 0 (21311 + k)) 9000 1690 = true := by decide +kernel
theorem cert_act1_0 : allR (fun k => chkAct 1 (21607 + k)) 0 3000 = true := by decide +kernel
theorem cert_act1_1 : allR (fun k => chkAct 1 (21607 + k)) 3000 3000 = true := by decide +kernel
theorem cert_act1_2 : allR (fun k => chkAct 1 (21607 + k)) 6000 3000 = true := by decide +kernel
theorem cert_act1_3 : allR (fun k => chkAct 1 (21607 + k)) 9000 1394 = true := by decide +kernel

end LeanProofs.E142.SignedTower
