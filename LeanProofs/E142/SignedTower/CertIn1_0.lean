import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in1_0 : allR (chkIn 1) 0 1000 = true := by decide +kernel
theorem cert_in1_1 : allR (chkIn 1) 1000 1000 = true := by decide +kernel
theorem cert_in1_2 : allR (chkIn 1) 2000 1000 = true := by decide +kernel
theorem cert_in1_3 : allR (chkIn 1) 3000 1000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
