import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in1_12 : allR (chkIn 1) 12000 1000 = true := by decide +kernel
theorem cert_in1_13 : allR (chkIn 1) 13000 1000 = true := by decide +kernel
theorem cert_in1_14 : allR (chkIn 1) 14000 1000 = true := by decide +kernel
theorem cert_in1_15 : allR (chkIn 1) 15000 1000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
