import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in1_8 : allR (chkIn 1) 8000 1000 = true := by decide +kernel
theorem cert_in1_9 : allR (chkIn 1) 9000 1000 = true := by decide +kernel
theorem cert_in1_10 : allR (chkIn 1) 10000 1000 = true := by decide +kernel
theorem cert_in1_11 : allR (chkIn 1) 11000 1000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
