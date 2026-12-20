import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in0_8 : allR (chkIn 0) 8000 1000 = true := by decide +kernel
theorem cert_in0_9 : allR (chkIn 0) 9000 1000 = true := by decide +kernel
theorem cert_in0_10 : allR (chkIn 0) 10000 1000 = true := by decide +kernel
theorem cert_in0_11 : allR (chkIn 0) 11000 1000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
