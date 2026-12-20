import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in0_0 : allR (chkIn 0) 0 1000 = true := by decide +kernel
theorem cert_in0_1 : allR (chkIn 0) 1000 1000 = true := by decide +kernel
theorem cert_in0_2 : allR (chkIn 0) 2000 1000 = true := by decide +kernel
theorem cert_in0_3 : allR (chkIn 0) 3000 1000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
