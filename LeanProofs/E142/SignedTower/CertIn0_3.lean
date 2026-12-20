import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in0_12 : allR (chkIn 0) 12000 1000 = true := by decide +kernel
theorem cert_in0_13 : allR (chkIn 0) 13000 1000 = true := by decide +kernel
theorem cert_in0_14 : allR (chkIn 0) 14000 1000 = true := by decide +kernel
theorem cert_in0_15 : allR (chkIn 0) 15000 1000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
