import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in0_4 : allR (chkIn 0) 4000 1000 = true := by decide +kernel
theorem cert_in0_5 : allR (chkIn 0) 5000 1000 = true := by decide +kernel
theorem cert_in0_6 : allR (chkIn 0) 6000 1000 = true := by decide +kernel
theorem cert_in0_7 : allR (chkIn 0) 7000 1000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
