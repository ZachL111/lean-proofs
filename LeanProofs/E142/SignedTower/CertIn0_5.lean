import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in0_20 : allR (chkIn 0) 20000 1000 = true := by decide +kernel
theorem cert_in0_21 : allR (chkIn 0) 21000 312 = true := by decide +kernel

end LeanProofs.E142.SignedTower
