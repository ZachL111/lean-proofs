import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in1_4 : allR (chkIn 1) 4000 1000 = true := by decide +kernel
theorem cert_in1_5 : allR (chkIn 1) 5000 1000 = true := by decide +kernel
theorem cert_in1_6 : allR (chkIn 1) 6000 1000 = true := by decide +kernel
theorem cert_in1_7 : allR (chkIn 1) 7000 1000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
