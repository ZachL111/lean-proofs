import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_in1_20 : allR (chkIn 1) 20000 1000 = true := by decide +kernel
theorem cert_in1_21 : allR (chkIn 1) 21000 608 = true := by decide +kernel

end LeanProofs.E142.SignedTower
