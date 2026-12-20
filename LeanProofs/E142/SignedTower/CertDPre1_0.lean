import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_pre1_0 : allR chkPre1 0 4000 = true := by decide +kernel
theorem cert_pre1_1 : allR chkPre1 4000 4000 = true := by decide +kernel
theorem cert_pre1_2 : allR chkPre1 8000 4000 = true := by decide +kernel
theorem cert_pre1_3 : allR chkPre1 12000 4000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
