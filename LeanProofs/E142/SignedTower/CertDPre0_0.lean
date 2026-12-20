import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_pre0_0 : allR chkPre0 0 4000 = true := by decide +kernel
theorem cert_pre0_1 : allR chkPre0 4000 4000 = true := by decide +kernel
theorem cert_pre0_2 : allR chkPre0 8000 4000 = true := by decide +kernel
theorem cert_pre0_3 : allR chkPre0 12000 4000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
