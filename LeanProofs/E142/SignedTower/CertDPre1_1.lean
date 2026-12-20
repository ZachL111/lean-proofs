import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_pre1_4 : allR chkPre1 16000 4000 = true := by decide +kernel
theorem cert_pre1_5 : allR chkPre1 20000 4000 = true := by decide +kernel
theorem cert_pre1_6 : allR chkPre1 24000 4000 = true := by decide +kernel
theorem cert_pre1_7 : allR chkPre1 28000 4000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
