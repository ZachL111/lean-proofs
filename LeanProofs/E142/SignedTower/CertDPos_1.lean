import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_pos_4 : allR chkPos 16000 4000 = true := by decide +kernel
theorem cert_pos_5 : allR chkPos 20000 4000 = true := by decide +kernel
theorem cert_pos_6 : allR chkPos 24000 4000 = true := by decide +kernel
theorem cert_pos_7 : allR chkPos 28000 4000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
