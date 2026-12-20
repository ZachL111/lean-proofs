import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_pos_0 : allR chkPos 0 4000 = true := by decide +kernel
theorem cert_pos_1 : allR chkPos 4000 4000 = true := by decide +kernel
theorem cert_pos_2 : allR chkPos 8000 4000 = true := by decide +kernel
theorem cert_pos_3 : allR chkPos 12000 4000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
