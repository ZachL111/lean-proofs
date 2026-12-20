import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_slope_4 : allR chkSlope 16000 4000 = true := by decide +kernel
theorem cert_slope_5 : allR chkSlope 20000 4000 = true := by decide +kernel
theorem cert_slope_6 : allR chkSlope 24000 4000 = true := by decide +kernel
theorem cert_slope_7 : allR chkSlope 28000 4000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
