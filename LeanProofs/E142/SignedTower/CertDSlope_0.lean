import LeanProofs.E142.SignedTower.CertDefs


namespace LeanProofs.E142.SignedTower

theorem cert_slope_0 : allR chkSlope 0 4000 = true := by decide +kernel
theorem cert_slope_1 : allR chkSlope 4000 4000 = true := by decide +kernel
theorem cert_slope_2 : allR chkSlope 8000 4000 = true := by decide +kernel
theorem cert_slope_3 : allR chkSlope 12000 4000 = true := by decide +kernel

end LeanProofs.E142.SignedTower
