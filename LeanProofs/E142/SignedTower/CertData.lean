import LeanProofs.E142.SignedTower.CertDefs

/-!
# signed-tower: kernel checks at the breakpoints and the first prefix sums

The slices of the prefix, slope and positivity checks are in `CertD*.lean`.

Evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

namespace LeanProofs.E142.SignedTower

theorem pre0_zero : pre0 0 = 0 := by decide +kernel
theorem pre1_zero : pre1 0 = 0 := by decide +kernel

/-- Row 0 at `1/(4(a₀ + g/(2w))) = 813/2852`. -/
theorem cert_brk0 : chkBrk 0 21122 14 713 3 14320 79360 14320 79360 = true := by decide +kernel
/-- Row 1 at `1/(4a₁) = 250/973`. -/
theorem cert_brk1 : chkBrk 1 20221 967 973 973 3311120 24405760 7311120 28405760 = true := by decide +kernel
/-- Row 1 at `1/(4(a₁ + g/(2w))) = 203250/691049`. -/
theorem cert_brk2 : chkBrk 1 21411 537861 691049 3 14320 79360 14320 79360 = true := by decide +kernel

end LeanProofs.E142.SignedTower
