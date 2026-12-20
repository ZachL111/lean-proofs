import LeanProofs.OCP.GraphHunt2Maximal.CertSeg0
import LeanProofs.OCP.GraphHunt2Maximal.CertSeg1
import LeanProofs.OCP.GraphHunt2Maximal.CertSeg2
import LeanProofs.OCP.GraphHunt2Maximal.CertSeg3
import LeanProofs.OCP.GraphHunt2Maximal.CertSeg4
import LeanProofs.OCP.GraphHunt2Maximal.CertSeg5
import LeanProofs.OCP.GraphHunt2Maximal.CertSeg6
import LeanProofs.OCP.GraphHunt2Maximal.CertSeg7

/-! The 256 passes of Lemma 2, composed from eight kernel-checked segments of 32 passes. -/

namespace LeanProofs.OCP.GraphHunt2Maximal

theorem chain_256 : chain 256 zs0 = some zs256 := by
  rw [show (256 : ℕ) = 32 + 224 from rfl, chain_add, seg0, Option.bind_some,
    show (224 : ℕ) = 32 + 192 from rfl, chain_add, seg1, Option.bind_some,
    show (192 : ℕ) = 32 + 160 from rfl, chain_add, seg2, Option.bind_some,
    show (160 : ℕ) = 32 + 128 from rfl, chain_add, seg3, Option.bind_some,
    show (128 : ℕ) = 32 + 96 from rfl, chain_add, seg4, Option.bind_some,
    show (96 : ℕ) = 32 + 64 from rfl, chain_add, seg5, Option.bind_some,
    show (64 : ℕ) = 32 + 32 from rfl, chain_add, seg6, Option.bind_some, seg7]

lemma z0_eq : z0 = zs0 := by decide

/-- After 256 checked passes from `2^32 e_0`, the entry at `-40` is `1457492055`. -/
theorem chain_value : ((chain 256 z0).map fun z => z.getD 0 0) = some 1457492055 := by
  rw [z0_eq, chain_256]; decide

end LeanProofs.OCP.GraphHunt2Maximal
