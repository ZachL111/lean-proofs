import LeanProofs.Common.BohrBasic
import LeanProofs.Common.BohrAnalysisSanity

/-!
# Associativity of convolution, and the sup norm under convolution with a density

`conv_assoc`, `conv_right_comm`, and `supNorm_conv_le`: `‖f * q‖_∞ ≤ ‖f‖_∞` for a density `q`
("Convolution with a density contracts every `L^p` norm", `repeated-smoothing` line 158, case `p = ∞`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem conv_assoc (f g h : G → ℝ) (x : G) : conv (conv f g) h x = conv f (conv g h) x := by
  unfold conv
  calc 𝔼 y, (𝔼 z, f z * g (y - z)) * h (x - y)
      = 𝔼 y, 𝔼 z, f z * g (y - z) * h (x - y) :=
        Finset.expect_congr rfl fun y _ => by rw [Finset.expect_mul]
    _ = 𝔼 z, 𝔼 y, f z * g (y - z) * h (x - y) := Finset.expect_comm _ _ _
    _ = 𝔼 z, f z * 𝔼 w, g w * h (x - z - w) := by
        refine Finset.expect_congr rfl fun z _ => ?_
        rw [Finset.mul_expect]
        refine Fintype.expect_equiv (Equiv.subRight z) _ _ fun y => ?_
        simp only [Equiv.subRight_apply]
        have : x - z - (y - z) = x - y := by abel
        rw [this, mul_assoc]

theorem conv_right_comm (f g h : G → ℝ) (x : G) : conv (conv f g) h x = conv (conv f h) g x := by
  rw [conv_assoc, conv_assoc]
  have : conv g h = conv h g := funext fun y => conv_comm g h y
  rw [this]

/-- `‖f * q‖_∞ ≤ ‖f‖_∞` for a density `q`. -/
theorem supNorm_conv_le (f : G → ℝ) {q : G → ℝ} (hq : IsDensity q) :
    supNorm (conv f q) ≤ supNorm f := by
  have key : ∀ x, |conv f q x| ≤ supNorm f := by
    intro x
    have h1 : conv f q x ≤ supNorm f :=
      conv_le_of_le (fun y => (le_abs_self _).trans (abs_le_supNorm f y)) hq x
    have h2 : conv (fun y => -f y) q x ≤ supNorm f :=
      conv_le_of_le (fun y => (neg_le_abs _).trans (abs_le_supNorm f y)) hq x
    have h3 : conv (fun y => -f y) q x = -conv f q x := by
      unfold conv
      rw [← Finset.expect_neg_distrib]
      exact Finset.expect_congr rfl fun y _ => by ring
    rw [h3] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  show Finset.univ.sup' Finset.univ_nonempty (fun x => |conv f q x|) ≤ supNorm f
  exact Finset.sup'_le _ _ fun x _ => key x

end LeanProofs.FinAnalysis
