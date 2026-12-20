import LeanProofs.E142.RepeatedSmoothing.Statements
import LeanProofs.Common.ConvAssoc

/-!
# The cap test of Section 5 (node P6a of the lemma graph)

Paper, lines 693-703: "Test whether `log(β‖f_0*μ_C‖_∞) ≥ a_{j+1}`. ... If the test fails then for every
probability density `θ`, including the point mass at zero,
`β‖f_0*θ*μ_C‖_∞ ≤ β‖f_0*μ_C‖_∞ < e^{a_{j+1}}`. Thus the new cap holds after convolving `f`, or any earlier
smoothing of `f_0`, with `μ_C`."
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `‖f₀ * θ * μ_C‖_∞ ≤ ‖f₀ * μ_C‖_∞` for every density `θ`. -/
theorem supNorm_smoothing_le (f₀ θ : G → ℝ) (C : Finset G) (hθ : IsDensity θ) :
    supNorm (conv (conv f₀ θ) (mu C)) ≤ supNorm (conv f₀ (mu C)) := by
  have h : conv (conv f₀ θ) (mu C) = conv (conv f₀ (mu C)) θ :=
    funext fun x => conv_right_comm f₀ θ (mu C) x
  rw [h]
  exact supNorm_conv_le _ hθ

/-- A failed cap test gives the new cap for every smoothing: if `β‖f₀ * μ_C‖_∞ < e^a` with `β ≥ 0`, then
`β (f₀ * θ * μ_C)(x) ≤ e^a` for every density `θ` and every `x`. -/
theorem cap_of_failed_test {f₀ θ : G → ℝ} {C : Finset G} {β a : ℝ} (hβ : 0 ≤ β) (hθ : IsDensity θ)
    (hfail : β * supNorm (conv f₀ (mu C)) < Real.exp a) (x : G) :
    β * conv (conv f₀ θ) (mu C) x ≤ Real.exp a := by
  have h1 : conv (conv f₀ θ) (mu C) x ≤ supNorm (conv (conv f₀ θ) (mu C)) :=
    (le_abs_self _).trans (abs_le_supNorm _ x)
  have h2 := supNorm_smoothing_le f₀ θ C hθ
  calc β * conv (conv f₀ θ) (mu C) x ≤ β * supNorm (conv f₀ (mu C)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hβ
    _ ≤ Real.exp a := hfail.le

/-- The point mass at zero is one of the densities `θ` ("including the point mass at zero"). -/
theorem cap_of_failed_test_self {f₀ : G → ℝ} {C : Finset G} {β a : ℝ} (hβ : 0 ≤ β)
    (hfail : β * supNorm (conv f₀ (mu C)) < Real.exp a) (x : G) :
    β * conv f₀ (mu C) x ≤ Real.exp a := by
  have h := cap_of_failed_test (θ := pointMass) hβ isDensity_pointMass hfail x
  have : conv f₀ pointMass = f₀ := funext fun y => conv_pointMass f₀ y
  rwa [this] at h

end LeanProofs.E142.RepeatedSmoothing
