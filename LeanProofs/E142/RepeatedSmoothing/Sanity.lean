import LeanProofs.E142.RepeatedSmoothing.Statements
import LeanProofs.Common.BohrAnalysisSanity

/-!
# Non-vacuity witnesses for the statements of repeated-smoothing

The definitions under the statements are shared (`LeanProofs/Common/BohrAnalysis.lean`); their sanity lemmas
are in `LeanProofs/Common/BohrAnalysisSanity.lean` and `LeanProofs/Common/BohrBasic.lean`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- The hypotheses of Theorem 1 can be met. -/
theorem theorem_1_nonvacuous : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 := ⟨1 / 8, by norm_num, by norm_num⟩

/-- The hypotheses of Proposition 6 can be met for every admissible `τ`, `C₀` and every `L ≥ 2`
(in particular beyond any threshold `L₀`): an odd-order group, densities `f₀, q₀`, a regular Bohr set and
`β = 1` satisfying (5) with `ι = 0`, `m = C₀ L²`, and both parts of (17). -/
theorem proposition_6_nonvacuous (C₀ L : ℝ) (hC : 1 ≤ C₀) (hL : 2 ≤ L) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (f₀ q₀ : G → ℝ) (Γ : Finset (AddChar G ℂ))
      (ρ β : ℝ),
      Odd (Fintype.card G) ∧ IsDensity f₀ ∧ IsDensity q₀ ∧ IsBohrPresentation Γ ρ ∧ IsRegular Γ ρ ∧
      0 < β ∧ β ≤ 1 ∧ HasPointCost q₀ Γ ρ L (C₀ * L ^ 2) 0 ∧ (∀ x, β * f₀ x ≤ Real.exp L) ∧
      1 + (2 : ℝ)⁻¹ ^ 7 ≤ β * l2sq (conv f₀ q₀) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := prop6_hypotheses_instance L C₀ hL hC
  exact ⟨ZMod 3, inferInstance, inferInstance, pointMass, pointMass, {0}, 1, 1, h1, h2, h2, h3, h4,
    one_pos, le_rfl, h5, h6, h7⟩

end LeanProofs.E142.RepeatedSmoothing
