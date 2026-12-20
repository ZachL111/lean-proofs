import LeanProofs.E142.RepeatedSmoothing.Statements
import LeanProofs.Common.BoundedPartSanity


namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis
open scoped BigOperators

theorem lemma_5 : Lemma_5 := by
  intro B₀ η₀ hB₀ hη0 hη1
  obtain ⟨K, hK, h⟩ := bounded_part B₀ η₀ hB₀ hη0 hη1
  refine ⟨K, K, hK, hK, ?_⟩
  intro L G _ _ _ β a f hβ _ hf hfa ha haL Γ ρ hV hreg q m ι hq hpc hm hι hmL hQ htail
  obtain ⟨Γ₁, ρ', hcard, hV', hreg', hρlo, hρhi, hfin⟩ :=
    h G L β a f hβ hf.isSubdensity hfa ha haL Γ ρ hV hreg q m ι hq hpc hm hι hmL hQ htail
  refine ⟨Γ ∪ Γ₁, ρ', hV', hreg', ?_, hρlo, hρhi, hfin⟩
  have hu : ((Γ ∪ Γ₁).card : ℝ) ≤ Γ.card + Γ₁.card := by exact_mod_cast Finset.card_union_le _ _
  linarith

/-- The hypotheses of Lemma 5 can be met for every admissible `B₀, η₀` and every `L ≥ 1`: `G = ZMod 3`,
`f = q = 1`, `β = 1`, `a = 1`, the trivial character with radius `1`, `m = 1`, `ι = 0`
(`LeanProofs.FinAnalysis.bounded_part_instance`). -/
theorem lemma_5_nonvacuous (B₀ η₀ L : ℝ) (hB₀ : 1 < B₀) (hη0 : 0 < η₀) (hL : 1 ≤ L) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (β a : ℝ) (f : G → ℝ)
      (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (q : G → ℝ) (m : ℝ) (ι : ℕ),
      Odd (Fintype.card G) ∧ 0 < β ∧ β ≤ 1 ∧ IsDensity f ∧ (∀ x, β * f x ≤ Real.exp a) ∧ 0 < a ∧
      a ≤ L ∧ IsBohrPresentation Γ ρ ∧ IsRegular Γ ρ ∧ IsDensity q ∧ HasPointCost q Γ ρ L m ι ∧
      1 ≤ m ∧ (ι : ℝ) ≤ L ∧ m ≤ L ^ 6 ∧ 1 ≤ β * l2sq (conv f q) ∧
      (𝔼 x, conv f q x * (β * conv f q x) *
          (if Real.exp B₀ ≤ β * conv f q x then (1 : ℝ) else 0)) < η₀ * (β * l2sq (conv f q)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bounded_part_instance B₀ η₀ L hB₀ hη0 hL
  exact ⟨ZMod 3, inferInstance, inferInstance, 1, 1, fun _ => 1, {0}, 1, fun _ => 1, 1, 0, h1,
    one_pos, le_rfl, h2, h3, one_pos, hL, h4, h5, h2, h6, le_rfl, by simp; linarith,
    one_le_pow₀ hL, h7, h8⟩

end LeanProofs.E142.RepeatedSmoothing
