import LeanProofs.E142.ReplicaPermutation.StatementsIncrement
import LeanProofs.Common.BoundedPartSanity


namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis
open scoped BigOperators

theorem lemma_2_5 : Lemma_2_5 := by
  intro B₀ η₀ hB₀ hη0 hη1
  obtain ⟨K, hK, h⟩ := bounded_part B₀ η₀ hB₀ hη0 hη1
  refine ⟨K, hK, ?_⟩
  intro U G _ _ _ β a f hf hfa hβ _ ha haU Γ r hV hreg q m j hq hpc hj hm hmU hQ htail
  obtain ⟨Γ₁, r', hcard, hV', hreg', hlo, hhi, hfin⟩ :=
    h G U β a f hβ hf hfa ha haU Γ r hV hreg q m j hq hpc hm hj hmU hQ htail
  exact ⟨Γ₁, r', hV', hreg', hcard, hlo, hhi, hfin⟩

/-- The hypotheses of Lemma 2.5 can be met for every admissible `B₀, η₀` and every `U ≥ 1` (in particular
every `U ≥ 10`): `G = ZMod 3`, `f = q = 1`, `β = 1`, `a = 1`, the trivial character with radius `1`,
`m = 1`, `j = 0` (`LeanProofs.FinAnalysis.bounded_part_instance`). -/
theorem lemma_2_5_nonvacuous (B₀ η₀ U : ℝ) (hB₀ : 1 < B₀) (hη0 : 0 < η₀) (hU : 1 ≤ U) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (β a : ℝ) (f : G → ℝ)
      (Γ : Finset (AddChar G ℂ)) (r : ℝ) (q : G → ℝ) (m : ℝ) (j : ℕ),
      Odd (Fintype.card G) ∧ IsSubdensity f ∧ (∀ x, β * f x ≤ Real.exp a) ∧ 0 < β ∧ β ≤ 1 ∧
      0 < a ∧ a ≤ U ∧ IsBohrPresentation Γ r ∧ IsRegular Γ r ∧ IsDensity q ∧
      HasPointCost q Γ r U m j ∧ (j : ℝ) ≤ U ∧ 1 ≤ m ∧ m ≤ U ^ 6 ∧ 1 ≤ β * l2sq (conv f q) ∧
      (𝔼 x, conv f q x * (β * conv f q x) *
          (if Real.exp B₀ ≤ β * conv f q x then (1 : ℝ) else 0)) < η₀ * (β * l2sq (conv f q)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bounded_part_instance B₀ η₀ U hB₀ hη0 hU
  exact ⟨ZMod 3, inferInstance, inferInstance, 1, 1, fun _ => 1, {0}, 1, fun _ => 1, 1, 0, h1,
    h2.isSubdensity, h3, one_pos, le_rfl, one_pos, hU, h4, h5, h2, h6, by simp; linarith, le_rfl,
    one_le_pow₀ hU, h7, h8⟩

end LeanProofs.E142.ReplicaPermutation
