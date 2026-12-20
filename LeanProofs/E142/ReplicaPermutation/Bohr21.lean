import LeanProofs.E142.ReplicaPermutation.StatementsBohr
import LeanProofs.Common.LocalSpectrum
import LeanProofs.Common.BohrAnalysisSanity


namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis

theorem lemma_2_1 : Lemma_2_1 := by
  intro G _ _ _ Γ r hV
  refine ⟨⟨hV.pow_le_beta, ?_⟩, ?_, ?_⟩
  · have h := card_bohr_le_eight_pow_mul Γ hV.2.1
    rwa [show (1 / 2 : ℝ) * r = r / 2 by ring]
  · intro t ht ht1
    obtain ⟨s, h1, h2, h3⟩ := exists_isRegularC_fifty_dilate_of_presentation hV ht ht1
    exact ⟨s, h1, h2, h3, h3.mono (by norm_num) (by norm_num)⟩
  · intro hreg u z hu hud hz
    exact lpNorm_one_mu_shift_sub_le hV.2.1.le hreg hu hud hz

theorem lemma_2_2 : Lemma_2_2 := by
  refine ⟨1 / 41600000, by norm_num, ?_⟩
  intro G _ _ _ Γ r hV hreg q m hq hm hsupp hpt δ ν hδ hδ1 hν hν1
  obtain ⟨Γ₁, r', h1, h2, h3, h4, h5, h6⟩ := local_spectrum hV hreg hq hm hsupp hpt hδ hδ1 hν hν1
  refine ⟨Γ₁, r', h1, h2, h3, ?_, h5, h6⟩
  have e : 1 / 41600000 * r * ν / ((Γ.card : ℝ) ^ 2 * (δ⁻¹ ^ 2 * m)) =
      r * ν / (41600000 * (Γ.card : ℝ) ^ 2 * (δ⁻¹ ^ 2 * m)) := by ring
  rw [e]; exact h4

/-- The hypotheses of Lemma 2.1, including those of parts (b) and (c), can be met: `G = ZMod 3`, the trivial
character, `r = 1`, `t = 1`, `u = 1/100`, `z = 0`. -/
theorem lemma_2_1_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Γ : Finset (AddChar G ℂ)) (r t u : ℝ) (z : G),
      Odd (Fintype.card G) ∧ IsBohrPresentation Γ r ∧ 0 < t ∧ t ≤ 1 ∧ IsRegular Γ r ∧ 0 < u ∧
      u ≤ 1 / (100 * (Γ.card : ℝ)) ∧ z ∈ bohr Γ (u * r) := by
  obtain ⟨h1, -, h3, h4, -, -, -⟩ := prop6_hypotheses_instance 2 1 le_rfl le_rfl
  refine ⟨ZMod 3, inferInstance, inferInstance, {0}, 1, 1, 1 / 100, 0, h1, h3, one_pos, le_rfl, h4,
    by norm_num, by simp, zero_mem_bohr _ (by norm_num)⟩

/-- The hypotheses of Lemma 2.2 can be met: `G = ZMod 3`, the trivial character with radius `1`, the point
mass density `q`, `m = 4`, `δ = ν = 1`. -/
theorem lemma_2_2_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Γ : Finset (AddChar G ℂ)) (r : ℝ) (q : G → ℝ)
      (m δ ν : ℝ), Odd (Fintype.card G) ∧ IsBohrPresentation Γ r ∧ IsRegular Γ r ∧ IsDensity q ∧
      1 ≤ m ∧ (∀ x, q x ≠ 0 → x ∈ bohr Γ ((1 + 1 / (200 * (Γ.card : ℝ))) * r)) ∧
      (∀ x, q x / (Fintype.card G : ℝ) ≤ Real.exp m / ((bohr Γ r).card : ℝ)) ∧
      0 < δ ∧ δ ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := prop6_hypotheses_instance 2 1 le_rfl le_rfl
  refine ⟨ZMod 3, inferInstance, inferInstance, {0}, 1, pointMass, 1 * 2 ^ 2, 1, 1, h1, h3, h4, h2,
    by norm_num, fun x _ => ?_, h5.2, one_pos, le_rfl, one_pos, le_rfl⟩
  rw [bohr_trivial (by norm_num)]
  exact Finset.mem_univ x

end LeanProofs.E142.ReplicaPermutation
