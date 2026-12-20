import LeanProofs.E142.RepeatedSmoothing.Statements
import LeanProofs.Common.LocalSpectrum
import LeanProofs.Common.BohrAnalysisSanity

/-!
# Lemma 2 of `repeated-smoothing` (local spectrum)

`lemma_2 : Lemma_2`, from `LeanProofs.FinAnalysis.local_spectrum` (`LeanProofs/Common/LocalSpectrum.lean`),
which follows the paper's proof (lines 208-235) step by step. Constants: `c_sp = 1/41600000`, and the
`O(R_sp)` of the rank bound is `65 R_sp` (the proof gives `|Γ'| < d + ⌈64 R_sp⌉`). The hypothesis that `|G|`
is odd is not used.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

theorem lemma_2 : Lemma_2 := by
  refine ⟨1 / 41600000, by norm_num, 65, by norm_num, ?_⟩
  intro G _ _ _ Γ ρ hV hreg q m hq hm hsupp hpt δ ν hδ hδ1 hν hν1
  obtain ⟨Γ₁, ρ', hcard, hV', hreg', hlow, hup, hconc⟩ :=
    local_spectrum hV hreg hq hm hsupp hpt hδ hδ1 hν hν1
  have hδinv : 1 ≤ δ⁻¹ := one_le_inv_iff₀.2 ⟨hδ, hδ1⟩
  have hR1 : 1 ≤ δ⁻¹ ^ 2 * m := by nlinarith [one_le_pow₀ (n := 2) hδinv]
  refine ⟨Γ ∪ Γ₁, ρ', hV', hreg', ?_, ?_, hup, hconc⟩
  · have h1 : (⌈64 * (δ⁻¹ ^ 2 * m)⌉₊ : ℝ) < 64 * (δ⁻¹ ^ 2 * m) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : ((Γ ∪ Γ₁).card : ℝ) ≤ Γ.card + Γ₁.card := by exact_mod_cast Finset.card_union_le Γ Γ₁
    have h3 : (Γ₁.card : ℝ) < ⌈64 * (δ⁻¹ ^ 2 * m)⌉₊ := by exact_mod_cast hcard
    linarith
  · have e : 1 / 41600000 * ρ * ν / ((Γ.card : ℝ) ^ 2 * (δ⁻¹ ^ 2 * m)) =
        ρ * ν / (41600000 * (Γ.card : ℝ) ^ 2 * (δ⁻¹ ^ 2 * m)) := by ring
    rw [e]; exact hlow

/-- The hypotheses of Lemma 2 can be met: `G = ZMod 3`, the trivial character with radius `1`, the point
mass density `q`, `m = 4`, `δ = ν = 1`. -/
theorem lemma_2_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (q : G → ℝ)
      (m δ ν : ℝ), Odd (Fintype.card G) ∧ IsBohrPresentation Γ ρ ∧ IsRegular Γ ρ ∧ IsDensity q ∧
      1 ≤ m ∧ (∀ x, q x ≠ 0 → x ∈ bohr Γ ((1 + 1 / (200 * (Γ.card : ℝ))) * ρ)) ∧
      (∀ x, q x / (Fintype.card G : ℝ) ≤ Real.exp m / ((bohr Γ ρ).card : ℝ)) ∧
      0 < δ ∧ δ ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := prop6_hypotheses_instance 2 1 le_rfl le_rfl
  refine ⟨ZMod 3, inferInstance, inferInstance, {0}, 1, pointMass, 1 * 2 ^ 2, 1, 1, h1, h3, h4, h2,
    by norm_num, fun x _ => ?_, h5.2, one_pos, le_rfl, one_pos, le_rfl⟩
  rw [bohr_trivial (by norm_num)]
  exact Finset.mem_univ x

end LeanProofs.E142.RepeatedSmoothing
