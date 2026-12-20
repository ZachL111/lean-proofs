import LeanProofs.Standalone.NonuniformCrootSisask.BohrArgBasic
import LeanProofs.Standalone.NonuniformCrootSisask.RegularDilate

/-!
# Lemma 4.3 of nonuniform-croot-sisask

(1) is the paper's cube pigeonhole (`card_bohrArg_inv_ge`). (2) uses the paper's covering bound
`|B(Λ, ρ₀)| ≤ 4^d |B(Λ, ρ₀/2)|` (`card_bohrArg_le_four_pow_mul`) and then the regular-dilate argument of
`RegularDilate.lean` (a Vitali argument on `log |B(Λ, e^y ρ₀)|`, with `50`-regularity, which implies the
paper's `100`-regular form).
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Lemma 4.3(2) for a given `Λ`. -/
theorem exists_isReg100 (Λ : Finset (AddChar G ℂ)) (hd : 1 ≤ Λ.card) {ρ₀ : ℝ} (h0 : 0 < ρ₀)
    (h1 : ρ₀ < 1 / 2) : ∃ ρ : ℝ, ρ₀ / 2 ≤ ρ ∧ ρ ≤ ρ₀ ∧ IsReg100 Λ ρ := by
  set F : ℝ → ℝ := fun r => ((bohrArg Λ r).card : ℝ) with hF
  have hmono : Monotone F := fun a b hab => by
    simp only [hF]; exact_mod_cast card_le_card (bohrArg_mono Λ hab)
  have hpos : ∀ r, 0 ≤ r → 0 < F r := fun r hr => by
    simp only [hF]; exact_mod_cast card_pos.2 ⟨0, bohrArg_zero_mem Λ hr⟩
  have hcov : F ρ₀ ≤ (4 : ℝ) ^ Λ.card * F (ρ₀ / 2) := by
    simp only [hF]; exact_mod_cast card_bohrArg_le_four_pow_mul Λ h1
  obtain ⟨s, hs1, hs2, hs⟩ := exists_regC_fifty_one hmono hpos hd h0 hcov
  refine ⟨s * ρ₀, by nlinarith, by nlinarith, ?_⟩
  have hdpos : (0 : ℝ) < Λ.card := by exact_mod_cast hd
  exact regC_fifty_two_sided hpos hdpos (by positivity) hs

/-- Lemma 4.3 (lem:bohr). -/
theorem lemma_4_3 : Lemma_4_3 := by
  intro G _ _ Λ hd
  exact ⟨fun R hR => card_bohrArg_inv_ge Λ hR, fun ρ₀ h0 h1 => exists_isReg100 Λ hd h0 h1⟩

end LeanProofs.Standalone.NonuniformCrootSisask
