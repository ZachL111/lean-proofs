import LeanProofs.E142.RepeatedSmoothing.Lemma4Assembly
import LeanProofs.Common.BohrAnalysisSanity
import Mathlib.Data.ZMod.Basic

/-!
# repeated-smoothing, Lemma 4: the hypotheses can be met

`lemma_4_nonvacuous`: for all values of the fixed parameters and of the thresholds `v_high`, `L₀` (in
particular for the ones `lemma_4` produces) there are `L ≥ L₀`, an odd-order group and data satisfying every
hypothesis of `Lemma_4`. The instance: `G = ℤ/N` with `N = 2n+1 ≥ e^{v_high}`, `f = q` the point mass at `0`
(a density), `β = 1`, `a = log N`, the trivial Bohr set (`Γ = {0}`, `ρ = 1`), `ι = 0`, `m = L²`; then
`β‖f*q‖₂² = N`, so `v = log N = a`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

theorem lemma_4_nonvacuous (κ C₁ vhigh L₀ : ℝ) (hκ : κ < 1 / 4) (hC₁ : 1 ≤ C₁) :
    ∃ L : ℝ, L₀ ≤ L ∧ ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (β a : ℝ) (f : G → ℝ)
      (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (q : G → ℝ) (m : ℝ) (ι : ℕ),
      Odd (Fintype.card G) ∧ 0 < β ∧ β ≤ 1 ∧ IsSubdensity f ∧ (∀ x, β * f x ≤ Real.exp a) ∧
      a ≤ C₁ * L ∧ IsBohrPresentation Γ ρ ∧ IsRegular Γ ρ ∧ IsDensity q ∧
      HasPointCost q Γ ρ L m ι ∧ (ι : ℝ) ≤ L / 2 ∧ L ^ 2 ≤ m ∧ m ≤ L ^ 6 ∧
      κ * a ≤ Real.log (β * l2sq (conv f q)) ∧ vhigh ≤ Real.log (β * l2sq (conv f q)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp vhigh)
  have hN : (Fintype.card (ZMod (2 * n + 1)) : ℝ) = 2 * n + 1 := by
    rw [ZMod.card]; push_cast; ring
  have hNpos : (0 : ℝ) < 2 * n + 1 := by positivity
  have hN1 : (1 : ℝ) ≤ 2 * n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlogN : 0 ≤ Real.log (2 * (n : ℝ) + 1) := Real.log_nonneg hN1
  have hvN : vhigh ≤ Real.log (2 * (n : ℝ) + 1) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hconv : conv (pointMass : ZMod (2 * n + 1) → ℝ) pointMass = pointMass :=
    funext fun x => conv_pointMass _ x
  have hen : (1 : ℝ) * l2sq (conv (pointMass : ZMod (2 * n + 1) → ℝ) pointMass) = 2 * n + 1 := by
    rw [hconv, l2sq_pointMass, hN, one_mul]
  set L : ℝ := max L₀ (max (Real.log (2 * (n : ℝ) + 1)) 1) with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hLN : Real.log (2 * (n : ℝ) + 1) ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨L, le_max_left _ _, ZMod (2 * n + 1), inferInstance, inferInstance, 1,
    Real.log (2 * (n : ℝ) + 1), pointMass, {0}, 1, pointMass, L ^ 2, 0, ?_, one_pos, le_rfl,
    isDensity_pointMass.isSubdensity, fun x => ?_, ?_, isBohrPresentation_trivial,
    isRegular_trivial one_pos, isDensity_pointMass, ⟨fun x _ => ?_, fun x => ?_⟩, ?_, le_rfl, ?_,
    ?_, ?_⟩
  · rw [ZMod.card]; exact ⟨n, rfl⟩
  · rw [Real.exp_log hNpos, one_mul, ← hN]; exact pointMass_le x
  · nlinarith
  · rw [bohr_trivial (by simp)]; exact Finset.mem_univ x
  · rw [bohr_trivial zero_le_one, Finset.card_univ]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc (pointMass x : ℝ) ≤ (Fintype.card (ZMod (2 * n + 1)) : ℝ) := pointMass_le x
      _ = Real.exp (Real.log (2 * (n : ℝ) + 1)) := by rw [hN, Real.exp_log hNpos]
      _ ≤ Real.exp (L ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · simp; linarith
  · calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
      _ ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
      _ = L ^ 6 := by ring
  · rw [hen]; nlinarith
  · rw [hen]; exact hvN

end LeanProofs.E142.RepeatedSmoothing
