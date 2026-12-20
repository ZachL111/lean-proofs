import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


namespace LeanProofs.OCP.KellnerGcd


open Finset

/-- Convert the two residues of the power sums into seed evaluations
after clearing the denominator d. -/
theorem scale_seed (k d : ℕ) (f : ℤ → ℤ)
    (hU : (∑ i ∈ range 37, i^k) ≡ 19*37^3 [MOD 37^4])
    (hV : (∑ i ∈ range 111, i^k) ≡ 0 [MOD 37^4])
    (scaled : ∀ x : ℕ, (d : ℤ) * (∑ i ∈ range (37*x), i^k : ℕ) =
      (37*x : ℤ)*f (x : ℤ)) :
    f 1 ≡ 19*37^2*(d : ℤ) [ZMOD 37^3] ∧ 3*f 3 ≡ 0 [ZMOD 37^3] := by
  let U := ∑ i ∈ range 37, i^k
  let V := ∑ i ∈ range 111, i^k
  have e₁ : (d : ℤ)*U = (37*1 : ℤ)*f 1 := scaled 1
  have e₃ : (d : ℤ)*V = (37*3 : ℤ)*f 3 := scaled 3
  have u : (U : ℤ) ≡ 19*37^3 [ZMOD 37^4] := Int.natCast_modEq_iff.mpr hU
  have v : (V : ℤ) ≡ 0 [ZMOD 37^4] := Int.natCast_modEq_iff.mpr hV
  obtain ⟨x, hx⟩ := Int.modEq_iff_dvd.mp u
  obtain ⟨y, hy⟩ := Int.modEq_zero_iff_dvd.mp v
  constructor
  · refine Int.modEq_iff_dvd.mpr ⟨d*x, ?_⟩
    apply mul_left_cancel₀ (a := (37 : ℤ)) (by decide)
    calc
      _ = (d : ℤ)*(19*37^3) - (37*1 : ℤ)*f 1 := by ring
      _ = (d : ℤ)*(19*37^3-U) := by rw [← e₁]; ring
      _ = _ := by rw [hx]; ring
  · refine Int.modEq_zero_iff_dvd.mpr ⟨d*y, ?_⟩
    apply mul_left_cancel₀ (a := (37 : ℤ)) (by decide)
    calc
      _ = (37*3 : ℤ)*f 3 := by ring
      _ = _ := by rw [← e₃, hy]; ring


end LeanProofs.OCP.KellnerGcd
