import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring


namespace LeanProofs.OCP.KellnerGcd


/-!
Extracting the seed at 37 from two evaluations of a quadratic modulo 37³.

All calculations are over the integers. The error function g can be arbitrary.
The application must supply the two evaluation congruences and the expansion.
-/

namespace Seed37

/-- Explicit witnesses are convenient for dividing both coefficients by 37². -/
theorem extract (f g : ℤ → ℤ) (a b d : ℤ)
    (expansion : ∀ x, f x = a + b*x^2 + 37^3*g x)
    (at_one : f 1 ≡ 19*37^2*d [ZMOD 37^3])
    (at_three : 3*f 3 ≡ 0 [ZMOD 37^3]) :
    ∃ A B : ℤ, a = 37^2*(26*d + 37*A) ∧ b = 37^2*(30*d + 37*B) := by
  obtain ⟨u₀, hu₀⟩ := Int.modEq_iff_dvd.mp at_one.symm
  obtain ⟨v₀, hv₀⟩ := Int.modEq_zero_iff_dvd.mp at_three
  let u := u₀ - g 1
  let v := v₀ - 3*g 3
  have hu : a + b - 19*37^2*d = 37^3*u := by
    calc
      _ = (f 1 - 19*37^2*d) - 37^3*g 1 := by rw [expansion]; ring
      _ = _ := by rw [hu₀]; unfold u; ring
  have hv : 3*a + 27*b = 37^3*v := by
    calc
      _ = 3*f 3 - 37^3*(3*g 3) := by rw [expansion]; ring
      _ = _ := by rw [hv₀]; unfold v; ring
  -- 24 * 23216 = 1 + 11 * 37³.
  let B := 23216*(v-3*u) - 11*b - 35766*d
  have hb : b = 37^2*(30*d + 37*B) := by
    calc
      b = 23216*((3*a+27*b) - 3*(a+b-19*37^2*d))
          - 37^3*(11*b+35766*d) + 37^2*(30*d) := by ring
      _ = _ := by rw [hu, hv]; unfold B; ring
  refine ⟨u-B-d, B, ?_, hb⟩
  calc
    a = (a+b-19*37^2*d) - b + 19*37^2*d := by ring
    _ = _ := by rw [hu, hb]; ring

/-- The first two nonzero normalized residues and the exact order of a. -/
theorem seed (f g : ℤ → ℤ) (a b d : ℤ)
    (hd : ¬ (37 : ℤ) ∣ d)
    (expansion : ∀ x, f x = a + b*x^2 + 37^3*g x)
    (at_one : f 1 ≡ 19*37^2*d [ZMOD 37^3])
    (at_three : 3*f 3 ≡ 0 [ZMOD 37^3]) :
    a ≡ 26*d*37^2 [ZMOD 37^3] ∧ b ≡ 30*d*37^2 [ZMOD 37^3] ∧
    (37 : ℤ)^2 ∣ a ∧ ¬ (37 : ℤ)^3 ∣ a := by
  obtain ⟨A, B, ha, hb⟩ := extract f g a b d expansion at_one at_three
  refine ⟨Int.modEq_iff_dvd.mpr ⟨-A, ?_⟩, Int.modEq_iff_dvd.mpr ⟨-B, ?_⟩,
    ⟨26*d+37*A, ha⟩, ?_⟩
  · rw [ha]; ring
  · rw [hb]; ring
  · rintro ⟨c, hc⟩
    have e : 26*d + 37*A = 37*c := by
      apply mul_left_cancel₀ (a := (37 : ℤ)^2) (by decide)
      calc
        _ = a := ha.symm
        _ = _ := by rw [hc]; ring
    apply hd
    refine ⟨10*(c-A)-7*d, ?_⟩
    calc
      d = 10*(26*d+37*A) - 37*(10*A+7*d) := by ring
      _ = _ := by rw [e]; ring

/-- At x = 3 the normalized quadratic vanishes and its formal derivative
2*(b/37²)*x is a unit modulo 37. -/
theorem simple_root (f g : ℤ → ℤ) (a b d : ℤ)
    (hd : ¬ (37 : ℤ) ∣ d)
    (expansion : ∀ x, f x = a + b*x^2 + 37^3*g x)
    (at_one : f 1 ≡ 19*37^2*d [ZMOD 37^3])
    (at_three : 3*f 3 ≡ 0 [ZMOD 37^3]) :
    (37 : ℤ) ∣ a / 37^2 + (b / 37^2)*3^2 ∧
    ¬ (37 : ℤ) ∣ 2*(b / 37^2)*3 := by
  obtain ⟨A, B, ha, hb⟩ := extract f g a b d expansion at_one at_three
  rw [ha, hb, Int.mul_ediv_cancel_left _ (by decide : (37 : ℤ)^2 ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (37 : ℤ)^2 ≠ 0)]
  constructor
  · exact ⟨8*d + A + 9*B, by ring⟩
  · rintro ⟨c, hc⟩
    apply hd
    refine ⟨22*c - 132*B - 107*d, ?_⟩
    calc
      d = 22*(2*(30*d+37*B)*3) - 37*(132*B+107*d) := by ring
      _ = _ := by rw [hc]; ring

end Seed37


end LeanProofs.OCP.KellnerGcd
