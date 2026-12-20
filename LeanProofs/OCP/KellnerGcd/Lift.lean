import LeanProofs.OCP.KellnerGcd.Kellner
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.Ring


namespace LeanProofs.OCP.KellnerGcd


/-!
Hensel lifting for the denominator-cleared power-sum expression.
A denominator coprime to 37 multiplies the derivative by a unit.
-/

namespace KellnerLift

theorem lift_with_residue (d : ℕ) (hd : Nat.Coprime 37 d) (A B : ℤ)
    (G : ℤ → ℤ) (hG : Kellner.IntegralDifferences G) (n : ℕ) :
    ∃ x : ℤ, (37:ℤ) ∣ x-3 ∧
      (37:ℤ)^(n+1) ∣ (37^2*(26*(d:ℤ)+37*A) + 37^2*(30*(d:ℤ)+37*B)*x^2 + 37^3*G x) := by
  let a : ℤ := 30*(d:ℤ)+37*B
  let b : ℤ := 26*(d:ℤ)+37*A
  let u := Nat.gcdA d 37
  let v := Nat.gcdB d 37
  have bez : 1 = (d:ℤ)*u + 37*v := by
    have h := Nat.gcd_eq_gcd_ab d 37
    rw [hd.symm.gcd_eq_one, Int.natCast_one, Int.cast_ofNat_Int] at h
    exact h
  have hroot : ∃ r : ℤ, b + a*3^2 = 37*r := by
    refine ⟨8*(d:ℤ) + A + 9*B, ?_⟩
    unfold a b
    ring
  have hinv : ∃ s : ℤ, 2*a*3*(22*u) = 1 + 37*s := by
    refine ⟨107 - 3960*v + 132*B*u, ?_⟩
    unfold a
    calc
      _ = 3960*((d:ℤ)*u + 37*v) + 37*(-3960*v + 132*B*u) := by ring
      _ = _ := by rw [← bez]; ring
  obtain ⟨x, j, q, hx, hq⟩ := Kellner.lift 37 a b 3 (22*u) G hG hroot hinv n
  refine ⟨x, ⟨j, by omega⟩, 37^2*q, ?_⟩
  change 37^2*b + 37^2*a*x^2 + 37^3*G x = 37^(n+1)*(37^2*q)
  calc
    _ = 37^2 * Kellner.quadratic 37 a b G x := by unfold Kellner.quadratic; ring
    _ = _ := by rw [hq]; ring

theorem witness (d : ℕ) (hd : Nat.Coprime 37 d) (A B : ℤ)
    (G : ℤ → ℤ) (hG : Kellner.IntegralDifferences G) (n : ℕ) :
    ∃ x : ℤ, (37:ℤ)^(n+1) ∣
      (37^2*(26*(d:ℤ)+37*A) + 37^2*(30*(d:ℤ)+37*B)*x^2 + 37^3*G x) := by
  obtain ⟨x, _, hx⟩ := lift_with_residue d hd A B G hG n
  exact ⟨x, hx⟩


end KellnerLift


end LeanProofs.OCP.KellnerGcd
