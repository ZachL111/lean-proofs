import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring


namespace LeanProofs.OCP.KellnerGcd


/-!
Choosing a positive lift in a prescribed congruence class.
The construction also forces the lift to be one modulo the auxiliary denominator.
-/

namespace KellnerCRT

theorem positive_lift (d a M : ℕ) (x : ℤ) (hM : 0 < M)
    (h : Nat.Coprime (a*d) M) :
    ∃ u : ℕ, 0 < u ∧ Nat.Coprime d u ∧ (M : ℤ) ∣ ((a*u : ℕ) : ℤ) - x := by
  let A := Nat.gcdA (a*d) M
  let B := Nat.gcdB (a*d) M
  have bez : 1 = (a:ℤ)*d*A + M*B := by
    have he := Nat.gcd_eq_gcd_ab (a*d) M
    rw [h.gcd_eq_one, Int.natCast_mul, Int.natCast_one] at he
    exact he
  let z := (x-a)*A
  let t := (z % (M:ℤ)).toNat
  have ht : (t:ℤ) = (x-a)*A - M*(z/M) := by
    change ((z % (M:ℤ)).toNat:ℤ) = z - M*(z/M)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have := Int.emod_add_mul_ediv z M
    omega
  refine ⟨1+d*t, by omega, (Nat.coprime_add_mul_left_right d 1 t).mpr
    (Nat.coprime_one_right d), -(x-a)*B - a*d*(z/M), ?_⟩
  rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.natCast_mul, ht]
  calc
    _ = (x-a)*((a:ℤ)*d*A + M*B - 1) + M*(-(x-a)*B - a*d*(z/M)) := by ring
    _ = _ := by rw [← bez]; ring

/-- Lift the local root x while keeping the multiplier coprime to d. -/
theorem witness (d R g n : ℕ) (x : ℤ)
    (hd : Nat.Coprime d 37) (hR : Nat.Coprime R 37) (hg : Nat.Coprime g 37) :
    ∃ u : ℕ, 0 < u ∧ Nat.Coprime d u ∧ (37:ℤ)^(n+1) ∣ ((R*g*u:ℕ):ℤ) - x := by
  have h := positive_lift d (R*g) (37^(n+1)) x (Nat.pow_pos (by decide))
    (Nat.Coprime.pow_right (n+1) ((hR.mul_left hg).mul_left hd))
  rw [Int.natCast_pow, Int.cast_ofNat_Int] at h
  exact h


end KellnerCRT


end LeanProofs.OCP.KellnerGcd
