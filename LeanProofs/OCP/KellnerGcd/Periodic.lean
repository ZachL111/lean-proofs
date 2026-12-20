import Mathlib.FieldTheory.Finite.Basic


namespace LeanProofs.OCP.KellnerGcd


/-!
Two local power-sum residues along an infinite progression of exponents.
The period is Euler's totient of 37^4. The base sums are checked by
kernel reduction after replacing the finset sum by an equivalent recursion.
-/

namespace KellnerPeriodic

open Finset

set_option exponentiation.threshold 512 in
private theorem power_period (i n : ℕ) :
    i^(284 + 36 * 37^3 * n) ≡ i^284 [MOD 37^4] := by
  have hp : Nat.Prime 37 := by decide +kernel
  by_cases hi : 37 ∣ i
  · have hzero : i^284 ≡ 0 [MOD 37^4] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_trans (pow_dvd_pow_of_dvd hi 4) (Nat.pow_dvd_pow i (by decide : 4 ≤ 284)))
    have hmore : i^(284 + 36 * 37^3 * n) ≡ 0 [MOD 37^4] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_trans (Nat.modEq_zero_iff_dvd.mp hzero) (Nat.pow_dvd_pow i (Nat.le_add_right _ _)))
    exact hmore.trans hzero.symm
  · have hc : i.Coprime (37^4) :=
      Nat.Coprime.pow_right 4 (hp.coprime_iff_not_dvd.mpr hi).symm
    have he : (37^4 : ℕ).totient = 36 * 37^3 := by
      rw [Nat.totient_prime_pow_succ hp 3, Nat.mul_comm]
    have h := Nat.ModEq.pow_totient hc
    rw [he] at h
    rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (h.pow n).mul_left (i^284)

private def initial : ℕ → ℕ
  | 0 => 0
  | m+1 => initial m + m^284

private theorem sum_period (n m : ℕ) :
    (∑ i ∈ range m, i^(284 + 36 * 37^3 * n)) ≡ initial m [MOD 37^4] := by
  induction m with
  | zero => simp only [range_zero, sum_empty, initial]; exact Nat.ModEq.rfl
  | succ m ih =>
    rw [sum_range_succ, initial]
    exact ih.add (power_period m n)

/-- Periodic input for the local root test at 37, valid at every n ≥ 0. -/
theorem residues (n : ℕ) :
    (∑ i ∈ range 37, i^(284 + 36 * 37^3 * n)) ≡ 19 * 37^3 [MOD 37^4] ∧
    (∑ i ∈ range 111, i^(284 + 36 * 37^3 * n)) ≡ 0 [MOD 37^4] := by
  constructor
  · exact (sum_period n 37).trans (by decide +kernel)
  · exact (sum_period n 111).trans (by decide +kernel)


end KellnerPeriodic


end LeanProofs.OCP.KellnerGcd
