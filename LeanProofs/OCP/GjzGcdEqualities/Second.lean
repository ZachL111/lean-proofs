import LeanProofs.OCP.GjzGcdEqualities.Statements
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


namespace LeanProofs.OCP.GjzGcdEqualities
open Finset

/-! The worked examples printed in the paper, as a check of the definitions. -/
example : beta 2480 = 1 := by norm_num [beta, betaAux]
example : beta 400 = 4 := by simp [beta, betaAux]
example : gamma 3296 = 1 := by norm_num [gamma, gammaAux, sixesThenBig]
example : gamma 97110800 = 4 := by norm_num [gamma, gammaAux, sixesThenBig]

theorem beta_74 : beta 74 = 1 := by norm_num [beta, betaAux]
theorem gamma_74 : gamma 74 = 0 := by norm_num [gamma, gammaAux, sixesThenBig]

/-- The same sum with each binomial coefficient written through factorials, which the
kernel evaluates quickly. -/
def Sf (s n : ℕ) : ℤ :=
  ∑ k ∈ Icc (-(n : ℤ)) n, (-1 : ℤ) ^ k.natAbs *
    (((2 * n).factorial /
        (((n : ℤ) + k).toNat.factorial * (2 * n - ((n : ℤ) + k).toNat).factorial) : ℕ) : ℤ) ^ s

theorem S_eq_Sf (s n : ℕ) : S s n = Sf s n := by
  unfold S Sf
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [Nat.choose_eq_factorial_div_factorial (by omega)]

theorem central_74 :
    Nat.choose 148 74 = Nat.factorial 148 / (Nat.factorial 74 * Nat.factorial 74) := by
  have h : (148 : ℕ) - 74 = 74 := by norm_num
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num : 74 ≤ 148), h]

set_option maxRecDepth 100000 in
/-- `S₄(74) ≡ 5·C(148,74) (mod 7·C(148,74))`, by kernel evaluation of exact integers. -/
theorem Sf_4_74 :
    Sf 4 74 % (7 * ((Nat.factorial 148 / (Nat.factorial 74 * Nat.factorial 74) : ℕ) : ℤ)) =
      5 * ((Nat.factorial 148 / (Nat.factorial 74 * Nat.factorial 74) : ℕ) : ℤ) := by
  decide +kernel

theorem central_74_pos : 0 < Nat.choose 148 74 := Nat.choose_pos (by norm_num)

/-- `7·C(148,74)` does not divide `S₄(74)`. -/
theorem not_dvd_S_4_74 : ¬ ((((Nat.choose 148 74 : ℕ) : ℤ) * 7) ∣ S 4 74) := by
  intro h
  have h0 := Int.emod_eq_zero_of_dvd h
  rw [S_eq_Sf, central_74, mul_comm, Sf_4_74] at h0
  have hpos := central_74_pos
  rw [central_74] at hpos
  omega


theorem second_equality_false : ¬ SecondEquality := by
  intro h
  have h1 := (h 74 (by norm_num)).1 1 le_rfl
  rw [beta_74, gamma_74] at h1
  norm_num at h1
  exact not_dvd_S_4_74 h1

end LeanProofs.OCP.GjzGcdEqualities
