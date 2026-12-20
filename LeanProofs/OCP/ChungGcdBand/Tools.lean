import LeanProofs.OCP.ChungGcdBand.Statements
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# General tools for the two families of chung-gcd-band (new in this library)

Lucas's theorem modulo `3` in the digit-by-digit form used by the paper, the basic facts about the
largest prime power `p^e ≤ n`, and a criterion for "not a prime power".
-/

namespace LeanProofs.OCP.ChungGcdBand

theorem not_isPrimePow_of_coprime_mul {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : Nat.Coprime a b) :
    ¬ IsPrimePow (a * b) := by
  rw [isPrimePow_nat_iff]
  rintro ⟨r, k, hr, -, he⟩
  have hpa := Nat.minFac_prime (show a ≠ 1 by omega)
  have hpb := Nat.minFac_prime (show b ≠ 1 by omega)
  have h1 : a.minFac ∣ r ^ k := he ▸ (Nat.minFac_dvd a).mul_right b
  have h2 : b.minFac ∣ r ^ k := he ▸ (Nat.minFac_dvd b).mul_left a
  have e1 := (Nat.prime_dvd_prime_iff_eq hpa hr).1 (hpa.dvd_of_dvd_pow h1)
  have e2 := (Nat.prime_dvd_prime_iff_eq hpb hr).1 (hpb.dvd_of_dvd_pow h2)
  have : a.minFac ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.minFac_dvd a) (e1.trans e2.symm ▸ Nat.minFac_dvd b)
  rw [hab] at this
  exact hpa.one_lt.ne' (Nat.dvd_one.1 this)

/-- Facts about `p^e`: for `n ≥ 2` it is a prime power `≤ n` above every prime power `≤ n`. -/
theorem largestPrimePower_spec {n : ℕ} (hn : 2 ≤ n) :
    IsPrimePow (largestPrimePower n) ∧ largestPrimePower n ≤ n ∧
      ∀ m, m ≤ n → IsPrimePow m → m ≤ largestPrimePower n := by
  have hne : ({m | m ≤ n ∧ IsPrimePow m} : Set ℕ).Nonempty := ⟨2, hn, Nat.prime_two.isPrimePow⟩
  have hbdd : BddAbove ({m | m ≤ n ∧ IsPrimePow m} : Set ℕ) := ⟨n, fun m hm => hm.1⟩
  have hmem := Nat.sSup_mem hne hbdd
  exact ⟨hmem.2, hmem.1, fun m hm hp => le_csSup hbdd ⟨hm, hp⟩⟩

theorem minFac_ne_three_of_not_dvd {m : ℕ} (h : ¬ 3 ∣ m) : ¬ 3 ∣ m.minFac := fun h3 =>
  h (h3.trans (Nat.minFac_dvd m))

/-- One step of Lucas's theorem modulo `3`. -/
theorem lucas_step {x y j : ℕ} (hy : y < 3) :
    3 ∣ (3 * x + y).choose j ↔ 3 ∣ y.choose (j % 3) * x.choose (j / 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 3 * x + y) (k := j) (p := 3)
  rw [show (3 * x + y) % 3 = y by omega, show (3 * x + y) / 3 = x by omega] at h
  exact h.dvd_iff (dvd_refl 3)

/-- Low zero digits: `3 ∤ C(3^c a, j)` forces `3^c ∣ j` and `3 ∤ C(a, j / 3^c)`. -/
theorem not_dvd_choose_pow_mul {a : ℕ} : ∀ (c j : ℕ), ¬ 3 ∣ (3 ^ c * a).choose j →
    3 ^ c ∣ j ∧ ¬ 3 ∣ a.choose (j / 3 ^ c)
  | 0, j, h => by simpa using h
  | c + 1, j, h => by
    rw [show 3 ^ (c + 1) * a = 3 * (3 ^ c * a) + 0 by ring, lucas_step (by norm_num)] at h
    have hj : j % 3 = 0 := by
      by_contra hj
      exact h (by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact dvd_zero 3)
    rw [hj, Nat.choose_zero_right, one_mul] at h
    obtain ⟨h1, h2⟩ := not_dvd_choose_pow_mul c (j / 3) h
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      have : j = 3 * (j / 3) := by omega
      rw [this]; exact Nat.mul_dvd_mul_left 3 h1
    · rwa [pow_succ', ← Nat.div_div_eq_div_mul]

/-- `3 ∤ C(3^c, i)` forces `i = 0` or `i = 3^c`. -/
theorem eq_of_not_dvd_choose_pow {c i : ℕ} (h : ¬ 3 ∣ (3 ^ c).choose i) : i = 0 ∨ i = 3 ^ c := by
  by_contra hc
  push Not at hc
  exact h (Nat.Prime.dvd_choose_pow Nat.prime_three hc.1 hc.2)

/-- The `3`-adic valuation of `3·m` with `3 ∤ m` is `1`. -/
theorem padicValNat_three_mul {m : ℕ} (hm : ¬ 3 ∣ m) : padicValNat 3 (3 * m) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 3)
  rw [padicValNat.mul (by norm_num) hm0, padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd hm]

/-- From `k C(n,k) = n C(n-1,k-1)`: if `3 ∣ n`, `gcd(n,k) = 1` and `3 ∣ C(n-1,k-1)` then
`9 ∣ C(n,k)`. -/
theorem nine_dvd_of_three_dvd {n k : ℕ} (hn : 3 ∣ n + 1) (hk : 1 ≤ k) (hcop : Nat.Coprime (n + 1) k)
    (h : 3 ∣ n.choose (k - 1)) : 9 ∣ (n + 1).choose k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have e : (n + 1) * n.choose j = (n + 1).choose (j + 1) * (j + 1) := Nat.add_one_mul_choose_eq n j
  have h9 : 9 ∣ (n + 1).choose (j + 1) * (j + 1) := by
    rw [← e]; exact mul_dvd_mul hn h
  have hc3 : Nat.Coprime 3 (j + 1) := Nat.Coprime.coprime_dvd_left hn hcop
  have hc9 : Nat.Coprime 9 (j + 1) := by simpa using Nat.Coprime.pow_left 2 hc3
  exact hc9.dvd_of_dvd_mul_right h9

end LeanProofs.OCP.ChungGcdBand
