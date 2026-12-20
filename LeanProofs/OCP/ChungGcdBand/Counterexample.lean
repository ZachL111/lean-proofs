import LeanProofs.OCP.ChungGcdBand.Statements
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# A counterexample to Conjecture 5.2 of arXiv:2612.11603

Copied from open-conjectures-public, problems/chung-gcd-band/lean/ChungGcdBand.lean at commit
ba5d7c6; the definitions now live in `Statements.lean`, the mathematics is unchanged.

The definitions `largestPrimePower`, `distinguishedPrime`, `soule` and `gcdCoprimeBand` are copied
verbatim from `FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean` of
google-deepmind/formal-conjectures at commit c11508210912a7984671a77979dfd16aa72e4648.

For `n = 4782975 = 3 ^ 14 + 6` the largest prime power not exceeding `n` is the prime
`p = 4782971 = 3 ^ 14 + 2`, so `b(n) = 4`. Every `C(n, k)` with `4 < k < 4782971` and
`gcd(n, k) = 1` is divisible by `9`, while `9` does not divide `n * p`. The divisibility comes from
`k * C(n, k) = n * C(n - 1, k - 1)` and Lucas's theorem modulo `3` for `n - 1 = 3 ^ 14 + 5`.
-/

namespace LeanProofs.OCP.ChungGcdBand

/-- A number with two distinct prime divisors is not a prime power. -/
theorem not_isPrimePow_of_two_primes {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) : ¬ IsPrimePow m := by
  rw [isPrimePow_nat_iff]
  rintro ⟨r, k, hr, -, rfl⟩
  have h1 := (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hpm)
  have h2 := (Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow hqm)
  exact hpq (h1.trans h2.symm)

theorem prime_4782971 : Nat.Prime 4782971 := by norm_num

/-- `4782971` is the largest prime power not exceeding `4782975`: the numbers `4782972`,
`4782973`, `4782974`, `4782975` have the pairs of prime divisors `{2, 3}`, `{13, 97}`, `{2, 7}`,
`{3, 5}`. -/
theorem largestPrimePower_eq : largestPrimePower 4782975 = 4782971 := by
  unfold largestPrimePower
  apply IsGreatest.csSup_eq
  refine ⟨⟨by norm_num, prime_4782971.isPrimePow⟩, ?_⟩
  rintro m ⟨hm, hpp⟩
  by_contra! h
  interval_cases m
  · exact not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by norm_num) (by norm_num)
      (by norm_num) hpp
  · exact not_isPrimePow_of_two_primes (by norm_num : Nat.Prime 13) (by norm_num : Nat.Prime 97)
      (by norm_num) (by norm_num) (by norm_num) hpp
  · exact not_isPrimePow_of_two_primes Nat.prime_two (by norm_num : Nat.Prime 7) (by norm_num)
      (by norm_num) (by norm_num) hpp
  · exact not_isPrimePow_of_two_primes Nat.prime_three Nat.prime_five (by norm_num) (by norm_num)
      (by norm_num) hpp

theorem distinguishedPrime_eq : distinguishedPrime 4782975 = 4782971 := by
  unfold distinguishedPrime
  rw [largestPrimePower_eq]
  exact prime_4782971.minFac_eq

theorem soule_eq : soule 4782975 = 4 := by
  unfold soule
  rw [largestPrimePower_eq]

/-- Lucas's theorem modulo `3` for `4782974 = 3 ^ 14 + 5`, whose base `3` digits are
`1, 0, ..., 0, 1, 2`: if `6 ≤ j < 3 ^ 14` then `3` divides `C(4782974, j)`. -/
theorem three_dvd_choose {j : ℕ} (hlo : 6 ≤ j) (hhi : j < 4782969) :
    3 ∣ (4782974 : ℕ).choose j := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 4782974) (k := j) (p := 3)
  have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 1594324) (k := j / 3) (p := 3)
  rw [show (4782974 : ℕ) / 3 = 1594324 by norm_num] at h1
  rw [show (1594324 : ℕ) % 3 = 1 by norm_num, show (1594324 : ℕ) / 3 = 3 ^ 12 by norm_num] at h2
  have hq : 3 ∣ (1594324 : ℕ).choose (j / 3) := by
    refine (Nat.ModEq.dvd_iff h2 (dvd_refl 3)).2 ?_
    by_cases hz : j / 3 / 3 = 0
    · have h32 : j / 3 % 3 = 2 := by omega
      rw [h32, Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), zero_mul]
      exact dvd_zero 3
    · apply Dvd.dvd.mul_left
      refine Nat.Prime.dvd_choose_pow Nat.prime_three hz ?_
      have : (3 : ℕ) ^ 12 = 531441 := by norm_num
      omega
  exact (Nat.ModEq.dvd_iff h1 (dvd_refl 3)).2 (Dvd.dvd.mul_left hq _)

/-- Every member of `B₁(4782975)` is divisible by `9`. -/
theorem nine_dvd_choose {k : ℕ}
    (hk : k ∈ (Finset.Ioo 4 4782971).filter (Nat.Coprime 4782975)) :
    9 ∣ (4782975 : ℕ).choose k := by
  rw [Finset.mem_filter, Finset.mem_Ioo] at hk
  obtain ⟨⟨hlo, hhi⟩, hcop⟩ := hk
  have hc3 : Nat.Coprime 3 k :=
    Nat.Coprime.coprime_dvd_left (by norm_num : 3 ∣ 4782975) hcop
  have h5 : k ≠ 5 := by rintro rfl; exact absurd hcop (by decide)
  have h6 : k ≠ 6 := by rintro rfl; exact absurd hcop (by decide)
  have h7 : k ≠ 4782970 := by rintro rfl; exact absurd hcop (by decide)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 4782975 * (4782974 : ℕ).choose j = (4782975 : ℕ).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq 4782974 j
  have h9 : 9 ∣ (4782975 : ℕ).choose (j + 1) * (j + 1) := by
    rw [← e]
    exact mul_dvd_mul (by norm_num : 3 ∣ 4782975) (three_dvd_choose (by omega) (by omega))
  have hc9 : Nat.Coprime 9 (j + 1) := by
    simpa using Nat.Coprime.pow_left 2 hc3
  exact hc9.dvd_of_dvd_mul_right h9

theorem nine_dvd_gcdCoprimeBand : 9 ∣ gcdCoprimeBand 4782975 := by
  unfold gcdCoprimeBand
  rw [soule_eq, show (4782975 : ℕ) - 4 = 4782971 by norm_num]
  exact Finset.dvd_gcd fun k hk => nine_dvd_choose hk

/-- The value of Conjecture 5.2 fails at `n = 4782975`. -/
theorem gcdCoprimeBand_4782975_ne :
    gcdCoprimeBand 4782975 ≠ 4782975 * distinguishedPrime 4782975 := by
  intro h
  have h9 := nine_dvd_gcdCoprimeBand
  rw [h, distinguishedPrime_eq] at h9
  norm_num at h9

/-- The negation of `Arxiv.«2612.11603».gcdCoprimeBand_odd`. -/
theorem not_gcdCoprimeBand_odd :
    ¬ ∀ (n : ℕ) (_hn : 2 < n) (_hodd : Odd n) (_hpp : ¬ IsPrimePow n),
      gcdCoprimeBand n = n * distinguishedPrime n := by
  intro h
  exact gcdCoprimeBand_4782975_ne (h 4782975 (by norm_num) ⟨2391487, by norm_num⟩
    (not_isPrimePow_of_two_primes Nat.prime_three Nat.prime_five (by norm_num) (by norm_num)
      (by norm_num)))

/-- The gcd of the set of values equals the gcd of the indexed family used in the formal
statement (repeated values such as `C(n, k) = C(n, n - k)` do not change a gcd). -/
theorem gcd_B1_eq (n : ℕ) : (B1 n).gcd id = gcdCoprimeBand n := by
  unfold B1 gcdCoprimeBand
  rw [Finset.gcd_image]
  rfl

/-- Conjecture 5.2 in the form of the paper, with `gcd B₁(n)` taken over the set of values, fails. -/
theorem not_conjecture_5_2 :
    ¬ ∀ n : ℕ, 2 < n → Odd n → ¬ IsPrimePow n → (B1 n).gcd id = n * distinguishedPrime n := by
  intro h
  exact not_gcdCoprimeBand_odd fun n hn hodd hpp => (gcd_B1_eq n).symm.trans (h n hn hodd hpp)

end LeanProofs.OCP.ChungGcdBand

