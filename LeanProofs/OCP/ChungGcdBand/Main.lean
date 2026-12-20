import LeanProofs.OCP.ChungGcdBand.Counterexample
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Theorem 2 of chung-gcd-band: the exact value `gcd B₁(4782975) = 3np`

New in this library (source commit ba5d7c6 proves only `9 ∣ gcd`). The lower bound `3np ∣ gcd`
uses `n ∣ C(n,k)` (from `k C(n,k) = n C(n-1,k-1)`), Lucas modulo `p` and the existing factor `9`.
The upper bound compares `ℓ`-adic valuations prime by prime with Kummer's theorem
(`padicValNat_choose`): the member `k = 3^13 + 1` for `ℓ = 3`, the member `k = 8` for
`ℓ ∈ {5, 63773, p}`, and the member `k = n - ℓ^s` (`ℓ^s` the largest power of `ℓ` not above `n`)
for every other prime `ℓ ≤ n`, exactly as in the paper.
-/

open Finset

namespace LeanProofs.OCP.ChungGcdBand

/-- The index set of `B₁(4782975)`. -/
abbrev band : Finset ℕ := (Finset.Ioo 4 4782971).filter (Nat.Coprime 4782975)

theorem gcdCoprimeBand_eq_band : gcdCoprimeBand 4782975 = band.gcd (Nat.choose 4782975) := by
  unfold gcdCoprimeBand
  rw [soule_eq, show (4782975 : ℕ) - 4 = 4782971 by norm_num]

theorem prime_63773 : Nat.Prime 63773 := by norm_num

theorem n_dvd_choose {k : ℕ} (hk : k ∈ band) : 4782975 ∣ (4782975 : ℕ).choose k := by
  rw [Finset.mem_filter, Finset.mem_Ioo] at hk
  obtain ⟨⟨hlo, -⟩, hcop⟩ := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 4782975 * (4782974 : ℕ).choose j = (4782975 : ℕ).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq 4782974 j
  have : 4782975 ∣ (4782975 : ℕ).choose (j + 1) * (j + 1) := ⟨_, e.symm⟩
  exact hcop.dvd_of_dvd_mul_right this

theorem p_dvd_choose {k : ℕ} (hk : k ∈ band) : 4782971 ∣ (4782975 : ℕ).choose k := by
  rw [Finset.mem_filter, Finset.mem_Ioo] at hk
  obtain ⟨⟨hlo, hhi⟩, -⟩ := hk
  have : Fact (Nat.Prime 4782971) := ⟨prime_4782971⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 4782975) (k := k) (p := 4782971)
  rw [Nat.mod_eq_of_lt hhi, Nat.div_eq_of_lt hhi, show (4782975 : ℕ) % 4782971 = 4 by norm_num,
    Nat.choose_eq_zero_of_lt hlo, zero_mul] at h
  exact Nat.modEq_zero_iff_dvd.1 h

/-- `3np ∣ gcd B₁(n)`. -/
theorem three_n_p_dvd : 3 ^ 2 * 5 ^ 2 * 63773 * 4782971 ∣ band.gcd (Nat.choose 4782975) := by
  refine Finset.dvd_gcd fun k hk => ?_
  have h9 : 9 ∣ (4782975 : ℕ).choose k := nine_dvd_choose hk
  have hn : 25 * 63773 ∣ (4782975 : ℕ).choose k :=
    (show 25 * 63773 ∣ 4782975 by norm_num).trans (n_dvd_choose hk)
  have hp := p_dvd_choose hk
  have h1 : 9 * (25 * 63773) ∣ (4782975 : ℕ).choose k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h9 hn
  have h2 : 9 * (25 * 63773) * 4782971 ∣ (4782975 : ℕ).choose k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h1 hp
  simpa [mul_assoc] using h2

/-- Kummer's theorem when the subtraction `n - k` has no borrow in base `ℓ` below the top
digit: `ℓ ∤ C(n, ℓ^s)` when `ℓ^s ≤ n < ℓ^(s+1)`. -/
theorem padicValNat_choose_pow_log {ℓ n : ℕ} (hℓ : ℓ.Prime) (hn : n ≠ 0) :
    padicValNat ℓ (n.choose (ℓ ^ Nat.log ℓ n)) = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set s := Nat.log ℓ n
  have hle : ℓ ^ s ≤ n := Nat.pow_log_le_self ℓ hn
  rw [padicValNat_choose hle (Nat.lt_succ_self s), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  have hdvd : ℓ ^ i ∣ ℓ ^ s := pow_dvd_pow ℓ (by omega)
  rw [Nat.mod_eq_zero_of_dvd hdvd, zero_add]
  exact not_le.2 (Nat.mod_lt _ (pow_pos hℓ.pos i))


theorem not_isPrimePow_near {m : ℕ} (h1 : 4782972 ≤ m) (h2 : m ≤ 4782975) : ¬ IsPrimePow m := by
  interval_cases m
  · exact not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by norm_num) (by norm_num)
      (by norm_num)
  · exact not_isPrimePow_of_two_primes (by norm_num : Nat.Prime 13) (by norm_num : Nat.Prime 97)
      (by norm_num) (by norm_num) (by norm_num)
  · exact not_isPrimePow_of_two_primes Nat.prime_two (by norm_num : Nat.Prime 7) (by norm_num)
      (by norm_num) (by norm_num)
  · exact not_isPrimePow_of_two_primes Nat.prime_three Nat.prime_five (by norm_num) (by norm_num)
      (by norm_num)

theorem prime_dvd_n {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ 4782975) : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 63773 := by
  rw [show (4782975 : ℕ) = 3 * 5 ^ 2 * 63773 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).1 h)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_five).1 (hℓ.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hℓ prime_63773).1 h))

theorem mem_band_8 : 8 ∈ band := by
  rw [Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨by norm_num, by norm_num⟩, by decide⟩

theorem mem_band_k3 : 1594324 ∈ band := by
  rw [Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨by norm_num, by norm_num⟩, by decide⟩

/-- For a prime `ℓ ≤ n` outside `{3, 5, 63773, p}`, the index `n - ℓ^s` lies in the band. -/
theorem mem_band_sub {ℓ : ℕ} (hℓ : ℓ.Prime) (hle : ℓ ≤ 4782975) (h3 : ℓ ≠ 3) (h5 : ℓ ≠ 5)
    (h6 : ℓ ≠ 63773) (hp : ℓ ≠ 4782971) : 4782975 - ℓ ^ Nat.log ℓ 4782975 ∈ band := by
  set s := Nat.log ℓ 4782975 with hs
  have hs1 : 0 < s := Nat.log_pos hℓ.one_lt hle
  have hpow : ℓ ^ s ≤ 4782975 := Nat.pow_log_le_self ℓ (by norm_num)
  have hlt : 4782975 < ℓ ^ s * ℓ := by
    have := Nat.lt_pow_succ_log_self hℓ.one_lt 4782975
    rwa [pow_succ] at this
  have hpp : IsPrimePow (ℓ ^ s) := hℓ.isPrimePow.pow hs1.ne'
  have hne : ℓ ^ s ≠ 4782971 := by
    intro h
    have : ℓ ∣ 4782971 := h ▸ dvd_pow_self ℓ hs1.ne'
    exact hp ((Nat.prime_dvd_prime_iff_eq hℓ prime_4782971).1 this)
  have hup : ℓ ^ s < 4782971 := by
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · exact not_isPrimePow_near (by omega) hpow hpp
    · exact hne hc.symm
  have hlow : 4 < ℓ ^ s := by
    by_cases h5' : 5 ≤ ℓ
    · exact lt_of_lt_of_le (by omega) (le_trans h5' (Nat.le_self_pow hs1.ne' ℓ))
    · have h2 := hℓ.two_le
      interval_cases ℓ
      · omega
      · exact absurd rfl h3
      · exact absurd hℓ (by norm_num)
  have hcop : Nat.Coprime 4782975 ℓ := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
    intro hd
    rcases prime_dvd_n hℓ hd with h | h | h <;> contradiction
  rw [Finset.mem_filter, Finset.mem_Ioo]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [Nat.coprime_self_sub_right hpow]
  exact Nat.Coprime.pow_right s hcop

theorem choose_ne_zero_of_mem {k : ℕ} (hk : k ∈ band) : (4782975 : ℕ).choose k ≠ 0 := by
  rw [Finset.mem_filter, Finset.mem_Ioo] at hk
  exact Nat.choose_ne_zero (by omega)

/-- `gcd B₁(n) ∣ 3np`. -/
theorem gcd_dvd_three_n_p : band.gcd (Nat.choose 4782975) ∣ 3 ^ 2 * 5 ^ 2 * 63773 * 4782971 := by
  set G := band.gcd (Nat.choose 4782975) with hGdef
  have hG : G ≠ 0 := fun h => choose_ne_zero_of_mem mem_band_8
    (Nat.eq_zero_of_zero_dvd (h ▸ Finset.gcd_dvd mem_band_8))
  have key : ∀ ℓ, ℓ.Prime → ∀ k ∈ band, G.factorization ℓ ≤ padicValNat ℓ ((4782975 : ℕ).choose k) := by
    intro ℓ hℓ k hk
    rw [← Nat.factorization_def _ hℓ]
    exact (Nat.factorization_le_iff_dvd hG (choose_ne_zero_of_mem hk)).2 (Finset.gcd_dvd hk) ℓ
  have hN : (3 ^ 2 * 5 ^ 2 * 63773 * 4782971 : ℕ) ≠ 0 := by norm_num
  have lowN : ∀ ℓ e, ℓ.Prime → ℓ ^ e ∣ (3 ^ 2 * 5 ^ 2 * 63773 * 4782971 : ℕ) →
      e ≤ (3 ^ 2 * 5 ^ 2 * 63773 * 4782971 : ℕ).factorization ℓ :=
    fun ℓ e hℓ h => (hℓ.pow_dvd_iff_le_factorization hN).1 h
  rw [← Nat.factorization_prime_le_iff_dvd hG hN]
  intro ℓ hℓ
  by_cases h3 : ℓ = 3
  · subst h3
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hv : padicValNat 3 ((4782975 : ℕ).choose 1594324) = 2 := by
      rw [padicValNat_choose (b := 15) (by norm_num)
        (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))]
      decide
    exact ((key 3 hℓ _ mem_band_k3).trans hv.le).trans (lowN 3 2 hℓ ⟨5 ^ 2 * 63773 * 4782971, by ring⟩)
  by_cases h5 : ℓ = 5
  · subst h5
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hv : padicValNat 5 ((4782975 : ℕ).choose 8) = 2 := by
      rw [padicValNat_choose (b := 10) (by norm_num)
        (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))]
      decide
    exact ((key 5 hℓ _ mem_band_8).trans hv.le).trans (lowN 5 2 hℓ ⟨3 ^ 2 * 63773 * 4782971, by ring⟩)
  by_cases h6 : ℓ = 63773
  · subst h6
    have : Fact (Nat.Prime 63773) := ⟨prime_63773⟩
    have hv : padicValNat 63773 ((4782975 : ℕ).choose 8) = 1 := by
      rw [padicValNat_choose (b := 2) (by norm_num)
        (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))]
      decide
    exact ((key _ hℓ _ mem_band_8).trans hv.le).trans (lowN _ 1 hℓ (by norm_num))
  by_cases hp : ℓ = 4782971
  · subst hp
    have : Fact (Nat.Prime 4782971) := ⟨prime_4782971⟩
    have hv : padicValNat 4782971 ((4782975 : ℕ).choose 8) = 1 := by
      rw [padicValNat_choose (b := 2) (by norm_num)
        (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))]
      decide
    exact ((key _ hℓ _ mem_band_8).trans hv.le).trans (lowN _ 1 hℓ (by norm_num))
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hbig : 4782975 < ℓ
  · have hv : padicValNat ℓ ((4782975 : ℕ).choose 8) = 0 := by
      rw [padicValNat_choose (b := 1) (by norm_num)
        (Nat.log_lt_of_lt_pow (by norm_num) (by simpa using hbig))]
      simp
    exact (key ℓ hℓ _ mem_band_8).trans (hv ▸ Nat.zero_le _)
  push Not at hbig
  have hm := mem_band_sub hℓ hbig h3 h5 h6 hp
  have hv : padicValNat ℓ ((4782975 : ℕ).choose (4782975 - ℓ ^ Nat.log ℓ 4782975)) = 0 := by
    rw [Nat.choose_symm (Nat.pow_log_le_self ℓ (by norm_num))]
    exact padicValNat_choose_pow_log hℓ (by norm_num)
  exact (key ℓ hℓ _ hm).trans (hv ▸ Nat.zero_le _)

theorem gcd_band_eq : band.gcd (Nat.choose 4782975) = 3 ^ 2 * 5 ^ 2 * 63773 * 4782971 :=
  Nat.dvd_antisymm gcd_dvd_three_n_p three_n_p_dvd

theorem gcd_B1_4782975 : (B1 4782975).gcd id = 3 ^ 2 * 5 ^ 2 * 63773 * 4782971 := by
  rw [gcd_B1_eq, gcdCoprimeBand_eq_band, gcd_band_eq]

theorem theorem_2 : Theorem_2 := by
  have hnp : ¬ IsPrimePow 4782975 := not_isPrimePow_near (by norm_num) le_rfl
  refine ⟨by norm_num, by norm_num, largestPrimePower_eq, prime_4782971, distinguishedPrime_eq, soule_eq,
    gcd_B1_4782975, by rw [distinguishedPrime_eq]; norm_num, by rw [distinguishedPrime_eq],
    ⟨by norm_num, ⟨2391487, by norm_num⟩, hnp, ?_⟩, ?_⟩
  · rw [gcd_B1_4782975, distinguishedPrime_eq]; norm_num
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    unfold delta
    rw [gcd_B1_4782975, distinguishedPrime_eq,
      show (3 ^ 2 * 5 ^ 2 * 63773 * 4782971 : ℕ) = 3 ^ 2 * 7625610239575 by norm_num,
      show (4782975 * 4782971 : ℕ) = 3 ^ 1 * 7625610239575 by norm_num,
      padicValNat.mul (by norm_num) (by norm_num), padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    norm_num

end LeanProofs.OCP.ChungGcdBand
