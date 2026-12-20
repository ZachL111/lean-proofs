import LeanProofs.OCP.ChungGcdBand.FamilyA

/-!
# Theorem 4 of chung-gcd-band (family `n = 3^(r+15) + 3^r + 3`), new in this library

Follows the paper's proof. Writing `r = 84v + 6` and `Y = 3^(84v) ≡ 1 (mod 1720)`, we have
`3^r = 729Y`, `3^s = 3^21 Y` and `n = 10460353932 Y + 3`, so all congruences modulo `3, 5, 8, 43`
are linear in `Y`. Lucas modulo `3` for `n - 1 = 3·3^(r-1)(3^15 + 1) + 2` gives the twelve indices.
-/

namespace LeanProofs.OCP.ChungGcdBand

theorem theorem_4 : Theorem_4 := by
  intro r hr hr84 hm
  obtain ⟨v, rfl⟩ : ∃ v, r = 84 * v + 6 := ⟨r / 84, by omega⟩
  have eS : 3 ^ (84 * v + 6 + 15) = 10460353203 * 3 ^ (84 * v) := by ring
  have er : 3 ^ (84 * v + 6) = 729 * 3 ^ (84 * v) := by ring
  have eS1 : 3 ^ (84 * v + 6 + 15 + 1) = 31381059609 * 3 ^ (84 * v) := by ring
  have eZ : 3 ^ (84 * v + 5) = 243 * 3 ^ (84 * v) := by ring
  have hY : 3 ^ (84 * v) % 1720 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  -- the exponent `s = r + 15` is kept for the argument about `p ≠ 3`
  have hnot3pow : ∀ e, ¬ (3 ^ (84 * v + 6 + 15) < 3 ^ e ∧
      3 ^ e ≤ 3 ^ (84 * v + 6 + 15) + 3 ^ (84 * v + 6) + 3) := by
    rintro e ⟨h1, h2⟩
    have h3 : 3 ^ e < 3 ^ (84 * v + 6 + 15 + 1) := by rw [eS1]; rw [eS, er] at h2; omega
    have a := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1 h1
    have b := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1 h3
    omega
  rw [eS, er] at hm hnot3pow ⊢
  generalize hYd : 3 ^ (84 * v) = Y at hY hm hnot3pow eZ
  have hYpos : 1 ≤ Y := by omega
  have hn : ¬ IsPrimePow (10460353203 * Y + 729 * Y + 3) := by
    rw [show 10460353203 * Y + 729 * Y + 3 = 3 * (3486784644 * Y + 1) by ring]
    exact not_isPrimePow_of_coprime_mul (by norm_num) (by omega)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega))
  have hn1 : ¬ IsPrimePow (10460353203 * Y + 729 * Y + 2) := by
    rw [show 10460353203 * Y + 729 * Y + 2 = 2 * (5230176966 * Y + 1) by ring]
    exact not_isPrimePow_of_coprime_mul (by norm_num) (by omega)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  set n := 10460353203 * Y + 729 * Y + 3 with hndef
  obtain ⟨hpp, hle, hmax⟩ := largestPrimePower_spec (n := n) (by omega)
  obtain ⟨m, hm1, hm2, hmpp⟩ := hm
  have hlo : 10460353203 * Y < largestPrimePower n := lt_of_lt_of_le hm1 (hmax m hm2 hmpp)
  have hhi : largestPrimePower n ≤ n - 2 := by
    rcases (show largestPrimePower n = n ∨ largestPrimePower n = n - 1 ∨
      largestPrimePower n ≤ n - 2 by omega) with h | h | h
    · rw [h] at hpp; exact absurd hpp hn
    · rw [h, show n - 1 = 10460353203 * Y + 729 * Y + 2 by omega] at hpp; exact absurd hpp hn1
    · exact h
  have hp3 : ¬ 3 ∣ distinguishedPrime n := by
    unfold distinguishedPrime
    intro h3
    obtain ⟨q, e, hq, he, hqe⟩ := isPrimePow_nat_iff _ |>.1 hpp
    rw [← hqe, Nat.Prime.pow_minFac hq he.ne'] at h3
    have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h3).symm
    subst hq3
    exact hnot3pow e ⟨hqe ▸ hlo, hqe ▸ hle⟩
  have hval : padicValNat 3 (n * distinguishedPrime n) = 1 := by
    rw [show n * distinguishedPrime n = 3 * ((3486784644 * Y + 1) * distinguishedPrime n) by
      rw [hndef]; ring]
    refine padicValNat_three_mul fun h => ?_
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
    · omega
    · exact hp3 h
  have h9 : ∀ x ∈ B1 n, 9 ∣ x := by
    intro x hx
    unfold B1 soule at hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk
    obtain ⟨⟨hklo, hkhi⟩, hcop⟩ := hk
    rw [show n - (n - largestPrimePower n) = largestPrimePower n by omega] at hkhi
    rw [show n = (10460353203 * Y + 729 * Y + 2) + 1 by omega] at hcop ⊢
    refine nine_dvd_of_three_dvd (by omega) (by omega) hcop ?_
    by_contra h3
    rw [show 10460353203 * Y + 729 * Y + 2 = 3 * (3 ^ (84 * v + 5) * 14348908) + 2 by
      rw [eZ]; ring, lucas_step (by norm_num)] at h3
    have h3' : ¬ 3 ∣ (3 ^ (84 * v + 5) * 14348908).choose ((k - 1) / 3) :=
      fun h => h3 (h.mul_left _)
    obtain ⟨hdvd, h4⟩ := not_dvd_choose_pow_mul _ _ h3'
    rw [eZ] at hdvd h4
    obtain ⟨i, hi⟩ := hdvd
    rw [hi, Nat.mul_div_cancel_left _ (by omega),
      show (14348908 : ℕ) = 3 * 3 ^ 14 + 1 by norm_num, lucas_step (by norm_num)] at h4
    have hd : i % 3 ≤ 1 := by
      by_contra hd
      exact h4 (by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact dvd_zero 3)
    have h5 : ¬ 3 ∣ (3 ^ 14).choose (i / 3) := fun h => h4 (h.mul_left _)
    have hi' : i = 0 ∨ i = 1 ∨ i = 14348907 ∨ i = 14348908 := by
      rcases eq_of_not_dvd_choose_pow h5 with h | h
      · omega
      · rw [show (3 : ℕ) ^ 14 = 4782969 by norm_num] at h; omega
    have hj : (k - 1) % 3 ≤ 2 := by omega
    rcases hi' with rfl | rfl | rfl | rfl
    · -- `k = 3`
      exact coprime_contra hcop (by norm_num : 1 < 3) (by omega) (by omega)
    · -- `k ∈ {3^r + 1, 3^r + 2, 3^r + 3}`
      rcases (show k = 729 * Y + 1 ∨ k = 729 * Y + 2 ∨ k = 729 * Y + 3 by omega) with h | h | h
      · exact coprime_contra hcop (by norm_num : 1 < 5) (by omega) (by omega)
      · exact coprime_contra hcop (by norm_num : 1 < 43) (by omega) (by omega)
      · exact coprime_contra hcop (by norm_num : 1 < 3) (by omega) (by omega)
    · -- `k ∈ {3^s + 1, 3^s + 2, 3^s + 3}`
      rcases (show k = 10460353203 * Y + 1 ∨ k = 10460353203 * Y + 2 ∨
        k = 10460353203 * Y + 3 by omega) with h | h | h
      · exact coprime_contra hcop (by norm_num : 1 < 43) (by omega) (by omega)
      · exact coprime_contra hcop (by norm_num : 1 < 5) (by omega) (by omega)
      · exact coprime_contra hcop (by norm_num : 1 < 3) (by omega) (by omega)
    · -- `k ≥ n - 2 ≥ p^e`, outside the band
      omega
  refine ⟨⟨(n - 1) / 2, by omega⟩, hn, h9, hval, fun heq => ?_⟩
  have hg : 9 ∣ (B1 n).gcd id := Finset.dvd_gcd fun x hx => h9 x hx
  rw [heq, show n * distinguishedPrime n = 3 * ((3486784644 * Y + 1) * distinguishedPrime n) by
      rw [hndef]; ring] at hg
  have h3 : 3 ∣ (3486784644 * Y + 1) * distinguishedPrime n := by omega
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
  · omega
  · exact hp3 h

end LeanProofs.OCP.ChungGcdBand
