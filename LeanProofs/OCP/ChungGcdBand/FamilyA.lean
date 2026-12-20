import LeanProofs.OCP.ChungGcdBand.Tools

/-!
# Theorem 3 of chung-gcd-band (family `n = 3^s + 6`), new in this library

Follows the paper's proof: `p^e = 3^s + 2` by going down from `n`, then Lucas modulo `3` for
`n - 1 = 3^s + 3 + 2` leaves the indices `5`, `6`, `3^s + 1` in the band, each sharing a factor with
`n`. We write `3^s = 9X` with `X = 3^(s-2) = 81^u ≡ 1 (mod 40)`, so the congruences are linear.
-/

namespace LeanProofs.OCP.ChungGcdBand

theorem coprime_contra {n k d : ℕ} (hcop : Nat.Coprime n k) (hd : 1 < d) (hdn : d ∣ n)
    (hdk : d ∣ k) : False := by
  have := Nat.dvd_gcd hdn hdk
  rw [hcop] at this
  exact absurd (Nat.le_of_dvd one_pos this) (by omega)

theorem theorem_3 : Theorem_3 := by
  intro s hs hs4 hpp2 hnpp4
  obtain ⟨u, rfl⟩ : ∃ u, s = 4 * u + 2 := ⟨s / 4, by omega⟩
  have e : 3 ^ (4 * u + 2) = 9 * 3 ^ (4 * u) := by ring
  have hX40 : 3 ^ (4 * u) % 40 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  rw [e] at hpp2 hnpp4 ⊢
  generalize hX : 3 ^ (4 * u) = X at hX40 hpp2 hnpp4
  have hXpos : 1 ≤ X := by omega
  -- `n` is not a prime power, nor are `n - 1` and `n - 3`
  have hn : ¬ IsPrimePow (9 * X + 6) := by
    rw [show 9 * X + 6 = 3 * (3 * X + 2) by ring]
    exact not_isPrimePow_of_coprime_mul (by norm_num) (by omega)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega))
  have hn1 : ¬ IsPrimePow (9 * X + 5) := by
    rw [show 9 * X + 5 = 2 * ((9 * X + 5) / 2) by omega]
    exact not_isPrimePow_of_coprime_mul (by norm_num) (by omega)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  have hn3 : ¬ IsPrimePow (9 * X + 3) := by
    rw [show 9 * X + 3 = 3 * (3 * X + 1) by ring]
    exact not_isPrimePow_of_coprime_mul (by norm_num) (by omega)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega))
  -- `p^e = 3^s + 2`
  obtain ⟨hpp, hle, hmax⟩ := largestPrimePower_spec (n := 9 * X + 6) (by omega)
  have hlpp : largestPrimePower (9 * X + 6) = 9 * X + 2 := by
    refine le_antisymm ?_ (hmax _ (by omega) hpp2)
    by_contra hc
    push Not at hc
    have : largestPrimePower (9 * X + 6) = 9 * X + 3 ∨ largestPrimePower (9 * X + 6) = 9 * X + 4 ∨
        largestPrimePower (9 * X + 6) = 9 * X + 5 ∨ largestPrimePower (9 * X + 6) = 9 * X + 6 := by
      omega
    rcases this with h | h | h | h <;> rw [h] at hpp <;> contradiction
  have hsoule : soule (9 * X + 6) = 4 := by unfold soule; rw [hlpp]; omega
  have hp3 : ¬ 3 ∣ distinguishedPrime (9 * X + 6) := by
    unfold distinguishedPrime; rw [hlpp]; exact minFac_ne_three_of_not_dvd (by omega)
  have hval : padicValNat 3 ((9 * X + 6) * distinguishedPrime (9 * X + 6)) = 1 := by
    rw [show (9 * X + 6) * distinguishedPrime (9 * X + 6) =
      3 * ((3 * X + 2) * distinguishedPrime (9 * X + 6)) by ring]
    refine padicValNat_three_mul fun h => ?_
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
    · omega
    · exact hp3 h
  -- `9` divides every member of `B₁(n)`
  have h9 : ∀ x ∈ B1 (9 * X + 6), 9 ∣ x := by
    intro x hx
    unfold B1 at hx
    rw [hsoule, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk
    obtain ⟨⟨hlo, hhi⟩, hcop⟩ := hk
    refine nine_dvd_of_three_dvd (n := 9 * X + 5) (by omega) (by omega) hcop ?_
    by_contra h3
    rw [show 9 * X + 5 = 3 * (3 * X + 1) + 2 by ring, lucas_step (by norm_num)] at h3
    have h3' : ¬ 3 ∣ (3 * X + 1).choose ((k - 1) / 3) := fun h => h3 (h.mul_left _)
    rw [lucas_step (by norm_num)] at h3'
    have hd : (k - 1) / 3 % 3 ≤ 1 := by
      by_contra hd
      exact h3' (by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact dvd_zero 3)
    have h3'' : ¬ 3 ∣ X.choose ((k - 1) / 3 / 3) := fun h => h3' (h.mul_left _)
    rw [← hX] at h3''
    rcases eq_of_not_dvd_choose_pow h3'' with h0 | h0
    · -- `k = 5` or `k = 6`
      have : k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl
      · exact coprime_contra hcop (by norm_num : 1 < 5) (by omega) (dvd_refl 5)
      · exact coprime_contra hcop (by norm_num : 1 < 3) (by omega) (by norm_num)
    · -- `k = 3^s + 1`
      rw [hX] at h0
      exact coprime_contra hcop (by norm_num : 1 < 5) (by omega) (by omega)
  refine ⟨⟨(9 * X + 5) / 2, by omega⟩, hn, h9, hval, fun heq => ?_⟩
  have hg : 9 ∣ (B1 (9 * X + 6)).gcd id := Finset.dvd_gcd fun x hx => h9 x hx
  rw [heq] at hg
  have : (9 * X + 6) * distinguishedPrime (9 * X + 6) =
      3 * ((3 * X + 2) * distinguishedPrime (9 * X + 6)) := by ring
  rw [this] at hg
  have h3 : 3 ∣ (3 * X + 2) * distinguishedPrime (9 * X + 6) := by omega
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
  · omega
  · exact hp3 h

end LeanProofs.OCP.ChungGcdBand
