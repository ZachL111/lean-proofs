import LeanProofs.Common.OddWeird.Basic

/-!
# Lemma 2 of `erdos470-i/structure` (the prime cutoff)

`cutoff`: suppose `m ≥ 315` is odd with least prime `3`, `0.96 m ≤ s(m) < m`, and `m` has the interval at `3`.
For any prime `p ∤ m` with `5 ≤ p ≤ s(m) - 5`, `m p^a` has the interval at `3` for every `a ≥ 1`.

Proof (following the paper, with the case split written out): put `s = s(m)`, `b = m p^a` with interval at `3`
and `t = s(b) ≥ s`. By the decomposition `𝒫(m p^{a+1}) = 𝒟(m) + p 𝒫(b)`, the sums `u + p x` with
`u ∈ [3, s-3] ∪ (m + [3, s-3])` and `x ∈ {0, 1} ∪ [3, t-3]` are available. They cover `[3, Σ - 3p - 3]`
where `Σ = s(m p^{a+1}) = s + m + p t`; complementation covers the rest. The hypotheses "odd", "least prime 3"
and `p ≥ 5` are not needed by this argument.
-/

namespace LeanProofs.OddWeird

open Finset

/-- The inductive step of the cutoff lemma. -/
theorem cutoff_step {m p a : ℕ} (hm : 315 ≤ m) (hs96 : 96 * m ≤ 100 * properSum m) (hsm : properSum m < m)
    (hmI : HasIntervalAt 3 m) (hp : p.Prime) (hpm : ¬ p ∣ m) (hps : p + 5 ≤ properSum m)
    (hb : HasIntervalAt 3 (m * p ^ a)) : HasIntervalAt 3 (m * p ^ (a + 1)) := by
  have hm0 : 0 < m := by omega
  have hp0 : 0 < p := hp.pos
  set s := properSum m with hsdef
  set b := m * p ^ a with hbdef
  set t := properSum b with htdef
  have hb1 : 1 < b := by
    have : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp0
    rw [hbdef]; nlinarith
  have hts : s ≤ t := by
    have := mul_properSum_le hm0 (pow_pos hp0 a)
    rw [htdef, hbdef, mul_comm m]
    calc s ≤ p ^ a * s := Nat.le_mul_of_pos_left _ (pow_pos hp0 a)
      _ ≤ properSum (p ^ a * m) := this
  have hs302 : 302 ≤ s := by omega
  -- the decomposition and the total
  have hdec := properDivisors_mul_pow_succ (a := a) hp hpm hm0
  have hdis := disjoint_properDivisors_mul_pow_succ (a := a) hpm
  have hSig : properSum (m * p ^ (a + 1)) = (s + m) + p * t := by
    unfold properSum
    rw [hdec, sum_union hdis, sum_image_mul hp0, Nat.sum_divisors_eq_sum_properDivisors_add_self]; rfl
  have hmem : ∀ u x, u ∈ sums m.divisors → x ∈ ppSums b → u + p * x ∈ ppSums (m * p ^ (a + 1)) := by
    intro u x hu hx
    unfold ppSums; rw [hdec]
    refine add_mem_sums_union hdis hu ?_
    rw [sums_image_mul hp0]; exact mem_image.2 ⟨x, hx, rfl⟩
  have hdivs : m.divisors = insert m m.properDivisors := (Nat.insert_self_properDivisors hm0.ne').symm
  have hD1 : ∀ u, 3 ≤ u → u + 3 ≤ s → u ∈ sums m.divisors := fun u h1 h2 =>
    sums_mono Nat.properDivisors_subset_divisors (hmI u h1 h2)
  have hD2 : ∀ u, 3 ≤ u → u + 3 ≤ s → m + u ∈ sums m.divisors := by
    intro u h1 h2
    rw [hdivs, mem_sums_insert Nat.self_notMem_properDivisors]
    exact Or.inr ⟨by omega, by simpa [ppSums] using hmI u h1 h2⟩
  have hX0 : 0 ∈ ppSums b := zero_mem_sums _
  have hX1 : 1 ∈ ppSums b := one_mem_ppSums hb1
  have hXI : ∀ x, 3 ≤ x → x + 3 ≤ t → x ∈ ppSums b := hb
  -- region A: `[3, p + s - 3]` with `x ∈ {0, 1}`
  have RA : ∀ y, 3 ≤ y → y + 3 ≤ p + s → ∃ u x, 3 ≤ u ∧ u + 3 ≤ s ∧ x ∈ ppSums b ∧ u + p * x = y := by
    intro y h1 h2
    by_cases h : y + 3 ≤ s
    · exact ⟨y, 0, h1, h, hX0, by simp⟩
    · exact ⟨y - p, 1, by omega, by omega, hX1, by omega⟩
  -- region B: `[3p + 3, p(t-3) + s - 3]` with `x ∈ [3, t-3]`
  have hpt3 : p * (t - 3) + p * 3 = p * t := by rw [← mul_add]; congr 1; omega
  have RB : ∀ y, 3 * p + 3 ≤ y → y + 3 ≤ p * (t - 3) + s →
      ∃ u x, 3 ≤ u ∧ u + 3 ≤ s ∧ x ∈ ppSums b ∧ u + p * x = y := by
    intro y h1 h2
    have hdm := Nat.div_add_mod (y - 3) p
    have hmod := Nat.mod_lt (y - 3) hp0
    set x := (y - 3) / p
    set r := (y - 3) % p
    have hx3 : 3 ≤ x := by
      by_contra h
      have : x ≤ 2 := by omega
      have : p * x ≤ p * 2 := Nat.mul_le_mul_left p this
      omega
    by_cases hxt : x + 3 ≤ t
    · exact ⟨r + 3, x, by omega, by omega, hXI x hx3 hxt, by omega⟩
    · -- take `x = t - 3`
      have : p * (t - 3) ≤ p * x := Nat.mul_le_mul_left p (by omega)
      exact ⟨y - p * (t - 3), t - 3, by omega, by omega, hXI (t - 3) (by omega) (by omega), by omega⟩
  -- the lower part `[3, Σ - 3p - 3]`
  have low : ∀ y, 3 ≤ y → y + 3 * p + 3 ≤ (s + m) + p * t → y ∈ ppSums (m * p ^ (a + 1)) := by
    intro y h1 h2
    have hpt : p * s ≤ p * t := Nat.mul_le_mul_left p hts
    have hp302 : p * 302 ≤ p * s := Nat.mul_le_mul_left p hs302
    have h2s : 2 * s ≤ p * s := Nat.mul_le_mul_right s hp.two_le
    by_cases hA : y + 3 ≤ p + s
    · obtain ⟨u, x, hu1, hu2, hx, rfl⟩ := RA y h1 hA
      exact hmem u x (hD1 u hu1 hu2) hx
    by_cases hB1 : 3 * p + 3 ≤ y
    · by_cases hB2 : y + 3 ≤ p * (t - 3) + s
      · obtain ⟨u, x, hu1, hu2, hx, rfl⟩ := RB y hB1 hB2
        exact hmem u x (hD1 u hu1 hu2) hx
      · -- `y - m` lies in region B
        obtain ⟨u, x, hu1, hu2, hx, hux⟩ := RB (y - m) (by omega) (by omega)
        have := hmem (m + u) x (hD2 u hu1 hu2) hx
        rwa [show m + u + p * x = y by omega] at this
    · -- the gap region of the paper's second case: `y - m` lies in region A
      have h2p : s ≤ 2 * p + 4 := by omega
      obtain ⟨u, x, hu1, hu2, hx, hux⟩ := RA (y - m) (by omega) (by omega)
      have := hmem (m + u) x (hD2 u hu1 hu2) hx
      rwa [show m + u + p * x = y by omega] at this
  -- complementation
  intro y h1 h2
  rw [hSig] at h2
  by_cases h : y + 3 * p + 3 ≤ (s + m) + p * t
  · exact low y h1 h
  · have hpt : p * s ≤ p * t := Nat.mul_le_mul_left p hts
    have hp302 : p * 302 ≤ p * s := Nat.mul_le_mul_left p hs302
    have hy' := low ((s + m) + p * t - y) (by omega) (by omega)
    have := ppSums_compl hy'
    rw [hSig] at this
    rwa [show (s + m) + p * t - ((s + m) + p * t - y) = y by omega] at this

/-- **Lemma 2 of `erdos470-i/structure`** (the prime cutoff), in the core's notation. -/
theorem cutoff {m p : ℕ} (hm : 315 ≤ m) (hs96 : 96 * m ≤ 100 * properSum m) (hsm : properSum m < m)
    (hmI : HasIntervalAt 3 m) (hp : p.Prime) (hpm : ¬ p ∣ m) (hps : p + 5 ≤ properSum m) :
    ∀ a, HasIntervalAt 3 (m * p ^ a) := by
  intro a
  induction a with
  | zero => simpa using hmI
  | succ a ih => exact cutoff_step hm hs96 hsm hmI hp hpm hps ih

end LeanProofs.OddWeird
