import LeanProofs.Common.OddWeird.Basic

/-!
# General steps of the proof of Lemma 3 of `erdos470-i/structure`

* `seed_gapP_le`: "When the interval at `B` holds ... and `G(m) ≤ 6`, any multiple retaining that interval
  with its new proper sum also has gap at most six" (start of Section 3): a set of sums with gaps at most six
  up to `B`, the interval `[B, s - B]`, and complementation give `G ≤ 6`.
* `seed_step`: the exponent induction of Lemma 3: if `m = b₀ r^e` has the interval at `B` and `G(m) ≤ 6`, the
  subset sums of some divisors of `b₀` meet every residue modulo `r` with representatives at most `V`,
  `rB + V ≤ s(m) - B + 1` and `σ(b₀) ≤ r(s(m) - 2B) + 1`, then `m r` has the interval at `B` and `G(mr) ≤ 6`.
* `seed_mem_hp`, `seed_mem_hpq`, `seed_properSum_hpq`: the layers of `𝒫(hpq)` and its total.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

theorem seed_ppSums_mono {m k : ℕ} (hm : 0 < m) (hk : 0 < k) : ppSums m ⊆ ppSums (m * k) := by
  apply sums_mono
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  refine ⟨dvd_trans hd.1 (Dvd.intro k rfl), lt_of_lt_of_le hd.2 ?_⟩
  exact Nat.le_mul_of_pos_right m hk

theorem seed_properSum_mono {m k : ℕ} (hm : 0 < m) (hk : 0 < k) : properSum m ≤ properSum (m * k) := by
  have := mul_properSum_le hm hk
  rw [mul_comm k m] at this
  exact le_trans (Nat.le_mul_of_pos_left _ hk) this

/-- Gaps at most six from the interval at `B`, a subset of sums with gaps at most six up to `B`, and
complementation. -/
theorem seed_gapP_le {n B top : ℕ} {S0 : Finset ℕ} (hI : HasIntervalAt B n) (hS0 : S0 ⊆ ppSums n)
    (hg : GapAll S0 top 6) (htop : B ≤ top) : gapP n ≤ 6 := by
  rw [gapP_le_iff]
  intro y hy
  set s := properSum n
  by_cases h1 : y < B
  · obtain ⟨z, hz, h2, h3⟩ := hg y (by omega)
    exact ⟨z, hS0 hz, h2, h3⟩
  · by_cases h2 : y + 1 + B ≤ s
    · exact ⟨y + 1, hI (y + 1) (by omega) (by omega), by omega, by omega⟩
    · -- reflect: look for a sum `e < s - y` with `e ≥ s - y - 6`
      by_cases h3 : 7 ≤ s - y
      · obtain ⟨e, he, h4, h5⟩ := hg (s - y - 7) (by omega)
        have heS := hS0 he
        have hes : e ≤ s := le_properSum_of_mem heS
        exact ⟨s - e, ppSums_compl heS, by omega, by omega⟩
      · exact ⟨s - 0, ppSums_compl (zero_mem_sums _), by omega, by omega⟩

/-- The total of `𝒫(b r^{e+1})`: `s(b r^{e+1}) = σ(b) + r s(b r^e)`. -/
theorem seed_properSum_succ {b r e : ℕ} (hr : r.Prime) (hrb : ¬ r ∣ b) (hb : 0 < b) :
    properSum (b * r ^ (e + 1)) = (∑ i ∈ b.divisors, i) + r * properSum (b * r ^ e) := by
  unfold properSum
  rw [properDivisors_mul_pow_succ hr hrb hb, sum_union (disjoint_properDivisors_mul_pow_succ hrb),
    sum_image_mul hr.pos]

theorem seed_mem_succ {b r e u x : ℕ} (hr : r.Prime) (hrb : ¬ r ∣ b) (hb : 0 < b)
    (hu : u ∈ sums b.divisors) (hx : x ∈ ppSums (b * r ^ e)) : u + r * x ∈ ppSums (b * r ^ (e + 1)) := by
  unfold ppSums
  rw [properDivisors_mul_pow_succ hr hrb hb]
  refine add_mem_sums_union (disjoint_properDivisors_mul_pow_succ hrb) hu ?_
  rw [sums_image_mul hr.pos]
  exact mem_image.2 ⟨x, hx, rfl⟩

/-- The exponent induction of Lemma 3. -/
theorem seed_step {b0 r e B : ℕ} {W : Finset ℕ} (hr : r.Prime) (hrb : ¬ r ∣ b0) (hb0 : 0 < b0)
    (hW : W ⊆ b0.divisors) (hres : ∀ y, ∃ d ∈ sums W, d % r = y % r)
    (hI : HasIntervalAt B (b0 * r ^ e)) (hG : gapP (b0 * r ^ e) ≤ 6)
    (h1 : r * B + (∑ i ∈ W, i) + B ≤ properSum (b0 * r ^ e) + 1)
    (h2 : (∑ i ∈ b0.divisors, i) + 2 * (r * B) ≤ r * properSum (b0 * r ^ e) + 1) :
    HasIntervalAt B (b0 * r ^ (e + 1)) ∧ gapP (b0 * r ^ (e + 1)) ≤ 6 := by
  have hr0 := hr.pos
  set m := b0 * r ^ e with hm
  have hrB : B ≤ r * B := Nat.le_mul_of_pos_left B hr0
  have hm0 : 0 < m := Nat.mul_pos hb0 (pow_pos hr0 e)
  have hmr : b0 * r ^ (e + 1) = m * r := by rw [hm, pow_succ, mul_assoc]
  set s := properSum m with hs
  have hs' := seed_properSum_succ (e := e) hr hrb hb0
  rw [← hm, ← hs] at hs'
  set V := ∑ i ∈ W, i
  set σ0 := ∑ i ∈ b0.divisors, i
  have hsub : ppSums m ⊆ ppSums (b0 * r ^ (e + 1)) := by rw [hmr]; exact seed_ppSums_mono hm0 hr0
  -- the lower part `[B, r (s - B)]`
  have hlow : ∀ z, B ≤ z → z + r * B ≤ r * s → z ∈ ppSums (b0 * r ^ (e + 1)) := by
    intro z hz1 hz2
    by_cases hA : z + B ≤ s
    · exact hsub (hI z hz1 hA)
    · obtain ⟨d, hd, hdz⟩ := hres z
      have hdV : d ≤ V := le_total_of_mem_sums hd
      have hdz' : d ≤ z := by omega
      have hdvd : r ∣ z - d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hdz.symm)
      obtain ⟨k, hk⟩ := hdvd
      have hk1 : B ≤ k := by
        apply Nat.le_of_mul_le_mul_left _ hr0
        omega
      have hk2 : k + B ≤ s := by
        apply Nat.le_of_mul_le_mul_left _ hr0
        rw [mul_add]
        omega
      have hz : z = d + r * k := by omega
      rw [hz]
      exact seed_mem_succ hr hrb hb0 (sums_mono hW hd) (hI k hk1 hk2)
  have hint : HasIntervalAt B (b0 * r ^ (e + 1)) := by
    intro y hy1 hy2
    rw [hs'] at hy2
    by_cases hC : y + r * B ≤ r * s
    · exact hlow y hy1 hC
    · obtain ⟨z, hzdef⟩ : ∃ z, z + y = σ0 + r * s := ⟨σ0 + r * s - y, by omega⟩
      have hz := hlow z (by omega) (by omega)
      have := ppSums_compl hz
      rwa [hs', show σ0 + r * s - z = y by omega] at this
  refine ⟨hint, seed_gapP_le hint hsub (gapP_le_iff.1 hG) ?_⟩
  omega

end LeanProofs.OCP.Erdos470IStructure
