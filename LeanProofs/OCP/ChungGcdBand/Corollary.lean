import LeanProofs.OCP.ChungGcdBand.FamilyB
import LeanProofs.Debts.PNTPrimeBetween
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Corollary 5 of chung-gcd-band, new in this library

The least member `n = 3^21 + 3^6 + 3 = 10460353935` of the family of Theorem 4: `p^e = 3^21 + 670` is
prime (kernel-checked by `norm_num`) and each of the 62 integers above it up to `n` is the product
of two coprime factors greater than `1`. The infinitude follows from Theorem 4 and the debt
`LeanProofs.Debts.PNTPrimeBetween.prime_between` (a prime in `(x, (1 + 3^-15) x)` for large `x`),
exactly as in the paper's proof.
-/

namespace LeanProofs.OCP.ChungGcdBand

set_option maxRecDepth 200000 in
theorem prime_10460353873 : Nat.Prime 10460353873 := by norm_num

theorem split_np {m a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : Nat.Coprime a b) (hm : m = a * b) :
    ¬ IsPrimePow m := hm ▸ not_isPrimePow_of_coprime_mul ha hb hab

theorem not_isPrimePow_above {m : ℕ} (h1 : 10460353874 ≤ m) (h2 : m ≤ 10460353935) :
    ¬ IsPrimePow m := by
  interval_cases m
  · exact split_np (a := 2) (b := 5230176937) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 3) (b := 3486784625) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 4) (b := 2615088469) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 1531) (b := 6832367) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176939) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 19) (b := 550544941) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 8) (b := 1307544235) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 3) (b := 3486784627) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176941) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 7) (b := 1494336269) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 4) (b := 2615088471) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 5) (b := 2092070777) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176943) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 9) (b := 1162261543) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 32) (b := 326886059) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 457) (b := 22889177) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176945) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 13) (b := 804642607) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 4) (b := 2615088473) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 3) (b := 3486784631) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176947) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 5) (b := 2092070779) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 8) (b := 1307544237) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 7) (b := 1494336271) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176949) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 3) (b := 3486784633) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 4) (b := 2615088475) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 31) (b := 337430771) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176951) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 41) (b := 255130583) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 16) (b := 653772119) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 27) (b := 387420515) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176953) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 211) (b := 49575137) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 4) (b := 2615088477) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 8641) (b := 1210549) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176955) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 3) (b := 3486784637) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 8) (b := 1307544239) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 631) (b := 16577423) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176957) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 5) (b := 2092070783) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 4) (b := 2615088479) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 3) (b := 3486784639) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176959) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 107) (b := 97760317) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 128) (b := 81721515) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 12799) (b := 817279) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176961) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 9) (b := 1162261547) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 4) (b := 2615088481) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 25) (b := 418414157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176963) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 46853) (b := 223259) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 8) (b := 1307544241) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 3) (b := 3486784643) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176965) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 23) (b := 454797997) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 4) (b := 2615088483) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 757) (b := 13818169) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 2) (b := 5230176967) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact split_np (a := 3) (b := 3486784645) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem largestPrimePower_10460353935 : largestPrimePower 10460353935 = 10460353873 := by
  obtain ⟨hpp, hle, hmax⟩ := largestPrimePower_spec (n := 10460353935) (by norm_num)
  refine le_antisymm ?_ (hmax _ (by norm_num) prime_10460353873.isPrimePow)
  by_contra hc
  push Not at hc
  exact not_isPrimePow_above (by omega) hle hpp

/-- The explicit part of Corollary 5 (no debt). -/
theorem corollary_5_least :
    (3 : ℕ) ^ 21 + 3 ^ 6 + 3 = 10460353935 ∧
    largestPrimePower 10460353935 = 3 ^ 21 + 670 ∧ (3 : ℕ) ^ 21 + 670 = 10460353873 ∧
    Nat.Prime 10460353873 :=
  ⟨by norm_num, by rw [largestPrimePower_10460353935]; norm_num, by norm_num, prime_10460353873⟩

/-- Members of the family of Theorem 4 are counterexamples. -/
theorem family_mem (v : ℕ)
    (h : ∃ m : ℕ, 3 ^ (84 * v + 6 + 15) < m ∧ m ≤ 3 ^ (84 * v + 6 + 15) + 3 ^ (84 * v + 6) + 3 ∧
      IsPrimePow m) :
    3 ^ (84 * v + 6 + 15) + 3 ^ (84 * v + 6) + 3 ∈
      {n : ℕ | 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ (B1 n).gcd id ≠ n * distinguishedPrime n} := by
  obtain ⟨h1, h2, -, -, h5⟩ := theorem_4 (84 * v + 6) (by omega) (by omega) h
  exact ⟨Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 3 _), h1, h2, h5⟩

open Filter in
theorem corollary_5 : LeanProofs.Debts.PNTPrimeBetween.prime_between → Corollary_5 := by
  intro hpnt
  refine ⟨?_, corollary_5_least⟩
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  have hε : (0 : ℝ) < 1 / 3 ^ 15 := by positivity
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hpnt hε)
  set v := N + ⌈a⌉₊ with hv
  have hbig : v < 3 ^ (84 * v + 6 + 15) :=
    lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by norm_num : 1 < 3))
  have hxa : a ≤ ((3 : ℕ) ^ (84 * v + 6 + 15) : ℝ) := by
    calc a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      _ ≤ (v : ℝ) := by exact_mod_cast (by omega : ⌈a⌉₊ ≤ v)
      _ ≤ _ := by exact_mod_cast hbig.le
  obtain ⟨p, hp, hp1, hp2⟩ := ha _ hxa
  have hp1' : 3 ^ (84 * v + 6 + 15) < p := by exact_mod_cast hp1
  have hp2' : p < 3 ^ (84 * v + 6 + 15) + 3 ^ (84 * v + 6) := by
    have e : (1 + 1 / 3 ^ 15 : ℝ) * ((3 : ℕ) ^ (84 * v + 6 + 15) : ℝ) =
        ((3 ^ (84 * v + 6 + 15) + 3 ^ (84 * v + 6) : ℕ) : ℝ) := by
      push_cast
      rw [show 84 * v + 6 + 15 = (84 * v + 6) + 15 by ring, pow_add]
      field_simp
    rw [e] at hp2
    exact_mod_cast hp2
  refine ⟨_, family_mem v ⟨p, hp1', by omega, hp.isPrimePow⟩, by omega⟩

end LeanProofs.OCP.ChungGcdBand
