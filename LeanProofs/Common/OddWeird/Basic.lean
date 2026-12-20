import LeanProofs.Common.Weird
import LeanProofs.Common.OddWeird.Sums
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Erdős 470(i) core: proper divisor sums, the interval condition, the gap `G`

Definitions of `erdos470-i/arithmetic` (Section 1 and 2) and `erdos470-i/structure` (Section 2):

* `properSum n` is `L(n) = σ(n) - n` (the structure papers write `s(n)`);
* `ppSums n` is `𝒫(n)`, the subset sums of the distinct proper divisors of `n` (as a `Finset`; equal to
  `LeanProofs.subsetSums n` as a set, `mem_ppSums_iff`);
* `gapP n` is `G(m)`, the largest difference between successive elements of `𝒫(m)`;
* `marginT B m` is `T(m) = L(m) - 2B + 1` (an integer);
* `IntervalCond B m` is condition (1) of `erdos470-i/arithmetic`:
  `[B, L(m) - B] ∩ ℤ ⊆ 𝒫(m)` and `T(m) ≥ m/2`;
* `HasIntervalAt B m` is "`m` has the interval at `B`" of the structure papers: `[B, s(m) - B] ⊆ 𝒫(m)`;
* `Step B m p` is the pair of inequalities (2) of `erdos470-i/arithmetic` for the prime `p`, where `m = p^a A`
  with `p ∤ A`: `p^{a+1} G(A) ≤ T(m)` and `2 p L(A) ≥ A`;
* `PersistHyp m p` is the hypothesis of Lemma 3 there: `L(A)/A ≥ 1/3` if `p ≠ 3`, `L(A)/A ≥ 1/5` if `p = 3`.

Intervals of integers `[x, y]` with `y < x` are empty, so "`[B, L - B] ⊆ S`" is written
`∀ y, B ≤ y → y + B ≤ L → y ∈ S` (`IntervalIn`), with no truncated subtraction.
-/

namespace LeanProofs.OddWeird

open Finset ArithmeticFunction

/-- `L(n) = σ(n) - n`, the sum of the proper divisors of `n` (`s(n)` in the structure papers). -/
def properSum (n : ℕ) : ℕ := ∑ i ∈ n.properDivisors, i

/-- `𝒫(n)`: the subset sums of the distinct proper positive divisors of `n`, including `0`. -/
def ppSums (n : ℕ) : Finset ℕ := sums n.properDivisors

/-- `G(n)`: the largest difference between successive elements of `𝒫(n)`. -/
def gapP (n : ℕ) : ℕ := maxGap (ppSums n)

/-- `T(m) = L(m) - 2B + 1`. -/
def marginT (B m : ℕ) : ℤ := (properSum m : ℤ) - 2 * B + 1

/-- Condition (1) of `erdos470-i/arithmetic`: `[B, L(m) - B] ∩ ℤ ⊆ 𝒫(m)` and `T(m) ≥ m/2`. -/
def IntervalCond (B m : ℕ) : Prop := IntervalIn (ppSums m) B (properSum m) ∧ (m : ℤ) ≤ 2 * marginT B m

/-- `m` has the interval at `B`: `[B, s(m) - B] ⊆ 𝒫(m)` (structure papers). -/
def HasIntervalAt (B m : ℕ) : Prop := IntervalIn (ppSums m) B (properSum m)

/-- The inequalities (2) of `erdos470-i/arithmetic` for the prime `p`, with `m = p^a A`, `p ∤ A`:
`p^{a+1} G(A) ≤ T(m)` and `2 p L(A) ≥ A`. Here `a = v_p(m)` and `A = m / p^a` (`ordCompl[p] m`). -/
def Step (B m p : ℕ) : Prop :=
  (((p ^ (m.factorization p + 1) * gapP (ordCompl[p] m) : ℕ) : ℤ) ≤ marginT B m) ∧
    ordCompl[p] m ≤ 2 * p * properSum (ordCompl[p] m)

/-- The hypothesis of Lemma 3 of `erdos470-i/arithmetic`: `L(A)/A ≥ 1/3` for `p ≠ 3`, `L(A)/A ≥ 1/5` for
`p = 3`, where `A` is the part of `m` prime to `p`. -/
def PersistHyp (m p : ℕ) : Prop :=
  ordCompl[p] m ≤ (if p = 3 then 5 else 3) * properSum (ordCompl[p] m)

/-! ### Basic facts -/

theorem mem_ppSums_iff {n t : ℕ} : t ∈ ppSums n ↔ t ∈ LeanProofs.subsetSums n := by
  rw [ppSums, mem_sums]; rfl

theorem coe_ppSums (n : ℕ) : (ppSums n : Set ℕ) = LeanProofs.subsetSums n := by
  ext t; exact mem_ppSums_iff

theorem sigma_eq_properSum_add {n : ℕ} (hn : n ≠ 0) : sigma 1 n = properSum n + n := by
  rw [sigma_one_apply, properSum, ← Nat.sum_divisors_eq_sum_properDivisors_add_self]

theorem excess_eq_properSum_sub {n : ℕ} (hn : n ≠ 0) : LeanProofs.excess n = (properSum n : ℤ) - n := by
  rw [LeanProofs.excess, sigma_eq_properSum_add hn]; push_cast; ring

theorem gapAll_ppSums (n : ℕ) : GapAll (ppSums n) (properSum n) (gapP n) := gapAll_maxGap _

theorem gapP_le_iff {n g : ℕ} : gapP n ≤ g ↔ GapAll (ppSums n) (properSum n) g := maxGap_sums_le_iff

theorem ppSums_compl {n t : ℕ} (h : t ∈ ppSums n) : properSum n - t ∈ ppSums n := sums_compl h

theorem le_properSum_of_mem {n t : ℕ} (h : t ∈ ppSums n) : t ≤ properSum n := le_total_of_mem_sums h

theorem properSum_one : properSum 1 = 0 := by simp [properSum]

/-- `x L(m) ≤ L(xm)`: the proper divisors of `m`, times `x`, are proper divisors of `xm`. -/
theorem mul_properSum_le {m x : ℕ} (hm : 0 < m) (hx : 0 < x) : x * properSum m ≤ properSum (x * m) := by
  unfold properSum
  rw [← sum_image_mul hx]
  apply sum_le_sum_of_subset
  intro d hd
  obtain ⟨e, he, rfl⟩ := mem_image.1 hd
  rw [Nat.mem_properDivisors] at he ⊢
  exact ⟨Nat.mul_dvd_mul_left x he.1, Nat.mul_lt_mul_of_pos_left he.2 hx⟩

/-- `x T(m) ≤ T(xm)` for `B ≥ 1`. -/
theorem mul_marginT_le {B m x : ℕ} (hB : 1 ≤ B) (hm : 0 < m) (hx : 0 < x) :
    (x : ℤ) * marginT B m ≤ marginT B (x * m) := by
  have h := mul_properSum_le hm hx
  unfold marginT
  have h' : ((x * properSum m : ℕ) : ℤ) ≤ (properSum (x * m) : ℤ) := by exact_mod_cast h
  push_cast at h'
  have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx
  have hB1 : (1 : ℤ) ≤ B := by exact_mod_cast hB
  nlinarith

/-- `1 ∈ 𝒫(n)` for `n > 1`. -/
theorem one_mem_ppSums {n : ℕ} (hn : 1 < n) : 1 ∈ ppSums n :=
  mem_sums.2 ⟨{1}, by simpa using Nat.one_mem_properDivisors_iff_one_lt.2 hn, by simp⟩

/-! ### Divisor decompositions -/

private theorem dvd_pow_mul_of_not_dvd {p a A d : ℕ} (hp : p.Prime) (hpA : ¬ p ∣ A)
    (hd : d ∣ p ^ (a + 1) * A) (hnd : ¬ p ^ (a + 1) ∣ d) : d ∣ p ^ a * A := by
  have hd0 : d ≠ 0 := by
    rintro rfl; exact hnd (dvd_zero _)
  obtain ⟨j, e, hpe, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0 p hp.ne_one
  have hcopA : Nat.Coprime (p ^ j) A := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpA)
  have hj : p ^ j ∣ p ^ (a + 1) :=
    hcopA.dvd_of_dvd_mul_right (dvd_trans (Dvd.intro e rfl) hd)
  rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hj
  have hja : j ≤ a := by
    by_contra h
    have : j = a + 1 := by omega
    subst this; exact hnd (Dvd.intro e rfl)
  have hcope : Nat.Coprime e (p ^ (a + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  have he : e ∣ A := hcope.dvd_of_dvd_mul_left (dvd_trans (Dvd.intro_left _ rfl) hd)
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hja) he

/-- Proper divisors of `p^{a+1} A` (with `p ∤ A`): the divisors of `p^a A`, and `p^{a+1}` times the proper
divisors of `A`. -/
theorem properDivisors_pow_succ_mul {p a A : ℕ} (hp : p.Prime) (hpA : ¬ p ∣ A) (hA : 0 < A) :
    (p ^ (a + 1) * A).properDivisors =
      (p ^ a * A).divisors ∪ A.properDivisors.image (p ^ (a + 1) * ·) := by
  have hp0 : 0 < p := hp.pos
  have hpa : 0 < p ^ a := pow_pos hp0 a
  have hlt : p ^ a * A < p ^ (a + 1) * A :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)) hA
  ext d
  simp only [mem_union, mem_image, Nat.mem_properDivisors, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, hdlt⟩
    by_cases h : p ^ (a + 1) ∣ d
    · obtain ⟨e, rfl⟩ := h
      right
      refine ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos hp0 _) hd, ?_⟩, rfl⟩
      exact Nat.lt_of_mul_lt_mul_left hdlt
    · left
      exact ⟨dvd_pow_mul_of_not_dvd hp hpA hd h, by positivity⟩
  · rintro (⟨hd, -⟩ | ⟨e, ⟨he, helt⟩, rfl⟩)
    · refine ⟨dvd_trans hd ?_, lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hd) hlt⟩
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (Nat.le_succ a)) A
    · exact ⟨Nat.mul_dvd_mul_left _ he, Nat.mul_lt_mul_of_pos_left helt (pow_pos hp0 _)⟩

theorem disjoint_properDivisors_pow_succ_mul {p a A : ℕ} (hp : p.Prime) (hpA : ¬ p ∣ A) :
    Disjoint (p ^ a * A).divisors (A.properDivisors.image (p ^ (a + 1) * ·)) := by
  rw [disjoint_left]
  intro d hd hd'
  obtain ⟨e, _, rfl⟩ := mem_image.1 hd'
  have h1 := (Nat.mem_divisors.1 hd).1
  have h2 : p ^ (a + 1) ∣ p ^ a * A := dvd_trans (Dvd.intro e rfl) h1
  rw [pow_succ] at h2
  exact hpA (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h2)

/-- Proper divisors of `b p^{a+1}` (with `p ∤ b`): the divisors of `b`, and `p` times the proper divisors of
`b p^a`; this is the decomposition (2) of `erdos470-i/structure`. -/
theorem properDivisors_mul_pow_succ {p a b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) (hb : 0 < b) :
    (b * p ^ (a + 1)).properDivisors = b.divisors ∪ (b * p ^ a).properDivisors.image (p * ·) := by
  have hp0 : 0 < p := hp.pos
  ext d
  simp only [mem_union, mem_image, Nat.mem_properDivisors, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, hdlt⟩
    by_cases h : p ∣ d
    · obtain ⟨e, rfl⟩ := h
      right
      refine ⟨e, ⟨?_, ?_⟩, rfl⟩
      · rw [pow_succ, ← mul_assoc, mul_comm _ p] at hd
        exact Nat.dvd_of_mul_dvd_mul_left hp0 hd
      · rw [pow_succ, ← mul_assoc, mul_comm _ p] at hdlt
        exact Nat.lt_of_mul_lt_mul_left hdlt
    · left
      have hcop : Nat.Coprime d (p ^ (a + 1)) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm
      exact ⟨hcop.dvd_of_dvd_mul_right hd, hb.ne'⟩
  · rintro (⟨hd, -⟩ | ⟨e, ⟨he, helt⟩, rfl⟩)
    · refine ⟨Dvd.dvd.mul_right hd _, lt_of_le_of_lt (Nat.le_of_dvd hb hd) ?_⟩
      have : 1 < p ^ (a + 1) := Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt
      nlinarith
    · rw [pow_succ, ← mul_assoc, mul_comm _ p]
      exact ⟨Nat.mul_dvd_mul_left _ he, Nat.mul_lt_mul_of_pos_left helt hp0⟩

theorem disjoint_properDivisors_mul_pow_succ {p a b : ℕ} (hpb : ¬ p ∣ b) :
    Disjoint b.divisors ((b * p ^ a).properDivisors.image (p * ·)) := by
  rw [disjoint_left]
  intro d hd hd'
  obtain ⟨e, _, rfl⟩ := mem_image.1 hd'
  exact hpb (dvd_trans (Dvd.intro e rfl) (Nat.mem_divisors.1 hd).1)

/-- Proper divisors of `t A` for a prime `t`: `t` times the proper divisors of `A`, and the proper divisors
not divisible by `t`, each of which divides `A`. -/
theorem properDivisors_prime_mul {t A : ℕ} (ht : t.Prime) (hA : 0 < A) :
    (t * A).properDivisors =
      A.properDivisors.image (t * ·) ∪ (t * A).properDivisors.filter (fun e => ¬ t ∣ e) := by
  ext d
  simp only [mem_union, mem_image, mem_filter, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hd, hdlt⟩
    by_cases h : t ∣ d
    · obtain ⟨e, rfl⟩ := h
      exact Or.inl ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left ht.pos hd, Nat.lt_of_mul_lt_mul_left hdlt⟩, rfl⟩
    · exact Or.inr ⟨⟨hd, hdlt⟩, h⟩
  · rintro (⟨e, ⟨he, helt⟩, rfl⟩ | ⟨h, -⟩)
    · exact ⟨Nat.mul_dvd_mul_left _ he, Nat.mul_lt_mul_of_pos_left helt ht.pos⟩
    · exact h

theorem disjoint_properDivisors_prime_mul {t A : ℕ} :
    Disjoint (A.properDivisors.image (t * ·)) ((t * A).properDivisors.filter (fun e => ¬ t ∣ e)) := by
  rw [disjoint_left]
  intro d hd hd'
  obtain ⟨e, _, rfl⟩ := mem_image.1 hd
  exact (mem_filter.1 hd').2 (Dvd.intro e rfl)

theorem le_of_mem_filter_not_dvd {t A e : ℕ} (ht : t.Prime) (hA : 0 < A)
    (he : e ∈ (t * A).properDivisors.filter (fun e => ¬ t ∣ e)) : e ≤ A := by
  obtain ⟨he1, he2⟩ := mem_filter.1 he
  have hcop : Nat.Coprime e t := ((Nat.Prime.coprime_iff_not_dvd ht).2 he2).symm
  exact Nat.le_of_dvd hA (hcop.dvd_of_dvd_mul_left (Nat.mem_properDivisors.1 he1).1)

end LeanProofs.OddWeird
