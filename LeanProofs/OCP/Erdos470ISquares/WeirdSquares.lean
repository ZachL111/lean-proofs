import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset


namespace LeanProofs.OCP.Erdos470ISquares


/-!
# Small excesses of odd weird numbers

A partial formalization for *Odd weird squares with eight distinct prime factors*.
All divisor sets and all subset sums below are the actual finite sets in ℕ.
The unbounded search giving the list of candidate excesses is external.
-/

namespace WeirdSquares
open Finset

/-- The sum of all positive divisors, including the number itself. -/
def σ (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- Representation by a subset of distinct proper divisors. -/
def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ ∑ d ∈ s, d = t

def Weird (n : ℕ) : Prop := 2*n < σ n ∧ ¬Rep n n

def Primitive (n : ℕ) : Prop :=
  Weird n ∧ ∀ u ∈ n.properDivisors, ¬Weird u

variable {n e t u : ℕ}

lemma complement {a b : ℕ} (h : (∑ d ∈ n.properDivisors, d) = a + b)
    (ha : Rep n a) : Rep n b := by
  obtain ⟨s, hs, he⟩ := ha
  refine ⟨n.properDivisors \ s, sdiff_subset, ?_⟩
  have hx := sum_sdiff (f := fun d : ℕ => d) hs
  change (∑ d ∈ n.properDivisors \ s, d) + (∑ d ∈ s, d) = _ at hx
  omega

theorem rep_iff_excess (h : σ n = 2*n + e) : Rep n n ↔ Rep n e := by
  unfold σ at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact ⟨complement (by omega), complement (by omega)⟩

lemma odd_dvd (ho : Odd n) (hd : t ∣ n) : Odd t := by
  apply Nat.odd_iff.mpr
  have h := Nat.odd_iff.mp ho
  by_contra hn
  have : 2 ∣ n := dvd_trans (show 2 ∣ t by omega) hd
  omega

/-- Filter for a small target. The supplied finite set may overestimate the
available small divisors. -/
lemma exclude (s : Finset ℕ)
    (hs : ∀ d, d ∣ n → d ≤ t → d ∈ s)
    (ht : ∀ a ∈ s.powerset, (∑ d ∈ a, d) ≠ t) : ¬Rep n t := by
  rintro ⟨a, ha, hsum⟩
  refine ht a (mem_powerset.mpr ?_) hsum
  intro d hd
  apply hs d (Nat.mem_properDivisors.mp (ha hd)).1
  rw [← hsum]
  exact single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hd

theorem two_missing (ho : Odd n) : ¬Rep n 2 := by
  refine exclude {1} ?_ (by decide)
  intro d hd hle
  have := Nat.odd_iff.mp (odd_dvd ho hd)
  simp only [mem_singleton]
  omega

lemma five_missing (ho : Odd n) (h5 : ¬5 ∣ n) : ¬Rep n 5 := by
  refine exclude {1,3} ?_ (by decide)
  intro d hd hle
  have := Nat.odd_iff.mp (odd_dvd ho hd)
  have : d ≠ 5 := fun h => h5 (h ▸ hd)
  simp only [mem_insert, mem_singleton]
  omega

lemma seven_missing (ho : Odd n) (h7 : ¬7 ∣ n) : ¬Rep n 7 := by
  refine exclude {1,3,5} ?_ (by decide)
  intro d hd hle
  have := Nat.odd_iff.mp (odd_dvd ho hd)
  have h : d ≠ 7 := fun h => h7 (h ▸ hd)
  simp only [mem_insert, mem_singleton]
  omega

lemma eleven_missing (ho : Odd n) (h7 : ¬7 ∣ n) (h11 : ¬11 ∣ n) : ¬Rep n 11 := by
  refine exclude {1,3,5,9} ?_ (by decide)
  intro d hd hle
  have := Nat.odd_iff.mp (odd_dvd ho hd)
  have h : d ≠ 7 := fun h => h7 (h ▸ hd)
  have h' : d ≠ 11 := fun h => h11 (h ▸ hd)
  simp only [mem_insert, mem_singleton]
  omega

lemma fifteen_missing (ho : Odd n) (h5 : ¬5 ∣ n) (h11 : ¬11 ∣ n) : ¬Rep n 15 := by
  refine exclude {1,3,7,9,13} ?_ (by decide)
  intro d hd hle
  have := Nat.odd_iff.mp (odd_dvd ho hd)
  have h : d ≠ 5 := fun h => h5 (h ▸ hd)
  have h' : d ≠ 11 := fun h => h11 (h ▸ hd)
  have h'' : d ≠ 15 := fun h => h5 (dvd_trans (show 5 ∣ 15 by decide) (h ▸ hd))
  simp only [mem_insert, mem_singleton]
  omega

lemma weird_of_missing (he : 0 < e) (h : σ n = 2*n + e) (hm : ¬Rep n e) :
    Weird n := ⟨by omega, mt (rep_iff_excess h).mp hm⟩

theorem excess_two_weird (ho : Odd n) (h : σ n = 2*n + 2) : Weird n :=
  weird_of_missing (by decide : 0 < 2) h (two_missing ho)

/-- Scaling a set of divisors multiplies its sum, with no repetitions. -/
lemma scale_sum (s : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    (∑ d ∈ s.image (fun x => k*x), d) = k * (∑ d ∈ s, d) := by
  rw [sum_image, mul_sum]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h

lemma scale_divisors {k : ℕ} (hn : n ≠ 0) (h : k*u = n) :
    u.divisors.image (fun x => k*x) ⊆ n.divisors := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
  exact Nat.mem_divisors.mpr ⟨h ▸ Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hx), hn⟩

lemma card_erase_bound (s : Finset ℕ) (k : ℕ) : s.card ≤ (s.erase k).card + 1 := by
  by_cases h : k ∈ s
  · exact (card_erase_add_one h).symm.le
  · rw [erase_eq_of_notMem h]
    omega

/-- Lower bound from all prime divisors other than the multiplier.
At most one of these odd primes can be less than five. -/
lemma primes_lower_bound (ho : Odd n) (k : ℕ) :
    5 * (n.primeFactors.card - 1) ≤ (∑ p ∈ n.primeFactors.erase k, p) + 2 := by
  let P := n.primeFactors.erase k
  have hl : 5 * (P.erase 3).card ≤ ∑ p ∈ P.erase 3, p := by
    calc
      _ = ∑ _p ∈ P.erase 3, (5 : ℕ) := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have h3 := (mem_erase.mp hp).1
        have hP := (mem_erase.mp (mem_erase.mp hp).2).2
        have hp2 := (Nat.prime_of_mem_primeFactors hP).two_le
        have hpo := Nat.odd_iff.mp (odd_dvd ho (Nat.dvd_of_mem_primeFactors hP))
        omega
  have hc : n.primeFactors.card ≤ P.card + 1 := card_erase_bound _ _
  change _ ≤ (∑ p ∈ P, p) + 2
  by_cases h : 3 ∈ P
  · have ha := card_erase_add_one h
    have hb := add_sum_erase P (fun p : ℕ => p) h
    omega
  · rw [erase_eq_of_notMem h] at hl
    omega

/-- The divisors scaled from a proper divisor miss 1 and all prime divisors
except possibly the multiplier. This gives a support-sensitive penalty. -/
theorem scale_gap (ho : Odd n) {k : ℕ} (hk : 1 < k) (h : k*u = n) :
    k * σ u + 1 + (∑ p ∈ n.primeFactors.erase k, p) ≤ σ n := by
  have hn : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  let P := n.primeFactors.erase k
  let S := u.divisors.image (fun x => k*x)
  have hd : Disjoint S (insert 1 P) := by
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    rcases mem_insert.mp hp' with h1 | he
    · have : k ∣ 1 := ⟨x, h1.symm⟩
      have := Nat.le_of_dvd (by decide : 0 < 1) this
      omega
    · obtain ⟨hne, hmem⟩ := mem_erase.mp he
      have hp := Nat.prime_of_mem_primeFactors hmem
      exact hne ((hp.dvd_iff_eq (show k ≠ 1 by omega)).mp (dvd_mul_right k x))
  have hss : S ∪ insert 1 P ⊆ n.divisors := by
    apply union_subset (scale_divisors hn h)
    intro p hp
    rcases mem_insert.mp hp with rfl | he
    · exact Nat.one_mem_divisors.mpr hn
    · exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors (mem_erase.mp he).2, hn⟩
  have h1 : 1 ∉ P := fun hp =>
    (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).ne_one rfl
  have hs := sum_le_sum_of_subset (f := fun d : ℕ => d) hss
  rw [sum_union hd, sum_insert h1]
    at hs
  change (∑ d ∈ u.divisors.image (fun x => k*x), d) +
    (1 + ∑ p ∈ P, p) ≤ σ n at hs
  rw [scale_sum u.divisors (by omega : 0 < k)] at hs
  unfold σ at *
  exact (add_assoc _ _ _).le.trans hs

/-- A proper weird divisor forces a larger excess even at small support. -/
theorem gap_of_weird_divisor (ho : Odd n) (hu : u ∈ n.properDivisors) (hw : Weird u) :
    2*n + 3 ≤ σ n ∧ 2*n + 1 + 5*(n.primeFactors.card - 1) ≤ σ n := by
  obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hu
  rw [mul_comm] at hk
  have hk1 : 1 < k := by
    by_contra! h
    have : k*u ≤ 1*u := Nat.mul_le_mul_right u h
    rw [one_mul] at this
    omega
  have hmul := Nat.mul_le_mul_left k (show 2*u + 1 ≤ σ u from hw.1)
  have hg := scale_gap ho hk1 hk.symm
  have hp := primes_lower_bound ho k
  have ht : k * (2*u + 1) = 2*n + k := by rw [hk, mul_add, mul_one, mul_left_comm k 2]
  omega

theorem excess_two_primitive (ho : Odd n) (h : σ n = 2*n + 2) : Primitive n := by
  refine ⟨excess_two_weird ho h, ?_⟩
  intro u hu hw
  have := (gap_of_weird_divisor ho hu hw).1
  omega

/-- For a set of odd numbers the parity of its sum equals that of its size. -/
lemma sum_parity (S : Finset ℕ) (ho : ∀ d ∈ S, Odd d) :
    (∑ d ∈ S, d) % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hxo := Nat.odd_iff.mp (ho x (mem_insert_self _ _))
    have hind := ih (fun d hd => ho d (mem_insert_of_mem hd))
    rw [sum_insert hx, card_insert_of_notMem hx]
    omega

/-- Pair divisors with their complementary factors. If no pair has equal
entries then the two halves have the same cardinality. -/
lemma card_even_of_nonsquare (hn : n ≠ 0) (hns : ¬IsSquare n) : n.divisors.card % 2 = 0 := by
  have pair {d : ℕ} (hd : d ∈ n.divisors) :
      n/d ∈ n.divisors ∧ n/(n/d) = d ∧ d ≠ n/d := by
    have dvd := Nat.dvd_of_mem_divisors hd
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd, hn⟩, Nat.div_div_self dvd hn, ?_⟩
    intro h
    have hm := Nat.mul_div_cancel' dvd
    rw [← h] at hm
    exact hns ⟨d, hm.symm⟩
  let p : ℕ → Prop := fun d => d < n/d
  let _ : DecidablePred p := fun d => inferInstanceAs (Decidable (d < n/d))
  have hcard : (n.divisors.filter p).card = (n.divisors.filter (fun d => ¬p d)).card := by
    apply card_bij (fun d _ => n/d)
    · intro d hd
      obtain ⟨hm, hlt⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨(pair hm).1, ?_⟩
      unfold p at *
      rw [(pair hm).2.1]
      omega
    · intro x hx y hy h
      have h1 := (pair (mem_filter.mp hx).1).2.1
      have h2 := (pair (mem_filter.mp hy).1).2.1
      change n/x = n/y at h
      rw [h, h2] at h1
      exact h1.symm
    · intro y hy
      obtain ⟨hm, hle⟩ := mem_filter.mp hy
      obtain ⟨hd, hinv, hne⟩ := pair hm
      refine ⟨n/y, mem_filter.mpr ⟨hd, ?_⟩, hinv⟩
      unfold p at *
      rw [hinv]
      omega
  have h := card_filter_add_card_filter_not (s := n.divisors) p
  rw [hcard] at h
  omega

theorem square_of_odd_sigma (ho : Odd n) (hs : Odd (σ n)) : IsSquare n := by
  have hpar := sum_parity n.divisors (fun d hd => odd_dvd ho (Nat.dvd_of_mem_divisors hd))
  change σ n % 2 = _ at hpar
  have hn : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  by_contra hns
  have := card_even_of_nonsquare hn hns
  have := Nat.odd_iff.mp hs
  omega

/-- The prime and excess alternatives from the unformalized part of the
eight-prime search, before the final small-divisor exclusions. -/
def Candidates (n : ℕ) : Prop :=
  (3 ∣ n ∧ 7 ∣ n ∧ ¬5 ∣ n ∧ (σ n = 2*n + 5 ∨ σ n = 2*n + 15)) ∨
  (3 ∣ n ∧ 5 ∣ n ∧ (σ n = 2*n + 7 ∨ σ n = 2*n + 11))

/-- For odd n, the four rows in the corollary of the paper. -/
def Rows (n : ℕ) : Prop :=
  (3 ∣ n ∧ 7 ∣ n ∧ ¬5 ∣ n ∧
    (σ n = 2*n + 5 ∨ (σ n = 2*n + 15 ∧ ¬11 ∣ n))) ∨
  (3 ∣ n ∧ 5 ∣ n ∧
    ((σ n = 2*n + 7 ∧ ¬7 ∣ n) ∨ (σ n = 2*n + 11 ∧ ¬7 ∣ n ∧ ¬11 ∣ n)))

lemma rows_data (ho : Odd n) (hr : Rows n) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 15 ∧ Odd e ∧ σ n = 2*n + e ∧ ¬Rep n e := by
  rcases hr with ⟨_, _, h5, h | ⟨h, h11⟩⟩ | ⟨_, _, ⟨h, h7⟩ | ⟨h, h7, h11⟩⟩
  · exact ⟨5, by decide, by decide, by decide, h, five_missing ho h5⟩
  · exact ⟨15, by decide, by decide, by decide, h, fifteen_missing ho h5 h11⟩
  · exact ⟨7, by decide, by decide, by decide, h, seven_missing ho h7⟩
  · exact ⟨11, by decide, by decide, by decide, h, eleven_missing ho h7 h11⟩

/-- The rows alone imply weirdness and squareness with no support assumption. -/
theorem rows_weird_square (ho : Odd n) (hr : Rows n) : Weird n ∧ IsSquare n := by
  obtain ⟨e, he, _, heo, hs, hm⟩ := rows_data ho hr
  have := Nat.odd_iff.mp heo
  exact ⟨weird_of_missing he hs hm, square_of_odd_sigma ho (Nat.odd_iff.mpr (by omega))⟩

/-- Sufficiency for primitive weird squares, valid already at four primes. -/
theorem rows_primitive_square (ho : Odd n) (hc : 4 ≤ n.primeFactors.card) (hr : Rows n) :
    Primitive n ∧ IsSquare n := by
  obtain ⟨hw, hsq⟩ := rows_weird_square ho hr
  refine ⟨⟨hw, ?_⟩, hsq⟩
  intro u hu hwu
  obtain ⟨e, _, he, _, hs, _⟩ := rows_data ho hr
  have := (gap_of_weird_divisor ho hu hwu).2
  omega

lemma one_coin (h : t ∣ n) (hlt : t < n) : Rep n t := by
  exact ⟨{t}, singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr ⟨h, hlt⟩), sum_singleton _ _⟩

lemma three_coins (h3 : 3 ∣ n) (ht : t ∣ n) (hlo : 3 < t) (hlt : t < n) :
    Rep n (t + 4) := by
  refine ⟨{t, 3, 1}, ?_, ?_⟩
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    apply Nat.mem_properDivisors.mpr
    rcases hd with rfl | rfl | rfl
    · exact ⟨ht, hlt⟩
    · exact ⟨h3, by omega⟩
    · exact ⟨one_dvd _, by omega⟩
  · rw [sum_insert (by simp; omega), sum_insert (by decide), sum_singleton]

/-- Deduction of the excluded primes, once the candidates are known. -/
theorem rows_of_candidates (ho : Odd n) (hw : Weird n) (hc : Candidates n) : Rows n := by
  have hodd := Nat.odd_iff.mp ho
  rcases hc with ⟨h3, h7, h5, hx⟩ | ⟨h3, h5, hx⟩
  · refine Or.inl ⟨h3, h7, h5, ?_⟩
    rcases hx with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, fun h11 => hw.2 ((rep_iff_excess h).mpr ?_)⟩
      exact three_coins h3 h11 (by decide) (by omega)
  · refine Or.inr ⟨h3, h5, ?_⟩
    rcases hx with h | h
    · exact Or.inl ⟨h, fun h7 => hw.2 ((rep_iff_excess h).mpr (one_coin h7 (by omega)))⟩
    · exact Or.inr ⟨h, fun h7 => hw.2 ((rep_iff_excess h).mpr
        (three_coins h3 h7 (by decide) (by omega))),
        fun h11 => hw.2 ((rep_iff_excess h).mpr (one_coin h11 (by omega)))⟩

/-- The eight-prime equivalence, conditional only on the candidate reduction.
The hypothesis named "search" is where the paper's analytic and computational
work enters. It has no role in the reverse implication. -/
theorem eight_prime_equivalence (ho : Odd n) (hc : n.primeFactors.card = 8)
    (search : Primitive n → IsSquare n → Candidates n) :
    Primitive n ∧ IsSquare n ↔ Rows n :=
  ⟨fun ⟨hp, hs⟩ => rows_of_candidates ho hp.1 (search hp hs),
    rows_primitive_square ho (by omega)⟩

end WeirdSquares


end LeanProofs.OCP.Erdos470ISquares
