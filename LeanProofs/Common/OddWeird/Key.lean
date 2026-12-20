import LeanProofs.Common.OddWeird.Persist
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum

/-!
# Proposition 4 of `erdos470-i/arithmetic` (the key proposition)

Auxiliary facts:
* `sigma_mul_pow_le`: if every prime factor of `x` is at least `q ≥ 2` and `x` has `j` of them, then
  `σ(x) (q-1)^j ≤ q^j x`, i.e. `H(x) ≤ (1 - 1/q)^{-j}` (the strict geometric bound at each prime);
* `bernoulli_int`: `q^j (q - j) ≤ q (q-1)^j` (Bernoulli's inequality `(1 - 1/q)^j ≥ 1 - j/q`, cleared);
* `properSum_lt_two_mul`: an odd `n > 1` all of whose proper divisors are strictly deficient has `L(n) < 2n`
  (so `H(n) < 3`).

`key`: the proposition, in the core's notation.
-/

namespace LeanProofs.OddWeird

open Finset ArithmeticFunction

theorem sigma_prime_pow_mul {p k : ℕ} (hp : p.Prime) :
    ((sigma 1 (p ^ k) : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  exact geom_sum_mul (p : ℤ) (k + 1)

theorem sigma_mul_pow_le {q : ℕ} (hq : 2 ≤ q) :
    ∀ x : ℕ, 0 < x → (∀ p ∈ x.primeFactors, q ≤ p) →
      sigma 1 x * (q - 1) ^ x.primeFactors.card ≤ q ^ x.primeFactors.card * x := by
  intro x
  induction x using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _ hall
    rw [Nat.primeFactors_prime_pow hk.ne' hp, card_singleton, pow_one, pow_one]
    have hqp : q ≤ p := hall p (by rw [Nat.primeFactors_prime_pow hk.ne' hp]; simp)
    have h1 := sigma_prime_pow_mul (k := k) hp
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hqp' : (q : ℤ) ≤ p := by exact_mod_cast hqp
    have hs0 : (0 : ℤ) ≤ ((sigma 1 (p ^ k) : ℕ) : ℤ) := by positivity
    have hpk : (0 : ℤ) < (p : ℤ) ^ k := by positivity
    suffices h : ((sigma 1 (p ^ k) : ℕ) : ℤ) * ((q : ℤ) - 1) ≤ (q : ℤ) * (p : ℤ) ^ k by
      have : ((sigma 1 (p ^ k) * (q - 1) : ℕ) : ℤ) ≤ ((q * p ^ k : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; exact h
      exact_mod_cast this
    -- σ(p^k)(q-1) p ≤ σ(p^k)(p-1) q = (p^{k+1} - 1) q < p^{k+1} q
    have h2 : ((sigma 1 (p ^ k) : ℕ) : ℤ) * ((q : ℤ) - 1) * p ≤ ((sigma 1 (p ^ k) : ℕ) : ℤ) * ((p : ℤ) - 1) * q := by
      have : ((q : ℤ) - 1) * p ≤ ((p : ℤ) - 1) * q := by nlinarith
      nlinarith
    rw [h1] at h2
    have h3 : ((sigma 1 (p ^ k) : ℕ) : ℤ) * ((q : ℤ) - 1) * p < (q : ℤ) * (p : ℤ) ^ k * p := by
      rw [pow_succ] at h2; nlinarith
    have hp0 : (0 : ℤ) < p := by linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h3 hp0.le)
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _ _; simp
  | coprime a b ha hb hab iha ihb =>
    intro _ hall
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [Nat.Coprime.primeFactors_mul hab, card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hab),
      isMultiplicative_sigma.map_mul_of_coprime hab, pow_add, pow_add]
    have h1 := iha ha0 (fun p hp => hall p (by rw [Nat.Coprime.primeFactors_mul hab]; exact mem_union_left _ hp))
    have h2 := ihb hb0 (fun p hp => hall p (by rw [Nat.Coprime.primeFactors_mul hab]; exact mem_union_right _ hp))
    calc sigma 1 a * sigma 1 b * ((q - 1) ^ a.primeFactors.card * (q - 1) ^ b.primeFactors.card)
        = (sigma 1 a * (q - 1) ^ a.primeFactors.card) * (sigma 1 b * (q - 1) ^ b.primeFactors.card) := by ring
      _ ≤ (q ^ a.primeFactors.card * a) * (q ^ b.primeFactors.card * b) := Nat.mul_le_mul h1 h2
      _ = q ^ a.primeFactors.card * q ^ b.primeFactors.card * (a * b) := by ring

theorem bernoulli_int (q : ℤ) (hq : 1 ≤ q) : ∀ j : ℕ, q ^ j * (q - j) ≤ q * (q - 1) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hq1 : (0 : ℤ) ≤ q - 1 := by linarith
    have hqj : (0 : ℤ) ≤ q ^ j := by positivity
    have h1 : q ^ j * (q - j) * (q - 1) ≤ q * (q - 1) ^ j * (q - 1) := mul_le_mul_of_nonneg_right ih hq1
    have h2 : q ^ (j + 1) * (q - ((j + 1 : ℕ) : ℤ)) ≤ q ^ j * (q - j) * (q - 1) := by
      push_cast
      have : q ^ (j + 1) * (q - (j + 1)) = q ^ j * (q * (q - j - 1)) := by ring
      rw [this]
      have : q ^ j * (q - j) * (q - 1) = q ^ j * ((q - j) * (q - 1)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hqj
      have : (0 : ℤ) ≤ j := by positivity
      nlinarith
    calc q ^ (j + 1) * (q - ((j + 1 : ℕ) : ℤ)) ≤ q ^ j * (q - j) * (q - 1) := h2
      _ ≤ q * (q - 1) ^ j * (q - 1) := h1
      _ = q * (q - 1) ^ (j + 1) := by ring

/-- An odd `n > 1` whose proper divisors are all strictly deficient has `L(n) < 2n`. -/
theorem properSum_lt_two_mul {n : ℕ} (hodd : Odd n) (hn : 1 < n)
    (hdef : ∀ e ∈ n.properDivisors, sigma 1 e < 2 * e) : properSum n < 2 * n := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have : Odd p := Odd.of_dvd_nat hodd hpn
    rcases this with ⟨k, hk⟩; omega
  have hn0 : n ≠ 0 := by omega
  set a := n.factorization p
  set A := ordCompl[p] n
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).1 hpn
  have hA0 : 0 < A := Nat.ordCompl_pos p hn0
  have hpA : ¬ p ∣ A := Nat.not_dvd_ordCompl hp hn0
  have hnA : n = p ^ (a - 1 + 1) * A := by
    rw [Nat.sub_add_cancel ha]; exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hdec := properDivisors_pow_succ_mul (a := a - 1) hp hpA hA0
  have hdis := disjoint_properDivisors_pow_succ_mul (a := a - 1) hp hpA
  rw [← hnA] at hdec
  have hL : properSum n = (∑ i ∈ (p ^ (a - 1) * A).divisors, i) + p ^ (a - 1 + 1) * properSum A := by
    unfold properSum; rw [hdec, sum_union hdis, sum_image_mul (pow_pos hp.pos _)]
  -- `n/p = p^{a-1} A` is a proper divisor
  have hpp : 0 < p ^ (a - 1) := pow_pos hp.pos _
  have hlt1 : p ^ (a - 1) * A < n := by
    rw [hnA, pow_succ]
    have : p ^ (a - 1) * A * 1 < p ^ (a - 1) * A * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (by positivity)
    calc p ^ (a - 1) * A = p ^ (a - 1) * A * 1 := by ring
      _ < p ^ (a - 1) * A * p := this
      _ = p ^ (a - 1) * p * A := by ring
  have hmem1 : p ^ (a - 1) * A ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨?_, hlt1⟩
    rw [hnA]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (Nat.le_succ _)) A
  have h1 := hdef _ hmem1
  rw [sigma_one_apply] at h1
  -- `A` is a proper divisor
  have hAlt : A < n := by
    rw [hnA]
    have : 1 < p ^ (a - 1 + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt
    nlinarith
  have hmem2 : A ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨p ^ (a - 1 + 1), by rw [hnA]; ring⟩, hAlt⟩
  have h2 := hdef _ hmem2
  rw [sigma_eq_properSum_add hA0.ne'] at h2
  have h2' : properSum A < A := by omega
  -- assemble: `L(n) < 2 n/p + n ≤ 2n`
  have h3 : p ^ (a - 1 + 1) * properSum A ≤ p ^ (a - 1 + 1) * A := Nat.mul_le_mul_left _ h2'.le
  have h4 : 2 * (p ^ (a - 1) * A) * 3 ≤ 2 * n := by
    rw [hnA, pow_succ]
    have : p ^ (a - 1) * A * 3 ≤ p ^ (a - 1) * A * p := Nat.mul_le_mul_left _ hp3
    nlinarith
  rw [hL]
  have : (p ^ (a - 1 + 1) * A) = n := hnA.symm
  omega

/-- The data of Proposition 4 of `erdos470-i/arithmetic` (`m ∣ n` contains exactly the `k` smallest primes of
`n`, `r` primes remain, the interval condition at `m` with `G(m) ≤ G`, the inequalities (2) and the hypothesis
of Lemma 3 at every prime of `m` whose exponent increases, deficiency lower bounds `d`, and (3)). -/
structure KeyData (B n m k r G : ℕ) (d : ℕ → ℕ) : Prop where
  hB : 1 ≤ B
  hodd : Odd n
  hweird : n.Weird
  hdef : ∀ e ∈ n.properDivisors, sigma 1 e < 2 * e
  hmn : m ∣ n
  hk : m.primeFactors.card = k
  hsmall : ∀ p ∈ m.primeFactors, ∀ q ∈ n.primeFactors \ m.primeFactors, p < q
  hr : n.primeFactors.card = k + r
  hcond : IntervalCond B m
  hG : gapP m ≤ G
  hstep : ∀ p ∈ m.primeFactors, m.factorization p < n.factorization p → Step B m p ∧ PersistHyp m p
  hd : ∀ i < r, 0 < d (k + i) ∧ ∀ c : ℕ, Odd c → m ∣ c → c.primeFactors.card = k + i →
    sigma 1 c < 2 * c → (d (k + i) : ℤ) ≤ 2 * (c : ℤ) - (sigma 1 c : ℤ)
  hnew : ∀ i < r, ((2 * (r - i) * G * m : ℕ) : ℤ) ≤ marginT B m * d (k + i)

/-- The invariant of the induction in the proof of Proposition 4. -/
structure KeyInv (B n m G : ℕ) (c : ℕ) : Prop where
  hmc : m ∣ c
  hcn : c ∣ n
  hcond : IntervalCond B c
  hG : gapP c ≤ G
  hstep : ∀ p ∈ c.primeFactors, c.factorization p < n.factorization p → Step B c p ∧ PersistHyp c p
  hsmall : ∀ p ∈ c.primeFactors, ∀ q ∈ n.primeFactors \ c.primeFactors, p < q

theorem one_lt_of_intervalCond {B m : ℕ} (hB : 1 ≤ B) (hm0 : 0 < m) (h : IntervalCond B m) : 1 < m := by
  have := two_mul_le_properSum_of_intervalCond h hm0
  by_contra hm1
  have : m = 1 := by omega
  subst this; rw [properSum_one] at *; omega

/-- One step of the induction: from `c ≠ n` to a strictly larger `c'` with the invariant. -/
theorem keyInv_step {B n m k r G : ℕ} {d : ℕ → ℕ} (D : KeyData B n m k r G d) {c : ℕ}
    (I : KeyInv B n m G c) (hcn : c ≠ n) : ∃ c', c < c' ∧ KeyInv B n m G c' := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd D.hodd (by decide)
  have hc0 : c ≠ 0 := by rintro rfl; exact hn0 (Nat.eq_zero_of_zero_dvd I.hcn)
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
  have hcodd : Odd c := Odd.of_dvd_nat D.hodd I.hcn
  have hc1 : 1 < c := one_lt_of_intervalCond D.hB hcpos I.hcond
  by_cases hinc : ∃ p ∈ c.primeFactors, c.factorization p < n.factorization p
  · -- raise an old exponent: Lemma 2, then Lemma 3 for the other primes
    obtain ⟨p, hpc, hlt⟩ := hinc
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpc
    obtain ⟨hst, hper⟩ := I.hstep p hpc hlt
    have hA1 : 1 < ordCompl[p] c := by
      by_contra h
      have h1 : ordCompl[p] c = 1 := by have := Nat.ordCompl_pos p hc0; omega
      have := hst.2; rw [h1, properSum_one] at this; omega
    obtain ⟨hcond', hG'⟩ := transfer D.hB I.hcond hp (Nat.ordProj_mul_ordCompl_eq_self c p).symm
      (Nat.not_dvd_ordCompl hp hc0) hA1 hst.1 hst.2
    have hpodd : Odd p := Odd.of_dvd_nat hcodd (Nat.dvd_of_mem_primeFactors hpc)
    refine ⟨c * p, by nlinarith [hp.one_lt], ?_⟩
    have hpf : (c * p).primeFactors = c.primeFactors := by
      rw [Nat.primeFactors_mul hc0 hp.ne_zero, hp.primeFactors]
      exact union_eq_left.2 (singleton_subset_iff.2 hpc)
    refine ⟨dvd_mul_of_dvd_left I.hmc _, ?_, hcond', hG'.trans I.hG, ?_, ?_⟩
    · -- `cp ∣ n`
      rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hc0 hp.ne_zero) hn0]
      intro q
      rw [Nat.factorization_mul hc0 hp.ne_zero, Finsupp.add_apply, hp.factorization]
      by_cases hqp : q = p
      · subst hqp; simp; omega
      · simp [Ne.symm hqp]
        exact (Nat.factorization_le_iff_dvd hc0 hn0).2 I.hcn q
    · intro q hq hqlt
      rw [hpf] at hq
      have hqlt' : c.factorization q < n.factorization q := by
        have : c.factorization q ≤ (c * p).factorization q := by
          rw [Nat.factorization_mul hc0 hp.ne_zero, Finsupp.add_apply]; omega
        omega
      obtain ⟨h1, h2⟩ := I.hstep q hq hqlt'
      exact step_persist D.hB (Nat.prime_of_mem_primeFactors hq) h1 h2
        (Odd.mul hcodd hpodd) (dvd_mul_right c p)
    · rw [hpf]; exact I.hsmall
  · -- introduce the least remaining prime `q`
    push Not at hinc
    have hfull : ∀ p ∈ c.primeFactors, c.factorization p = n.factorization p := by
      intro p hp
      exact le_antisymm ((Nat.factorization_le_iff_dvd hc0 hn0).2 I.hcn p) (hinc p hp)
    have hrest : (n.primeFactors \ c.primeFactors).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne
      apply hcn
      apply Nat.eq_of_factorization_eq hc0 hn0
      intro p
      by_cases hp : p ∈ c.primeFactors
      · exact hfull p hp
      · have hpn : p ∉ n.primeFactors := fun h => hp (hne h)
        rw [Finsupp.notMem_support_iff.1 (by simpa using hp), Finsupp.notMem_support_iff.1 (by simpa using hpn)]
    set q := (n.primeFactors \ c.primeFactors).min' hrest with hqdef
    have hqmem : q ∈ n.primeFactors \ c.primeFactors := min'_mem _ hrest
    have hqn : q ∈ n.primeFactors := (mem_sdiff.1 hqmem).1
    have hqc : q ∉ c.primeFactors := (mem_sdiff.1 hqmem).2
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqn
    have hqndvd : ¬ q ∣ c := fun h => hqc (Nat.mem_primeFactors.2 ⟨hq, h, hc0⟩)
    have hqodd : Odd q := Odd.of_dvd_nat D.hodd (Nat.dvd_of_mem_primeFactors hqn)
    have hq3 : 3 ≤ q := by have := hq.two_le; rcases hqodd with ⟨t, ht⟩; omega
    -- the cofactor `y = n / c`
    obtain ⟨y, hy⟩ := I.hcn
    have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hy; exact hn0 hy)
    have hcop : Nat.Coprime c y := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.coprime_iff_gcd_eq_one]
      apply Nat.coprime_of_dvd
      intro p hp hpc hpy
      have hpc' : p ∈ c.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpc, hc0⟩
      have h1 := hfull p hpc'
      rw [hy, Nat.factorization_mul hc0 hy0.ne', Finsupp.add_apply] at h1
      have : 1 ≤ y.factorization p := (hp.dvd_iff_one_le_factorization hy0.ne').1 hpy
      omega
    have hypf : y.primeFactors = n.primeFactors \ c.primeFactors := by
      rw [hy, Nat.Coprime.primeFactors_mul hcop]
      ext p
      simp only [mem_sdiff, mem_union]
      constructor
      · intro h
        exact ⟨Or.inr h, fun h' => disjoint_left.1 (Nat.Coprime.disjoint_primeFactors hcop) h' h⟩
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
    have hcpf : c.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono ⟨y, hy⟩ hn0
    have hmpf : m.primeFactors ⊆ c.primeFactors := Nat.primeFactors_mono I.hmc hc0
    set j := (n.primeFactors \ c.primeFactors).card with hj
    have hj1 : 1 ≤ j := card_pos.2 hrest
    have hcard : c.primeFactors.card + j = k + r := by
      have h1 := card_le_card hcpf; have h2 := D.hr
      rw [hj, card_sdiff_of_subset hcpf]; omega
    have hmk : k ≤ c.primeFactors.card := D.hk ▸ card_le_card hmpf
    set i := c.primeFactors.card - k with hi
    have hir : i < r := by omega
    have hki : c.primeFactors.card = k + i := by omega
    have hri : r - i = j := by omega
    -- `c` is a strictly deficient proper divisor
    have hclt : c < n := by
      rw [hy]
      have : 1 < y := by
        by_contra h
        have : y = 1 := by omega
        subst this; exact hcn (by rw [hy, mul_one])
      nlinarith
    have hcdef : sigma 1 c < 2 * c := D.hdef c (Nat.mem_properDivisors.2 ⟨⟨y, hy⟩, hclt⟩)
    obtain ⟨hdpos, hdlow⟩ := D.hd i hir
    have hDc := hdlow c hcodd I.hmc hki hcdef
    -- `q D(c) < 2 j c`
    have hyq : ∀ p ∈ y.primeFactors, q ≤ p := by
      intro p hp
      rw [hypf] at hp
      exact min'_le _ p hp
    have hsy := sigma_mul_pow_le (by omega) y hy0 hyq
    rw [hypf, ← hj] at hsy
    have habund : 2 * n < sigma 1 n := by
      have := D.hweird.1
      rw [Nat.Abundant] at this
      rw [sigma_eq_properSum_add hn0]; unfold properSum; omega
    rw [hy, isMultiplicative_sigma.map_mul_of_coprime hcop] at habund
    have hqD : (q : ℤ) * (2 * c - sigma 1 c) < 2 * j * c := by
      -- 2 c (q-1)^j < σ(c) q^j
      have h1 : 2 * c * (q - 1) ^ j < sigma 1 c * q ^ j := by
        have hqj : 0 < (q - 1) ^ j := pow_pos (by omega) _
        have : 2 * (c * y) * (q - 1) ^ j < sigma 1 c * sigma 1 y * (q - 1) ^ j :=
          Nat.mul_lt_mul_of_pos_right habund hqj
        have h2 : sigma 1 c * sigma 1 y * (q - 1) ^ j ≤ sigma 1 c * (q ^ j * y) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsy
        have h3 : 2 * c * (q - 1) ^ j * y < sigma 1 c * q ^ j * y := by
          calc 2 * c * (q - 1) ^ j * y = 2 * (c * y) * (q - 1) ^ j := by ring
            _ < sigma 1 c * sigma 1 y * (q - 1) ^ j := this
            _ ≤ sigma 1 c * (q ^ j * y) := h2
            _ = sigma 1 c * q ^ j * y := by ring
        exact Nat.lt_of_mul_lt_mul_right h3
      have h1' : (2 * c : ℤ) * ((q : ℤ) - 1) ^ j < (sigma 1 c : ℤ) * (q : ℤ) ^ j := by
        have := h1
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
        have : ((2 * c * (q - 1) ^ j : ℕ) : ℤ) < ((sigma 1 c * q ^ j : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at this
        exact this
      have hb := bernoulli_int (q : ℤ) (by exact_mod_cast (by omega : 1 ≤ q)) j
      have hqj : (0 : ℤ) < (q : ℤ) ^ j := by positivity
      have hq0 : (0 : ℤ) < q := by positivity
      have hc0' : (0 : ℤ) ≤ c := by positivity
      -- 2c q^j (q - j) ≤ 2c q (q-1)^j < σ(c) q^{j+1}
      have h4 : (2 * c : ℤ) * ((q : ℤ) ^ j * ((q : ℤ) - j)) < (sigma 1 c : ℤ) * (q : ℤ) ^ j * q := by
        calc (2 * c : ℤ) * ((q : ℤ) ^ j * ((q : ℤ) - j)) ≤ (2 * c : ℤ) * ((q : ℤ) * ((q : ℤ) - 1) ^ j) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = (2 * c : ℤ) * ((q : ℤ) - 1) ^ j * q := by ring
          _ < (sigma 1 c : ℤ) * (q : ℤ) ^ j * q := mul_lt_mul_of_pos_right h1' hq0
      have h5 : (2 * c : ℤ) * ((q : ℤ) - j) < (sigma 1 c : ℤ) * q := by
        have : (q : ℤ) ^ j * ((2 * c : ℤ) * ((q : ℤ) - j)) < (q : ℤ) ^ j * ((sigma 1 c : ℤ) * q) := by
          calc (q : ℤ) ^ j * ((2 * c : ℤ) * ((q : ℤ) - j)) = (2 * c : ℤ) * ((q : ℤ) ^ j * ((q : ℤ) - j)) := by ring
            _ < (sigma 1 c : ℤ) * (q : ℤ) ^ j * q := h4
            _ = (q : ℤ) ^ j * ((sigma 1 c : ℤ) * q) := by ring
        exact lt_of_mul_lt_mul_left this hqj.le
      push_cast at h5 ⊢
      linarith
    -- `q G(c) ≤ T(c)` and `c ≤ 2 L(c)`
    have hTc := I.hcond.2
    have hnew := D.hnew i hir
    rw [hri] at hnew
    have hmc := I.hmc
    obtain ⟨x, hx⟩ := hmc
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hx; exact hc0 hx)
    have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx; exact hc0 hx)
    have hTmc : (x : ℤ) * marginT B m ≤ marginT B c := by
      rw [hx, mul_comm m x]; exact mul_marginT_le D.hB hm0 hx0
    have hstepq : Step B c q ∧ PersistHyp c q := by
      have hfacq : c.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqndvd
      have hcomplq : ordCompl[q] c = c := by rw [hfacq, pow_zero, Nat.div_one]
      have hL2 : c ≤ 2 * properSum c := by
        unfold marginT at hTc
        have : (c : ℤ) ≤ 2 * properSum c := by
          have : (1 : ℤ) ≤ B := by exact_mod_cast D.hB
          linarith
        exact_mod_cast this
      unfold Step PersistHyp
      rw [hcomplq, hfacq, zero_add, pow_one]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- q G(c) ≤ q G, and q G m ≤ T(m) c ≤ m T(c)
        have hGc : q * gapP c ≤ q * G := Nat.mul_le_mul_left _ I.hG
        have hd0 : (0 : ℤ) < d (k + i) := by exact_mod_cast hdpos
        have hG0 : (0 : ℤ) ≤ G := by positivity
        have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
        -- q G d m ≤ q G D(c) m ≤ 2 j G c m ≤ T(m) d c
        have hqG : (0:ℤ) ≤ (q:ℤ) * G := by positivity
        have hGm : (0:ℤ) ≤ (G:ℤ) * m := by positivity
        have hc0' : (0:ℤ) ≤ c := by positivity
        have e1 : (q : ℤ) * G * d (k + i) * m ≤ (q : ℤ) * G * (2 * c - sigma 1 c) * m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDc hqG) hm0'.le
        have e2 : (q : ℤ) * G * (2 * c - sigma 1 c) * m ≤ 2 * j * c * G * m := by
          have h := mul_le_mul_of_nonneg_right hqD.le hGm
          calc (q : ℤ) * G * (2 * c - sigma 1 c) * m = (q : ℤ) * (2 * c - sigma 1 c) * (G * m) := by ring
            _ ≤ 2 * j * c * (G * m) := h
            _ = 2 * j * c * G * m := by ring
        have e3 : (2 * j * c * G * m : ℤ) ≤ marginT B m * d (k + i) * c := by
          have hnew' : (2 * j * G * m : ℤ) ≤ marginT B m * d (k + i) := by push_cast at hnew; exact hnew
          have h := mul_le_mul_of_nonneg_right hnew' hc0'
          calc (2 * j * c * G * m : ℤ) = 2 * j * G * m * c := by ring
            _ ≤ marginT B m * d (k + i) * c := h
        have e4 : (q : ℤ) * G * m ≤ marginT B m * c := by
          have : (q : ℤ) * G * m * d (k + i) ≤ marginT B m * c * d (k + i) := by
            calc (q : ℤ) * G * m * d (k + i) = (q : ℤ) * G * d (k + i) * m := by ring
              _ ≤ marginT B m * d (k + i) * c := e1.trans (e2.trans e3)
              _ = marginT B m * c * d (k + i) := by ring
          exact le_of_mul_le_mul_right this hd0
        have e5 : marginT B m * c = marginT B m * x * m := by rw [hx]; push_cast; ring
        have e6 : (q : ℤ) * G ≤ marginT B c := by
          have : (q : ℤ) * G * m ≤ marginT B c * m := by
            rw [e5] at e4
            calc (q : ℤ) * G * m ≤ marginT B m * x * m := e4
              _ = (x * marginT B m) * m := by ring
              _ ≤ marginT B c * m := mul_le_mul_of_nonneg_right hTmc hm0'.le
          exact le_of_mul_le_mul_right this hm0'
        have : ((q * gapP c : ℕ) : ℤ) ≤ (q : ℤ) * G := by exact_mod_cast hGc
        push_cast at this ⊢
        linarith
      · have : 2 * properSum c ≤ 2 * q * properSum c := Nat.mul_le_mul_right _ (by omega)
        omega
      · split_ifs <;> omega
    obtain ⟨hcond', hG'⟩ := transfer (a := 0) (A := c) D.hB I.hcond hq (by simp) hqndvd hc1
      (by have := hstepq.1.1; unfold Step at *; simpa [Nat.factorization_eq_zero_of_not_dvd hqndvd] using this)
      (by have := hstepq.1.2; simpa [Nat.factorization_eq_zero_of_not_dvd hqndvd] using this)
    refine ⟨c * q, by nlinarith [hq.one_lt], ?_⟩
    have hpf : (c * q).primeFactors = insert q c.primeFactors := by
      rw [Nat.primeFactors_mul hc0 hq.ne_zero, hq.primeFactors, union_comm]; rfl
    refine ⟨dvd_mul_of_dvd_left ⟨x, hx⟩ _, ?_, hcond', hG'.trans I.hG, ?_, ?_⟩
    · -- `cq ∣ n`
      rw [hy]
      exact Nat.mul_dvd_mul_left c ((Nat.Coprime.dvd_mul_left
        ((Nat.Prime.coprime_iff_not_dvd hq).2 hqndvd)).1 (by rw [← hy]; exact Nat.dvd_of_mem_primeFactors hqn))
    · intro p hp hplt
      rw [hpf, mem_insert] at hp
      rcases hp with rfl | hp
      · exact step_mul_prime D.hB hcpos hq hq (fun h => absurd rfl h) hstepq.1 hstepq.2
      · exfalso
        have h1 := hfull p hp
        have : (c * q).factorization p = c.factorization p := by
          rw [Nat.factorization_mul hc0 hq.ne_zero, Finsupp.add_apply, hq.factorization]
          have : q ≠ p := fun h => hqc (h ▸ hp)
          simp [this]
        omega
    · intro p hp q' hq'
      rw [hpf] at hp hq'
      rw [mem_insert] at hp
      have hq'n := (mem_sdiff.1 hq').1
      have hq'c : q' ∉ insert q c.primeFactors := (mem_sdiff.1 hq').2
      rw [mem_insert, not_or] at hq'c
      rcases hp with rfl | hp
      · have := min'_le _ q' (mem_sdiff.2 ⟨hq'n, hq'c.2⟩)
        rw [← hqdef] at this
        exact lt_of_le_of_ne this (Ne.symm hq'c.1)
      · exact I.hsmall p hp q' (mem_sdiff.2 ⟨hq'n, hq'c.2⟩)

/-- **Proposition 4 of `erdos470-i/arithmetic`**, in the core's notation: under the data `KeyData`, the excess
`E = σ(n) - 2n` is a positive integer below `B` missing from `𝒫(m)`. -/
theorem key {B n m k r G : ℕ} {d : ℕ → ℕ} (D : KeyData B n m k r G d) :
    0 < LeanProofs.excess n ∧ LeanProofs.excess n < B ∧ (LeanProofs.excess n).toNat ∉ LeanProofs.subsetSums m := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd D.hodd (by decide)
  have hm0 : m ≠ 0 := by rintro rfl; exact hn0 (Nat.eq_zero_of_zero_dvd D.hmn)
  -- the invariant reaches `n`
  have I0 : KeyInv B n m G m :=
    ⟨dvd_refl m, D.hmn, D.hcond, D.hG, D.hstep, D.hsmall⟩
  have reach : ∀ s c, n - c = s → KeyInv B n m G c → KeyInv B n m G n := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro c hs I
      by_cases hcn : c = n
      · exact hcn ▸ I
      · obtain ⟨c', hcc', I'⟩ := keyInv_step D I hcn
        have hc'n : c' ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) I'.hcn
        exact ih (n - c') (by omega) c' rfl I'
  have In := reach _ m rfl I0
  have hweird := D.hweird
  rw [LeanProofs.weird_iff_excess_not_mem] at hweird
  obtain ⟨hE0, hEnot⟩ := hweird
  refine ⟨hE0, ?_, ?_⟩
  · by_contra hEB
    push Not at hEB
    have hn1 : 1 < n := one_lt_of_intervalCond D.hB (Nat.pos_of_ne_zero hn0) In.hcond
    have hL := properSum_lt_two_mul D.hodd hn1 D.hdef
    have hL2 := two_mul_le_properSum_of_intervalCond In.hcond (Nat.pos_of_ne_zero hn0)
    have hE := excess_eq_properSum_sub hn0
    apply hEnot
    rw [← mem_ppSums_iff]
    apply In.hcond.1
    · omega
    · omega
  · intro hmem
    apply hEnot
    rw [← mem_ppSums_iff] at hmem ⊢
    refine sums_mono ?_ hmem
    intro e he
    rw [Nat.mem_properDivisors] at he ⊢
    exact ⟨dvd_trans he.1 D.hmn, lt_of_lt_of_le he.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) D.hmn)⟩

end LeanProofs.OddWeird
