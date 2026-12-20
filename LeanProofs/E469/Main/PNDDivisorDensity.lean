-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PNDDivisorDensity.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PNDCountingReduction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
# Divisor density for primitive nondeficient integers

This file formalizes the elementary divisor-density input in Avidon's
counting argument.  Prime factors are listed with multiplicity in decreasing
order.  We use a rounded constant, which is harmless for the later counting
estimate and avoids any appeal to real logarithm rounding.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators ArithmeticFunction.sigma

/-! ## Divisor-sum growth under multiplication by a prime -/

private theorem sigma_prime_pow_eq_sum {p e : Nat} (hp : p.Prime) :
    sigma (p ^ e) = Finset.sum (Finset.range (e + 1)) fun j => p ^ j := by
  simpa [sigma] using ArithmeticFunction.sigma_one_apply_prime_pow hp

private theorem pow_le_sigma_prime_pow {p e : Nat} (hp : p.Prime) :
    p ^ e <= sigma (p ^ e) := by
  rw [sigma_prime_pow_eq_sum hp]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))

private theorem sigma_prime_pow_succ_le {p e : Nat} (hp : p.Prime) :
    sigma (p ^ (e + 1)) <= (p + 1) * sigma (p ^ e) := by
  have hrec : sigma (p ^ (e + 1)) = sigma (p ^ e) + p ^ (e + 1) := by
    rw [sigma_prime_pow_eq_sum hp, sigma_prime_pow_eq_sum hp,
      Finset.sum_range_succ]
  have hpow : p ^ (e + 1) <= p * sigma (p ^ e) := by
    rw [pow_succ]
    simpa [mul_comm] using Nat.mul_le_mul_left p (pow_le_sigma_prime_pow hp)
  rw [hrec]
  calc
    sigma (p ^ e) + p ^ (e + 1) <=
        sigma (p ^ e) + p * sigma (p ^ e) := Nat.add_le_add_left hpow _
    _ = (p + 1) * sigma (p ^ e) := by ring

/-- Multiplying a positive integer by a prime increases its divisor sum by
at most the factor `p + 1`, even when that prime already divides the integer. -/
theorem sigma_mul_prime_le {n p : Nat} (hn : 0 < n) (hp : p.Prime) :
    sigma (n * p) <= sigma n * (p + 1) := by
  let e := n.factorization p
  let r := ordCompl[p] n
  have hrpos : 0 < r := Nat.ordCompl_pos p hn.ne'
  have hcop : (p ^ e).Coprime r := (Nat.coprime_ordCompl hp hn.ne').pow_left e
  have hcop' : (p ^ (e + 1)).Coprime r :=
    (Nat.coprime_ordCompl hp hn.ne').pow_left (e + 1)
  have hnfac : p ^ e * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hnpfac : p ^ (e + 1) * r = n * p := by
    rw [pow_succ, mul_assoc, mul_comm p r, ← mul_assoc, hnfac]
  calc
    sigma (n * p) = sigma (p ^ (e + 1) * r) := congrArg sigma hnpfac.symm
    _ = sigma (p ^ (e + 1)) * sigma r := sigma_mul_of_coprime hcop'
    _ <= ((p + 1) * sigma (p ^ e)) * sigma r := by
      exact Nat.mul_le_mul_right (sigma r) (sigma_prime_pow_succ_le hp)
    _ = sigma n * (p + 1) := by
      rw [← hnfac, sigma_mul_of_coprime hcop]
      ring

/-- Rational abundancy-index form of `sigma_mul_prime_le`. -/
theorem abundancyIndex_mul_prime_le {n p : Nat} (hn : 0 < n) (hp : p.Prime) :
    (n * p).abundancyIndex <=
      n.abundancyIndex * (1 + (p : Rat)⁻¹) := by
  rw [abundancyIndex_eq_sigma_div, abundancyIndex_eq_sigma_div]
  have hp0 : (p : Rat) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast hn.ne'
  have hcast : (sigma (n * p) : Rat) <= (sigma n * (p + 1) : Nat) := by
    exact_mod_cast sigma_mul_prime_le hn hp
  calc
    (sigma (n * p) : Rat) / (n * p : Nat) <=
        (sigma n * (p + 1) : Nat) / (n * p : Nat) := by gcongr
    _ = (sigma n : Rat) / (n : Rat) * (1 + (p : Rat)⁻¹) := by
      push_cast
      field_simp [hn0, hp0]

private theorem prod_one_add_nat_inv_nonneg (l : List Nat) :
    (0 : Rat) <= (l.map fun q : Nat => 1 + (q : Rat)⁻¹).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
      have hq : (0 : Rat) <= (q : Rat) := by exact_mod_cast Nat.zero_le q
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hq)) ih

/-- Iteration of the prime-multiplication bound along a list. -/
theorem abundancyIndex_mul_primeList_le {u : Nat} {l : List Nat}
    (hu : 0 < u) (hprime : forall p, p ∈ l -> p.Prime) :
    (u * l.prod).abundancyIndex <=
      u.abundancyIndex * (l.map fun p : Nat => 1 + (p : Rat)⁻¹).prod := by
  induction l generalizing u with
  | nil => simp
  | cons p l ih =>
      have hp : p.Prime := hprime p (by simp)
      have hlprime : forall q, q ∈ l -> q.Prime := by
        intro q hq
        exact hprime q (by simp [hq])
      have hup : 0 < u * p := Nat.mul_pos hu hp.pos
      have hstep := abundancyIndex_mul_prime_le hu hp
      have htail := ih hup hlprime
      have hprodNonneg :
          (0 : Rat) <= (l.map fun q : Nat => 1 + (q : Rat)⁻¹).prod := by
        exact prod_one_add_nat_inv_nonneg l
      have hfinal :
          (u * p * l.prod).abundancyIndex <=
            u.abundancyIndex *
              ((p :: l).map fun q : Nat => 1 + (q : Rat)⁻¹).prod := by
        calc
          (u * p * l.prod).abundancyIndex <=
              (u * p).abundancyIndex *
                (l.map fun q : Nat => 1 + (q : Rat)⁻¹).prod := htail
          _ <= (u.abundancyIndex * (1 + (p : Rat)⁻¹)) *
                (l.map fun q : Nat => 1 + (q : Rat)⁻¹).prod := by
                exact mul_le_mul_of_nonneg_right hstep hprodNonneg
          _ = u.abundancyIndex *
                ((p :: l).map fun q : Nat => 1 + (q : Rat)⁻¹).prod := by simp [mul_assoc]
      simpa only [List.prod_cons, mul_assoc] using hfinal

/-! ## Elementary rational product estimates -/

private theorem one_add_pow_le_one_add_two_mul (t : Rat) (k : Nat)
    (ht : 0 <= t) (hsmall : 2 * (k : Rat) * t <= 1) :
    (1 + t) ^ k <= 1 + 2 * (k : Rat) * t := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsmall' : 2 * (k : Rat) * t <= 1 := by
        have hk : (k : Rat) <= (k + 1 : Nat) := by exact_mod_cast Nat.le_succ k
        nlinarith
      have hih := ih hsmall'
      have hfac : 0 <= 1 + t := by linarith
      rw [pow_succ]
      calc
        (1 + t) ^ k * (1 + t) <=
            (1 + 2 * (k : Rat) * t) * (1 + t) :=
              mul_le_mul_of_nonneg_right hih hfac
        _ <= 1 + 2 * ((k + 1 : Nat) : Rat) * t := by
              push_cast
              nlinarith [mul_nonneg (sub_nonneg.mpr hsmall') ht]

private theorem prod_one_add_inv_le_pow {l : List Nat} {a : Nat}
    (ha : 0 < a) (hlower : forall q, q ∈ l -> a <= q) :
    (l.map fun q : Nat => 1 + (q : Rat)⁻¹).prod <=
      (1 + (a : Rat)⁻¹) ^ l.length := by
  induction l with
  | nil => simp
  | cons q l ih =>
      have haq : (a : Rat) <= (q : Rat) := by exact_mod_cast hlower q (by simp)
      have harat : (0 : Rat) < a := by exact_mod_cast ha
      have hqpos : (0 : Rat) < q := by
        exact_mod_cast lt_of_lt_of_le ha (hlower q (by simp))
      have hinv : (q : Rat)⁻¹ <= (a : Rat)⁻¹ := by
        exact (inv_le_inv₀ hqpos harat).mpr haq
      have htail : forall r, r ∈ l -> a <= r := by
        intro r hr
        exact hlower r (by simp [hr])
      have hleft : 1 + (q : Rat)⁻¹ <= 1 + (a : Rat)⁻¹ := by linarith
      have htailNonneg :
          0 <= (l.map fun r : Nat => 1 + (r : Rat)⁻¹).prod := by
        exact prod_one_add_nat_inv_nonneg l
      calc
        ((q :: l).map fun r : Nat => 1 + (r : Rat)⁻¹).prod <=
            (1 + (a : Rat)⁻¹) *
              (l.map fun r : Nat => 1 + (r : Rat)⁻¹).prod := by
          simpa using mul_le_mul_of_nonneg_right hleft htailNonneg
        _ <= (1 + (a : Rat)⁻¹) * (1 + (a : Rat)⁻¹) ^ l.length := by
          exact mul_le_mul_of_nonneg_left (ih htail) (by positivity)
        _ = (1 + (a : Rat)⁻¹) ^ l.length * (1 + (a : Rat)⁻¹) := by ring
        _ = (1 + (a : Rat)⁻¹) ^ (q :: l).length := by simp [pow_succ]

/-! ## Decreasing prime factors -/

/-- Prime factors with multiplicity, arranged in decreasing order. -/
def descendingPrimeFactors (n : Nat) : List Nat := n.primeFactorsList.reverse

theorem descendingPrimeFactors_prod {n : Nat} (hn : n ≠ 0) :
    (descendingPrimeFactors n).prod = n := by
  simp [descendingPrimeFactors, Nat.prod_primeFactorsList hn]

theorem descendingPrimeFactors_sorted (n : Nat) :
    (descendingPrimeFactors n).SortedGE := by
  simpa [descendingPrimeFactors] using (Nat.primeFactorsList_sorted n).reverse

theorem prime_of_mem_descendingPrimeFactors {n p : Nat}
    (hp : p ∈ descendingPrimeFactors n) : p.Prime := by
  exact Nat.prime_of_mem_primeFactorsList (by simpa [descendingPrimeFactors] using hp)

private theorem two_pow_length_le_prod_of_primes {l : List Nat}
    (hprime : forall p, p ∈ l -> p.Prime) : 2 ^ l.length <= l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
      calc
        2 ^ (p :: l).length = 2 * 2 ^ l.length := by simp [pow_succ, mul_comm]
        _ <= p * l.prod := Nat.mul_le_mul (hprime p (by simp)).two_le
          (ih (by intro q hq; exact hprime q (by simp [hq])))
        _ = (p :: l).prod := by simp

theorem descendingPrimeFactors_length_le_log {n x : Nat} (hn : n ≠ 0)
    (hnx : n <= x) : (descendingPrimeFactors n).length <= Nat.log 2 x := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc
    2 ^ (descendingPrimeFactors n).length <=
        (descendingPrimeFactors n).prod :=
      two_pow_length_le_prod_of_primes (fun p hp => prime_of_mem_descendingPrimeFactors hp)
    _ = n := descendingPrimeFactors_prod hn
    _ <= x := hnx

/-! ## A rounded form of Avidon's prime-factor bound -/

private theorem abundancyIndex_le_two_sub_inv_of_deficient {n : Nat}
    (hn : Deficient n) :
    n.abundancyIndex <= 2 - (n : Rat)⁻¹ := by
  have hnrat : (0 : Rat) < n := by exact_mod_cast hn.1
  have hn0 : (n : Rat) ≠ 0 := ne_of_gt hnrat
  rw [abundancyIndex_eq_sigma_div]
  apply (div_le_iff₀ hnrat).2
  rw [sub_mul, inv_mul_cancel₀ hn0]
  have hsucc : sigma n + 1 <= 2 * n := Nat.succ_le_of_lt hn.2
  have hcast : (sigma n : Rat) + 1 <= 2 * (n : Rat) := by
    exact_mod_cast hsucc
  linarith

private theorem pnd_prime_le_of_prefix {m p u C : Nat} {pre : List Nat}
    (hm : PND m) (hfactor : pre.prod * u = m)
    (hpmem : p ∈ pre) (hprime : forall q, q ∈ pre -> q.Prime)
    (hpmin : forall q, q ∈ pre -> p <= q) (hlen : pre.length <= C) :
    p <= 4 * C * u + 1 := by
  have hkpos : 0 < pre.length := List.length_pos_of_mem hpmem
  have hu : 0 < u := by
    by_contra h
    have hu0 : u = 0 := Nat.eq_zero_of_not_pos h
    rw [hu0, mul_zero] at hfactor
    exact hm.1.1.ne' hfactor.symm
  have hprodTwo : 2 <= pre.prod := by
    calc
      2 <= 2 ^ pre.length := by
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hkpos
      _ <= pre.prod := two_pow_length_le_prod_of_primes hprime
  have hudvd : u ∣ m := ⟨pre.prod, by simpa [mul_comm] using hfactor.symm⟩
  have hult : u < m := by
    rw [← hfactor]
    nlinarith
  have hudef : Deficient u := hm.deficient_of_dvd_lt hudvd hult
  by_contra hbound
  have hpbig : 4 * C * u + 1 < p := Nat.lt_of_not_ge hbound
  let k := pre.length
  let a := 4 * k * u
  have hk : 0 < k := hkpos
  have hkC : k <= C := hlen
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hap : a < p := by
    dsimp [a]
    calc
      4 * k * u <= 4 * C * u := by gcongr
      _ < p := lt_trans (Nat.lt_succ_self _) hpbig
  have halower : forall q, q ∈ pre -> a <= q := by
    intro q hq
    exact (Nat.le_of_lt hap).trans (hpmin q hq)
  have hlist := abundancyIndex_mul_primeList_le hu hprime
  have hmindex : m.abundancyIndex <=
      u.abundancyIndex *
        (pre.map fun q : Nat => 1 + (q : Rat)⁻¹).prod := by
    have heq : u * pre.prod = m := by simpa [mul_comm] using hfactor
    simpa [heq] using hlist
  have hprodUpper := prod_one_add_inv_le_pow (l := pre) ha halower
  let t : Rat := (a : Rat)⁻¹
  have ht : 0 <= t := by dsimp [t]; positivity
  have harat : (0 : Rat) < a := by exact_mod_cast ha
  have hsmall : 2 * (k : Rat) * t <= 1 := by
    have hnum : (2 : Rat) * k <= a := by
      exact_mod_cast (show 2 * k <= a by
        dsimp [a]
        nlinarith)
    calc
      2 * (k : Rat) * t = (2 * (k : Rat)) / (a : Rat) := by
        simp [t, div_eq_mul_inv]
      _ <= 1 := (div_le_one harat).2 hnum
  have hpowUpper := one_add_pow_le_one_add_two_mul t k ht hsmall
  have hprodLinear :
      (pre.map fun q : Nat => 1 + (q : Rat)⁻¹).prod <=
        1 + 2 * (k : Rat) * t := by
    exact hprodUpper.trans (by simpa [k, t] using hpowUpper)
  have huRat : (0 : Rat) < u := by exact_mod_cast hu
  have hkRat : (0 : Rat) < k := by exact_mod_cast hk
  have hlinearEq :
      1 + 2 * (k : Rat) * t = 1 + ((2 * u : Nat) : Rat)⁻¹ := by
    dsimp [t, a]
    push_cast
    field_simp
    ring
  have hprodFinal :
      (pre.map fun q : Nat => 1 + (q : Rat)⁻¹).prod <=
        1 + ((2 * u : Nat) : Rat)⁻¹ := by
    rw [← hlinearEq]
    exact hprodLinear
  have huindex : u.abundancyIndex <= 2 - (u : Rat)⁻¹ :=
    abundancyIndex_le_two_sub_inv_of_deficient hudef
  have huindexNonneg : (0 : Rat) <= u.abundancyIndex := by
    rw [abundancyIndex_eq_sigma_div]
    positivity
  have hfacNonneg : (0 : Rat) <= 1 + ((2 * u : Nat) : Rat)⁻¹ := by positivity
  have hstrict :
      (2 - (u : Rat)⁻¹) * (1 + ((2 * u : Nat) : Rat)⁻¹) < 2 := by
    push_cast
    field_simp
    nlinarith
  have hmLt : m.abundancyIndex < 2 :=
    hmindex.trans_lt <|
      (mul_le_mul_of_nonneg_left hprodFinal huindexNonneg).trans_lt <|
        (mul_le_mul_of_nonneg_right huindex hfacNonneg).trans_lt hstrict
  exact (not_lt_of_ge (two_le_abundancyIndex_of_nondeficient hm.1)) hmLt

/-- Avidon's Lemma 4 with a rounded integer logarithm.  If the prime factors
of `m` are listed in decreasing order with multiplicity, each factor is at
most `4 log_2(x)` times the product of the factors after it, plus one. -/
theorem pnd_descendingPrimeFactor_le {m x i : Nat} (hm : PND m) (hmx : m <= x)
    (hi : i < (descendingPrimeFactors m).length) :
    (descendingPrimeFactors m)[i] <=
      4 * Nat.log 2 x * ((descendingPrimeFactors m).drop (i + 1)).prod + 1 := by
  let factors := descendingPrimeFactors m
  let pre := factors.take (i + 1)
  let tail := factors.drop (i + 1)
  let p := factors[i]
  have hm0 : m ≠ 0 := hm.1.1.ne'
  have hfactor : pre.prod * tail.prod = m := by
    have happ := List.take_append_drop (i + 1) factors
    have hprod : pre.prod * tail.prod = factors.prod := by
      rw [← List.prod_append, happ]
    exact hprod.trans (descendingPrimeFactors_prod hm0)
  have hpmem : p ∈ pre := by
    have hipre : i < pre.length := by
      simp [pre, factors, hi]
    simpa [pre, p, factors] using List.getElem_mem hipre
  have hprime : forall q, q ∈ pre -> q.Prime := by
    intro q hq
    apply prime_of_mem_descendingPrimeFactors
    exact List.mem_of_mem_take hq
  have hpmin : forall q, q ∈ pre -> p <= q := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hjbound : j <= i := by
      have hjlen : j < pre.length := hj
      simp [pre, factors] at hjlen
      omega
    have hjfull : j < factors.length := lt_of_le_of_lt hjbound hi
    have hsorted : factors.SortedGE := descendingPrimeFactors_sorted m
    have hle : factors[i] <= factors[j] :=
      hsorted.getElem_ge_getElem_of_le hjbound
    simpa [pre, p, factors] using hle
  have hlen : pre.length <= Nat.log 2 x := by
    calc
      pre.length <= factors.length := by
        simp [pre]
      _ <= Nat.log 2 x := descendingPrimeFactors_length_le_log hm0 hmx
  simpa [p, tail] using
    pnd_prime_le_of_prefix hm hfactor hpmem hprime hpmin hlen

/-! ## Near-divisor selection from a tail bound -/

/-- Each entry is at most `B` times the product of the entries following it. -/
def TailControlled (B : Nat) : List Nat -> Prop
  | [] => True
  | p :: tail => p <= B * tail.prod /\ TailControlled B tail

/-- A tail-controlled factor list has a divisor immediately below every
threshold, within the multiplicative factor `B`. -/
theorem exists_near_divisor_of_tailControlled {B D : Nat} {l : List Nat}
    (_hB : 0 < B) (hpos : forall p, p ∈ l -> 0 < p) (hctrl : TailControlled B l)
    (hDpos : 0 < D) (hDlt : D < l.prod) :
    exists d, d ∣ l.prod /\ d <= D /\ D < B * d := by
  induction l generalizing D with
  | nil => simp at hDlt; omega
  | cons p l ih =>
      have hp : 0 < p := hpos p (by simp)
      have hlpos : forall q, q ∈ l -> 0 < q := by
        intro q hq
        exact hpos q (by simp [hq])
      have hr : 0 < l.prod := List.prod_pos hlpos
      have hpbound : p <= B * l.prod := hctrl.1
      have htail : TailControlled B l := hctrl.2
      simp only [List.prod_cons] at hDlt ⊢
      by_cases hDr : D < l.prod
      · rcases ih hlpos htail hDpos hDr with ⟨d, hdvd, hdD, hnear⟩
        exact ⟨d, hdvd.trans (dvd_mul_left l.prod p), hdD, hnear⟩
      · have hrD : l.prod <= D := Nat.le_of_not_gt hDr
        by_cases hDp : D < p
        · exact ⟨l.prod, dvd_mul_left l.prod p, hrD, lt_of_lt_of_le hDp hpbound⟩
        · have hpD : p <= D := Nat.le_of_not_gt hDp
          let E := D / p
          have hEpos : 0 < E := Nat.div_pos hpD hp
          have hElt : E < l.prod := by
            exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using hDlt)
          rcases ih hlpos htail hEpos hElt with ⟨e, hedvd, heE, hEnear⟩
          refine ⟨p * e, ?_, ?_, ?_⟩
          · exact Nat.mul_dvd_mul_left p hedvd
          · calc
              p * e <= p * (D / p) := Nat.mul_le_mul_left p heE
              _ <= D := by simpa [mul_comm] using Nat.div_mul_le_self D p
          · have hDnext : D < p * (E + 1) := by
              simpa [E, mul_comm] using Nat.lt_mul_div_succ D hp
            have hEsucc : E + 1 <= B * e := Nat.succ_le_of_lt hEnear
            calc
              D < p * (E + 1) := hDnext
              _ <= p * (B * e) := Nat.mul_le_mul_left p hEsucc
              _ = B * (p * e) := by ring

private theorem tailControlled_of_getElem {B : Nat} {l : List Nat}
    (h : forall i, (hi : i < l.length) ->
      l[i] <= B * (l.drop (i + 1)).prod) : TailControlled B l := by
  induction l with
  | nil => trivial
  | cons p l ih =>
      constructor
      · have hh := h 0 (by simp)
        change p <= B * l.prod at hh
        exact hh
      · apply ih
        intro i hi
        have hh := h (i + 1) (by simpa using hi)
        change l[i] <= B * (l.drop (i + 1)).prod at hh
        exact hh

/-- The rounded divisor-density constant used below. -/
def pndDivisorDensityConstant (x : Nat) : Nat := 4 * Nat.log 2 x + 1

theorem pndDivisorDensityConstant_pos (x : Nat) :
    0 < pndDivisorDensityConstant x := by
  simp [pndDivisorDensityConstant]

theorem pnd_descendingPrimeFactors_tailControlled {m x : Nat}
    (hm : PND m) (hmx : m <= x) :
    TailControlled (pndDivisorDensityConstant x) (descendingPrimeFactors m) := by
  apply tailControlled_of_getElem
  intro i hi
  have hprimeBound := pnd_descendingPrimeFactor_le hm hmx hi
  have htailPos : 0 < ((descendingPrimeFactors m).drop (i + 1)).prod := by
    apply List.prod_pos
    intro q hq
    exact (prime_of_mem_descendingPrimeFactors (List.mem_of_mem_drop hq)).pos
  calc
    (descendingPrimeFactors m)[i] <=
        4 * Nat.log 2 x * ((descendingPrimeFactors m).drop (i + 1)).prod + 1 :=
      hprimeBound
    _ <= 4 * Nat.log 2 x * ((descendingPrimeFactors m).drop (i + 1)).prod +
        ((descendingPrimeFactors m).drop (i + 1)).prod := by
      exact Nat.add_le_add_left htailPos _
    _ = pndDivisorDensityConstant x *
        ((descendingPrimeFactors m).drop (i + 1)).prod := by
      simp [pndDivisorDensityConstant]
      ring

/-- A strong near-divisor form of Avidon's divisor-density corollary. -/
theorem pnd_exists_near_divisor {m x D : Nat} (hm : PND m) (hmx : m <= x)
    (hDpos : 0 < D) (hDlt : D < m) :
    exists d, d ∣ m /\ d <= D /\ D < pndDivisorDensityConstant x * d := by
  let factors := descendingPrimeFactors m
  have hmprod : factors.prod = m := descendingPrimeFactors_prod hm.1.1.ne'
  have hpos : forall p, p ∈ factors -> 0 < p := by
    intro p hp
    exact (prime_of_mem_descendingPrimeFactors hp).pos
  have hctrl : TailControlled (pndDivisorDensityConstant x) factors :=
    pnd_descendingPrimeFactors_tailControlled hm hmx
  rcases exists_near_divisor_of_tailControlled
      (pndDivisorDensityConstant_pos x) hpos hctrl hDpos (by simpa [hmprod] using hDlt) with
    ⟨d, hdvd, hdD, hnear⟩
  exact ⟨d, by simpa [hmprod] using hdvd, hdD, hnear⟩

/-- Manuscript-shaped divisor density.  The square in the denominator is
retained to match the later interval argument, although the preceding theorem
actually proves the stronger one-factor estimate. -/
theorem pnd_divisor_density {m x D : Nat} (hm : PND m) (hmx : m <= x)
    (hDpos : 0 < D) (hDlt : D < m) :
    exists d, d ∣ m /\ D / (pndDivisorDensityConstant x) ^ 2 < d /\ d <= D := by
  rcases pnd_exists_near_divisor hm hmx hDpos hDlt with ⟨d, hdvd, hdD, hnear⟩
  let B := pndDivisorDensityConstant x
  have hB : 0 < B := pndDivisorDensityConstant_pos x
  have hBB : B <= B ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right B hB
  have hwide : D < B ^ 2 * d :=
    hnear.trans_le (Nat.mul_le_mul_right d hBB)
  have hquot : D / B ^ 2 < d :=
    (Nat.div_lt_iff_lt_mul (pow_pos hB 2)).2 (by simpa [mul_comm] using hwide)
  exact ⟨d, hdvd, hquot, hdD⟩

end

end LeanProofs.E469.Main
