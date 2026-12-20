-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PNDQuotientInjection.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PNDDivisorDensity
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Quotient encodings for the PND counting argument

This file develops the arithmetic injection behind Avidon's interval cases.
The first layer moves a divisor into the exponent-one part of a number.  The
second layer records which canonical data survive after that divisor is
removed.  The final layer separates different squarefree removed divisors by
their abundancy indices.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators ArithmeticFunction.sigma

/-- Remove from `e` every prime power already supplied by `q`. -/
def squarefreeReduction (e q : Nat) : Nat := e / e.gcd q

/-- If `q` and `f` are coprime and `e` divides `q * f`, removing
`gcd(e,q)` from `e` leaves a divisor of `f`.  The second conclusion is the
integer form of the lower bound `e / q <= squarefreeReduction e q`. -/
theorem squarefreeReduction_dvd_and_lower {e q f : Nat}
    (he : 0 < e) (hq : 0 < q) (_hf : 0 < f) (hqf : q.Coprime f)
    (hediv : e ∣ q * f) :
    squarefreeReduction e q ∣ f /\ e <= q * squarefreeReduction e q := by
  obtain ⟨a, b, ha, hb, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hediv
  have habpos : 0 < a * b := by simpa [heq] using he
  have hapos : 0 < a := by
    by_contra ha0
    have : a = 0 := Nat.eq_zero_of_not_pos ha0
    simp [this] at habpos
  have hbq : b.Coprime q := hqf.symm.coprime_dvd_left hb
  have hgcd : (a * b).gcd q = a := by
    simpa [mul_comm] using Nat.gcd_mul_of_coprime_of_dvd hbq ha
  have hreduction : squarefreeReduction e q = b := by
    rw [squarefreeReduction, heq, hgcd]
    exact Nat.mul_div_cancel_left b hapos
  constructor
  · simpa [hreduction] using hb
  · rw [hreduction, heq]
    exact Nat.mul_le_mul_right b (Nat.le_of_dvd hq ha)

/-- Specialization to the canonical powerful and exponent-one parts. -/
theorem squarefreeReduction_dvd_squarefreePart {m e : Nat} (hm : 0 < m)
    (he : 0 < e) (hediv : e ∣ m) :
    squarefreeReduction e (powerfulPart m) ∣ squarefreePart m /\
      e <= powerfulPart m * squarefreeReduction e (powerfulPart m) := by
  have hparts := powerfulPart_pos_and_squarefreePart_pos hm
  apply squarefreeReduction_dvd_and_lower he hparts.1 hparts.2
    (powerfulPart_coprime_squarefreePart hm.ne')
  simpa [powerfulPart_mul_squarefreePart hm.ne'] using hediv

/-- A prime `p` is a largest prime factor of `n`. -/
def IsLargestPrimeFactor (n p : Nat) : Prop :=
  p.Prime /\ p ∣ n /\ forall r, r.Prime -> r ∣ n -> r <= p

/-- A total canonical choice of largest prime factor.  The default branch is
used only for `0` and `1`. -/
noncomputable def largestPrimeFactor (n : Nat) : Nat :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

theorem primeFactors_nonempty_of_one_lt {n : Nat} (hn : 1 < n) :
    n.primeFactors.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hzeroOrOne := Nat.primeFactors_eq_empty.mp hempty
  omega

/-- The canonical choice is a largest prime factor for every `n > 1`. -/
theorem largestPrimeFactor_spec {n : Nat} (hn : 1 < n) :
    IsLargestPrimeFactor n (largestPrimeFactor n) := by
  classical
  have hnonempty := primeFactors_nonempty_of_one_lt hn
  have hmem : largestPrimeFactor n ∈ n.primeFactors := by
    simpa [largestPrimeFactor, hnonempty] using
      Finset.max'_mem n.primeFactors hnonempty
  refine ⟨Nat.prime_of_mem_primeFactors hmem,
    Nat.dvd_of_mem_primeFactors hmem, ?_⟩
  intro r hr hrdvd
  have hrmem : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hrdvd, (by omega : n ≠ 0)⟩
  simpa [largestPrimeFactor, hnonempty] using
    Finset.le_max' n.primeFactors r hrmem

theorem IsLargestPrimeFactor.prime {n p : Nat} (h : IsLargestPrimeFactor n p) :
    p.Prime := h.1

theorem IsLargestPrimeFactor.dvd {n p : Nat} (h : IsLargestPrimeFactor n p) :
    p ∣ n := h.2.1

/-- A largest prime survives division by a positive divisor smaller than it. -/
theorem IsLargestPrimeFactor.div {n p d : Nat} (hp : IsLargestPrimeFactor n p)
    (hn : 0 < n) (hd : 0 < d) (hdvd : d ∣ n) (hdp : d < p) :
    IsLargestPrimeFactor (n / d) p := by
  have hquotpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd
  have hpnotd : ¬p ∣ d := by
    intro hpd
    exact (not_le_of_gt hdp) (Nat.le_of_dvd hd hpd)
  have hpdvdquot : p ∣ n / d := by
    have hmul : p ∣ (n / d) * d := by
      simpa [Nat.div_mul_cancel hdvd] using hp.dvd
    exact (hp.prime.dvd_mul.mp hmul).resolve_right hpnotd
  refine ⟨hp.prime, hpdvdquot, ?_⟩
  intro r hr hrdvd
  have hquotdvd : n / d ∣ n :=
    ⟨d, (Nat.div_mul_cancel hdvd).symm⟩
  exact hp.2.2 r hr (hrdvd.trans hquotdvd)

/-- The paper's `d <= sqrt(p) / 2` cutoff is more than enough to retain the
largest prime after division. -/
theorem IsLargestPrimeFactor.div_of_twice_le_sqrt {n p d : Nat}
    (hp : IsLargestPrimeFactor n p) (hn : 0 < n) (hd : 0 < d)
    (hdvd : d ∣ n) (hsmall : 2 * d <= p.sqrt) :
    IsLargestPrimeFactor (n / d) p := by
  apply hp.div hn hd hdvd
  calc
    d <= 2 * d := by omega
    _ <= p.sqrt := hsmall
    _ < p := Nat.sqrt_lt_self hp.prime.one_lt

/-- Dividing by a divisor of the canonical exponent-one part does not alter
the canonical powerful part. -/
theorem powerfulPart_div_eq {m d : Nat} (hm : 0 < m) (hd : 0 < d)
    (hdsq : d ∣ squarefreePart m) :
    powerfulPart (m / d) = powerfulPart m := by
  have hsqdivm : squarefreePart m ∣ m := by
    exact ⟨powerfulPart m, by
      simpa [mul_comm] using (powerfulPart_mul_squarefreePart hm.ne').symm⟩
  have hdm : d ∣ m := hdsq.trans hsqdivm
  have hquot : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) hd
  apply Nat.eq_of_factorization_eq
    (powerfulPart_pos_and_squarefreePart_pos hquot).1.ne'
    (powerfulPart_pos_and_squarefreePart_pos hm).1.ne'
  intro p
  rw [factorization_powerfulPart, factorization_powerfulPart]
  rw [repeatedFactorization, repeatedFactorization, Finsupp.filter_apply,
    Finsupp.filter_apply]
  have hdfact : d.factorization p <= (squarefreePart m).factorization p :=
    (Nat.factorization_le_iff_dvd hd.ne'
      (powerfulPart_pos_and_squarefreePart_pos hm).2.ne').2 hdsq p
  rw [factorization_squarefreePart, singleFactorization,
    Finsupp.filter_apply] at hdfact
  have hquotfact :
      (m / d).factorization p = m.factorization p - d.factorization p := by
    exact congrArg (fun f : Nat →₀ Nat => f p) (Nat.factorization_div hdm)
  rw [hquotfact]
  split_ifs at hdfact ⊢ <;> omega

/-- A prime larger than the square root of the powerful part occurs only
once.  This is the large-prime, small-powerful-part reduction used before
Avidon's Lemma 8. -/
theorem factorization_eq_one_of_powerfulPart_lt_sq {m p : Nat} (hm : 0 < m)
    (hp : p.Prime) (hpm : p ∣ m) (hsmall : powerfulPart m < p ^ 2) :
    m.factorization p = 1 := by
  have hone : 1 <= m.factorization p :=
    (hp.dvd_iff_one_le_factorization hm.ne').mp hpm
  apply Nat.le_antisymm ?_ hone
  by_contra htwo
  have htwo' : 2 <= m.factorization p := by omega
  have hfactor : (powerfulPart m).factorization p = m.factorization p := by
    rw [factorization_powerfulPart, repeatedFactorization, Finsupp.filter_apply,
      if_pos htwo']
  have hp2dvd : p ^ 2 ∣ powerfulPart m := by
    apply (hp.pow_dvd_iff_le_factorization
      (powerfulPart_pos_and_squarefreePart_pos hm).1.ne').2
    rw [hfactor]
    exact htwo'
  exact (not_le_of_gt hsmall)
    (Nat.le_of_dvd (powerfulPart_pos_and_squarefreePart_pos hm).1 hp2dvd)

/-- All canonical data needed later are recoverable after removing a small
divisor of the exponent-one part. -/
theorem quotient_recovers_largestPrime_and_powerfulPart {m p d : Nat}
    (hm : 0 < m) (hp : IsLargestPrimeFactor m p) (hd : 0 < d)
    (hdsq : d ∣ squarefreePart m) (hsmall : 2 * d <= p.sqrt) :
    IsLargestPrimeFactor (m / d) p /\
      powerfulPart (m / d) = powerfulPart m := by
  have hsqdivm : squarefreePart m ∣ m := by
    exact ⟨powerfulPart m, by
      simpa [mul_comm] using (powerfulPart_mul_squarefreePart hm.ne').symm⟩
  exact ⟨hp.div_of_twice_le_sqrt hm hd (hdsq.trans hsqdivm) hsmall,
    powerfulPart_div_eq hm hd hdsq⟩

/-! ## Abundancy separates squarefree divisors -/

private def primeEulerFactor (p : Nat) : Rat := 1 + (p : Rat)⁻¹

private theorem Nat.Prime.dvd_finset_prod {p : Nat} (hp : p.Prime)
    {s : Finset Nat} {f : Nat -> Nat} (h : p ∣ s.prod f) :
    exists q, q ∈ s /\ p ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | insert q s hqs ih =>
      rw [Finset.prod_insert hqs] at h
      rcases hp.dvd_mul.mp h with hq | hs
      · exact ⟨q, Finset.mem_insert_self q s, hq⟩
      · rcases ih hs with ⟨r, hrs, hpr⟩
        exact ⟨r, Finset.mem_insert_of_mem hrs, hpr⟩

private theorem consecutive_primes_of_dvd_succ_le {p q : Nat}
    (hp : p.Prime) (hq : q.Prime) (hqp : q <= p) (hdiv : p ∣ q + 1) :
    p = 3 /\ q = 2 := by
  have hple : p <= q + 1 := Nat.le_of_dvd (Nat.succ_pos q) hdiv
  have hqnep : q ≠ p := by
    intro h
    subst q
    have hpone : p ∣ 1 :=
      (Nat.dvd_add_iff_left (m := 1) (dvd_refl p)).mpr
        (by simpa [add_comm] using hdiv)
    exact hp.not_dvd_one hpone
  have hpq : p = q + 1 := by omega
  by_cases hq2 : q = 2
  · omega
  · have hqodd : Odd q := hq.odd_of_ne_two hq2
    have hpeven : Even p := by simpa [hpq] using hqodd.add_one
    have hp2 : p = 2 := hp.even_iff.mp hpeven
    have hqTwo := hq.two_le
    omega

private theorem primeEulerFactor_eq_div {p : Nat} (hp : p.Prime) :
    primeEulerFactor p = ((p + 1 : Nat) : Rat) / (p : Rat) := by
  rw [primeEulerFactor, div_eq_mul_inv]
  push_cast
  field_simp [hp.ne_zero]

private theorem primeEulerProduct_eq_iff_cross {s t : Finset Nat}
    (hsprime : forall p, p ∈ s -> p.Prime)
    (htprime : forall p, p ∈ t -> p.Prime) :
    s.prod primeEulerFactor = t.prod primeEulerFactor <->
      s.prod (fun p => p + 1) * t.prod id =
        t.prod (fun p => p + 1) * s.prod id := by
  have hspos : 0 < s.prod id := Finset.prod_pos fun p hp => (hsprime p hp).pos
  have htpos : 0 < t.prod id := Finset.prod_pos fun p hp => (htprime p hp).pos
  have hsform : s.prod primeEulerFactor =
      (s.prod (fun p => p + 1) : Rat) / (s.prod id : Nat) := by
    calc
      s.prod primeEulerFactor =
          s.prod (fun p => ((p + 1 : Nat) : Rat) / (p : Rat)) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact primeEulerFactor_eq_div (hsprime p hp)
      _ = (s.prod (fun p => ((p + 1 : Nat) : Rat))) /
          s.prod (fun p => (p : Rat)) :=
        Finset.prod_div_distrib (s := s) (fun p => ((p + 1 : Nat) : Rat))
          (fun p => (p : Rat))
      _ = (s.prod (fun p => p + 1) : Rat) / (s.prod id : Nat) := by
        push_cast
        rfl
  have htform : t.prod primeEulerFactor =
      (t.prod (fun p => p + 1) : Rat) / (t.prod id : Nat) := by
    calc
      t.prod primeEulerFactor =
          t.prod (fun p => ((p + 1 : Nat) : Rat) / (p : Rat)) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact primeEulerFactor_eq_div (htprime p hp)
      _ = (t.prod (fun p => ((p + 1 : Nat) : Rat))) /
          t.prod (fun p => (p : Rat)) :=
        Finset.prod_div_distrib (s := t) (fun p => ((p + 1 : Nat) : Rat))
          (fun p => (p : Rat))
      _ = (t.prod (fun p => p + 1) : Rat) / (t.prod id : Nat) := by
        push_cast
        rfl
  rw [hsform, htform]
  have hs0 : ((s.prod (fun p : Nat => p) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast hspos.ne'
  have ht0 : ((t.prod (fun p : Nat => p) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast htpos.ne'
  have hsnum : (∏ p ∈ s, ((p : Rat) + 1)) =
      ((s.prod (fun p => p + 1) : Nat) : Rat) := by push_cast; rfl
  have htnum : (∏ p ∈ t, ((p : Rat) + 1)) =
      ((t.prod (fun p => p + 1) : Nat) : Rat) := by push_cast; rfl
  rw [hsnum, htnum]
  change
    (((s.prod (fun p => p + 1) : Nat) : Rat) /
        ((s.prod (fun p : Nat => p) : Nat) : Rat) =
      ((t.prod (fun p => p + 1) : Nat) : Rat) /
        ((t.prod (fun p : Nat => p) : Nat) : Rat)) <-> _
  rw [div_eq_div_iff hs0 ht0]
  exact_mod_cast Iff.rfl

private theorem primeEulerProduct_ne_of_max_mem_left {s t : Finset Nat} {p : Nat}
    (hdisj : Disjoint s t)
    (hsprime : forall q, q ∈ s -> q.Prime)
    (htprime : forall q, q ∈ t -> q.Prime)
    (hp : p ∈ s) (hmax : forall q, q ∈ s ∪ t -> q <= p) :
    s.prod primeEulerFactor ≠ t.prod primeEulerFactor := by
  intro heq
  have hcross := (primeEulerProduct_eq_iff_cross hsprime htprime).mp heq
  have hpprime := hsprime p hp
  have hpdvdRight : p ∣ t.prod (fun q => q + 1) * s.prod id := by
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) _
  have hpdvdLeft : p ∣ s.prod (fun q => q + 1) * t.prod id := by
    rw [hcross]
    exact hpdvdRight
  have hpnotT : ¬p ∣ t.prod id := by
    intro hpt
    rcases Nat.Prime.dvd_finset_prod hpprime hpt with ⟨q, hqt, hpq⟩
    have hpqeq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hpprime (htprime q hqt)).mp hpq
    subst q
    exact Finset.disjoint_left.mp hdisj hp hqt
  have hpnum : p ∣ s.prod (fun q => q + 1) :=
    (hpprime.dvd_mul.mp hpdvdLeft).resolve_right hpnotT
  rcases Nat.Prime.dvd_finset_prod hpprime hpnum with ⟨q, hqs, hpdq⟩
  have hqp : q <= p := hmax q (Finset.mem_union_left t hqs)
  obtain ⟨hp3, hq2⟩ :=
    consecutive_primes_of_dvd_succ_le hpprime (hsprime q hqs) hqp hpdq
  have hpS3 : 3 ∈ s := by simpa [hp3] using hp
  have hpS2 : 2 ∈ s := by simpa [hq2] using hqs
  have hs : s = {2, 3} := by
    ext r
    constructor
    · intro hrs
      have hrprime := hsprime r hrs
      have hrle : r <= 3 := by
        simpa [hp3] using hmax r (Finset.mem_union_left t hrs)
      have hrTwo := hrprime.two_le
      have : r = 2 \/ r = 3 := by omega
      simp [this]
    · intro hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hpS2
      · exact hpS3
  have ht : t = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨r, hrt⟩
    have hrprime := htprime r hrt
    have hrle : r <= 3 := by
      simpa [hp3] using hmax r (Finset.mem_union_right s hrt)
    have hrTwo := hrprime.two_le
    have hr : r = 2 \/ r = 3 := by omega
    rcases hr with rfl | rfl
    · exact (Finset.disjoint_left.mp hdisj hpS2 hrt)
    · exact (Finset.disjoint_left.mp hdisj hpS3 hrt)
  subst s
  subst t
  norm_num [primeEulerFactor] at heq

/-- Distinct positive squarefree integers have distinct abundancy indices. -/
theorem squarefree_abundancyIndex_injective :
    Set.InjOn Nat.abundancyIndex {n : Nat | 0 < n /\ Squarefree n} := by
  intro a ha b hb hab
  classical
  let A := a.primeFactors
  let B := b.primeFactors
  have hAprime : forall p, p ∈ A -> p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hBprime : forall p, p ∈ B -> p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hidxA : a.abundancyIndex = A.prod primeEulerFactor := by
    have hprodA : A.prod id = a := by
      simpa [A] using Nat.prod_primeFactors_of_squarefree ha.2
    calc
      a.abundancyIndex = (A.prod id).abundancyIndex := by rw [hprodA]
      _ = A.prod primeEulerFactor := by
        -- port: simp no longer unfolds the unapplied `primeEulerFactor`; unfold it by `rfl`.
        rw [show primeEulerFactor = fun p : Nat => 1 + (p : Rat)⁻¹ from rfl]
        simpa [primeSetProduct, primeEulerFactor] using
          (abundancyIndex_primeSetProduct hAprime)
  have hidxB : b.abundancyIndex = B.prod primeEulerFactor := by
    have hprodB : B.prod id = b := by
      simpa [B] using Nat.prod_primeFactors_of_squarefree hb.2
    calc
      b.abundancyIndex = (B.prod id).abundancyIndex := by rw [hprodB]
      _ = B.prod primeEulerFactor := by
        -- port: simp no longer unfolds the unapplied `primeEulerFactor`; unfold it by `rfl`.
        rw [show primeEulerFactor = fun p : Nat => 1 + (p : Rat)⁻¹ from rfl]
        simpa [primeSetProduct, primeEulerFactor] using
          (abundancyIndex_primeSetProduct hBprime)
  have hABprod : A.prod primeEulerFactor = B.prod primeEulerFactor := by
    rw [← hidxA, ← hidxB, hab]
  by_contra habne
  have hABne : A ≠ B := by
    intro hsets
    apply habne
    calc
      a = A.prod id := (Nat.prod_primeFactors_of_squarefree ha.2).symm
      _ = B.prod id := by rw [hsets]
      _ = b := Nat.prod_primeFactors_of_squarefree hb.2
  let s := A \ B
  let t := B \ A
  have hstNonempty : (s ∪ t).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsEmpty : A \ B = ∅ := by
      exact Finset.union_eq_empty.mp h |>.1
    have htEmpty : B \ A = ∅ := by
      exact Finset.union_eq_empty.mp h |>.2
    exact hABne (Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp hsEmpty)
      (Finset.sdiff_eq_empty_iff_subset.mp htEmpty))
  let p := (s ∪ t).max' hstNonempty
  have hpUnion : p ∈ s ∪ t := Finset.max'_mem _ _
  have hmax : forall q, q ∈ s ∪ t -> q <= p := by
    intro q hq
    exact Finset.le_max' _ q hq
  have hsprime : forall q, q ∈ s -> q.Prime := by
    intro q hq
    exact hAprime q (Finset.mem_sdiff.mp hq).1
  have htprime : forall q, q ∈ t -> q.Prime := by
    intro q hq
    exact hBprime q (Finset.mem_sdiff.mp hq).1
  have hdisj : Disjoint s t := by
    exact disjoint_sdiff_sdiff
  have hcommonNonzero :
      (A ∩ B).prod primeEulerFactor ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    have hqprime := hAprime q (Finset.mem_inter.mp hq).1
    rw [primeEulerFactor]
    positivity
  have hstProd : s.prod primeEulerFactor = t.prod primeEulerFactor := by
    apply mul_left_cancel₀ hcommonNonzero
    calc
      (A ∩ B).prod primeEulerFactor * s.prod primeEulerFactor =
          A.prod primeEulerFactor := Finset.prod_inter_mul_prod_sdiff A B _
      _ = B.prod primeEulerFactor := hABprod
      _ = (A ∩ B).prod primeEulerFactor * t.prod primeEulerFactor := by
        simpa [Finset.inter_comm] using
          (Finset.prod_inter_mul_prod_sdiff B A primeEulerFactor).symm
  rcases Finset.mem_union.mp hpUnion with hps | hpt
  · exact (primeEulerProduct_ne_of_max_mem_left hdisj hsprime htprime hps hmax) hstProd
  · exact (primeEulerProduct_ne_of_max_mem_left hdisj.symm htprime hsprime hpt
      (by intro q hq; exact hmax q (by simpa [Finset.union_comm] using hq))) hstProd.symm

/-! ## The PND quotient injection -/

/-- Data retained in Avidon's one-to-one quotient map.  The common threshold
`P` is a lower bound for the largest prime and also controls the size of the
removed squarefree divisor. -/
structure PNDQuotientDatum (P : Nat) where
  m : Nat
  d : Nat
  p : Nat
  hm : PND m
  hp : IsLargestPrimeFactor m p
  hpLower : P <= p
  hpOnce : m.factorization p = 1
  hdPos : 0 < d
  hdSquarefreePart : d ∣ squarefreePart m
  hdSmall : 2 * d <= P.sqrt

namespace PNDQuotientDatum

variable {P : Nat}

def quotient (z : PNDQuotientDatum P) : Nat := z.m / z.d

def quotientCode (z : PNDQuotientDatum P) : Nat := z.quotient - 1

theorem m_pos (z : PNDQuotientDatum P) : 0 < z.m := z.hm.1.1

theorem d_dvd_m (z : PNDQuotientDatum P) : z.d ∣ z.m := by
  exact z.hdSquarefreePart.trans
    ⟨powerfulPart z.m, by
      simpa [mul_comm] using
        (powerfulPart_mul_squarefreePart z.m_pos.ne').symm⟩

theorem quotient_pos (z : PNDQuotientDatum P) : 0 < z.quotient := by
  exact Nat.div_pos (Nat.le_of_dvd z.m_pos z.d_dvd_m) z.hdPos

theorem small_for_largestPrime (z : PNDQuotientDatum P) :
    2 * z.d <= z.p.sqrt := by
  exact z.hdSmall.trans (Nat.sqrt_le_sqrt z.hpLower)

theorem recovered_largestPrime (z : PNDQuotientDatum P) :
    IsLargestPrimeFactor z.quotient z.p := by
  exact z.hp.div_of_twice_le_sqrt z.m_pos z.hdPos z.d_dvd_m
    z.small_for_largestPrime

theorem recovered_powerfulPart (z : PNDQuotientDatum P) :
    powerfulPart z.quotient = powerfulPart z.m :=
  powerfulPart_div_eq z.m_pos z.hdPos z.hdSquarefreePart

theorem d_lt_m (z : PNDQuotientDatum P) : z.d < z.m := by
  have hpquot : z.p ∣ z.quotient := z.recovered_largestPrime.dvd
  have hp_le : z.p <= z.quotient := Nat.le_of_dvd z.quotient_pos hpquot
  have hone : 1 < z.quotient := z.hp.prime.one_lt.trans_le hp_le
  calc
    z.d = 1 * z.d := by simp
    _ < z.quotient * z.d := Nat.mul_lt_mul_of_pos_right hone z.hdPos
    _ = z.m := Nat.div_mul_cancel z.d_dvd_m

theorem d_deficient (z : PNDQuotientDatum P) : Deficient z.d :=
  z.hm.deficient_of_dvd_lt z.d_dvd_m z.d_lt_m

theorem d_squarefree (z : PNDQuotientDatum P) : Squarefree z.d :=
  (squarefreePart_squarefree z.m_pos.ne').squarefree_of_dvd z.hdSquarefreePart

theorem d_coprime_quotient (z : PNDQuotientDatum P) :
    z.d.Coprime z.quotient := by
  let q := powerfulPart z.m
  let f := squarefreePart z.m
  have hqf : q.Coprime f := powerfulPart_coprime_squarefreePart z.m_pos.ne'
  have hdf : z.d ∣ f := z.hdSquarefreePart
  have hdq : z.d.Coprime q := hqf.symm.coprime_dvd_left hdf
  have hdfquot : z.d.Coprime (f / z.d) := by
    have hprodSquarefree : Squarefree (z.d * (f / z.d)) := by
      rw [Nat.mul_div_cancel' hdf]
      exact squarefreePart_squarefree z.m_pos.ne'
    exact Nat.coprime_of_squarefree_mul hprodSquarefree
  have hquotient : z.quotient = q * (f / z.d) := by
    rw [quotient, ← powerfulPart_mul_squarefreePart z.m_pos.ne']
    exact Nat.mul_div_assoc q hdf
  rw [hquotient]
  exact hdq.mul_right hdfquot

theorem abundancyIndex_eq_quotient_mul_d (z : PNDQuotientDatum P) :
    z.m.abundancyIndex = z.quotient.abundancyIndex * z.d.abundancyIndex := by
  have hprod : z.quotient * z.d = z.m := Nat.div_mul_cancel z.d_dvd_m
  rw [← hprod]
  exact abundancyIndex_mul_of_coprime z.quotient_pos z.hdPos
    z.d_coprime_quotient.symm

theorem index_lower (z : PNDQuotientDatum P) :
    (2 : Rat) <= z.m.abundancyIndex :=
  two_le_abundancyIndex_of_nondeficient z.hm.1

theorem index_upper {P : Nat} (hP : 0 < P) (z : PNDQuotientDatum P) :
    z.m.abundancyIndex < 2 + 2 / (P : Rat) := by
  have hlemma := avidon_lemma8 z.hm z.hp.prime z.hp.dvd z.hpOnce |>.2
  have hPp : (P : Rat) <= (z.p : Rat) := by exact_mod_cast z.hpLower
  have hPpos : (0 : Rat) < P := by exact_mod_cast hP
  have hpPos : (0 : Rat) < z.p := by exact_mod_cast z.hp.prime.pos
  have hinv : (z.p : Rat)⁻¹ <= (P : Rat)⁻¹ :=
    (inv_le_inv₀ hpPos hPpos).mpr hPp
  calc
    z.m.abundancyIndex < 2 + 2 / (z.p : Rat) := hlemma
    _ <= 2 + 2 / (P : Rat) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      gcongr

/-- Build quotient data from an arbitrary selected divisor by removing its
gcd with the canonical powerful part. -/
def ofSelectedDivisor {P m p e : Nat} (hm : PND m)
    (hp : IsLargestPrimeFactor m p) (hpLower : P <= p)
    (hpOnce : m.factorization p = 1) (hePos : 0 < e) (hediv : e ∣ m)
    (heSmall : 2 * e <= P.sqrt) : PNDQuotientDatum P := by
  let d := squarefreeReduction e (powerfulPart m)
  have hred := squarefreeReduction_dvd_squarefreePart hm.1.1 hePos hediv
  have hdPos : 0 < d := by
    apply Nat.div_pos
    · exact Nat.gcd_le_left (powerfulPart m) hePos
    · exact Nat.gcd_pos_of_pos_left (powerfulPart m) hePos
  have hde : d <= e := Nat.div_le_self e (e.gcd (powerfulPart m))
  exact
    { m := m
      d := d
      p := p
      hm := hm
      hp := hp
      hpLower := hpLower
      hpOnce := hpOnce
      hdPos := hdPos
      hdSquarefreePart := hred.1
      hdSmall := (Nat.mul_le_mul_left 2 hde).trans heSmall }

theorem ofSelectedDivisor_lower {P m p e L : Nat} (hm : PND m)
    (hp : IsLargestPrimeFactor m p) (hpLower : P <= p)
    (hpOnce : m.factorization p = 1) (hePos : 0 < e) (hediv : e ∣ m)
    (heSmall : 2 * e <= P.sqrt)
    (hLe : L * powerfulPart m <= e) :
    L <= (ofSelectedDivisor hm hp hpLower hpOnce hePos hediv heSmall).d := by
  let z := ofSelectedDivisor hm hp hpLower hpOnce hePos hediv heSmall
  have hred := squarefreeReduction_dvd_squarefreePart hm.1.1 hePos hediv
  have hqPos := (powerfulPart_pos_and_squarefreePart_pos hm.1.1).1
  have hmul : powerfulPart m * L <= powerfulPart m * z.d := by
    calc
      powerfulPart m * L = L * powerfulPart m := by ring
      _ <= e := hLe
      _ <= powerfulPart m * z.d := by
        simpa [z, ofSelectedDivisor] using hred.2
  exact Nat.le_of_mul_le_mul_left hmul hqPos

end PNDQuotientDatum

private theorem squarefree_abundancy_ratio_gap {P d1 d2 : Nat}
    (hP : 0 < P) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hdef2 : Deficient d2)
    (hindex : d2.abundancyIndex < d1.abundancyIndex)
    (hsmall : 4 * d1 * d2 <= P) :
    1 + (P : Rat)⁻¹ < d1.abundancyIndex / d2.abundancyIndex := by
  have hd1rat : (0 : Rat) < d1 := by exact_mod_cast hd1
  have hd2rat : (0 : Rat) < d2 := by exact_mod_cast hd2
  have hsigma1 : 0 < sigma d1 := by
    simpa [sigma] using ArithmeticFunction.sigma_pos 1 d1 hd1.ne'
  have hsigma2 : 0 < sigma d2 := by
    simpa [sigma] using ArithmeticFunction.sigma_pos 1 d2 hd2.ne'
  have hcross : d1 * sigma d2 < sigma d1 * d2 := by
    rw [abundancyIndex_eq_sigma_div, abundancyIndex_eq_sigma_div] at hindex
    have hrat := (div_lt_div_iff₀ hd2rat hd1rat).mp hindex
    have hnat : sigma d2 * d1 < sigma d1 * d2 := by exact_mod_cast hrat
    simpa [mul_comm] using hnat
  let B := d1 * sigma d2
  let A := sigma d1 * d2
  have hBpos : 0 < B := Nat.mul_pos hd1 hsigma2
  have hBP : B < P := by
    have hsigmaUpper : sigma d2 < 2 * d2 := hdef2.2
    have hBtwo : B < 2 * d1 * d2 := by
      dsimp [B]
      nlinarith
    have htwoFour : 2 * d1 * d2 <= 4 * d1 * d2 := by nlinarith
    exact hBtwo.trans_le (htwoFour.trans hsmall)
  have hBA : B + 1 <= A := Nat.succ_le_of_lt hcross
  have hPrat : (0 : Rat) < P := by exact_mod_cast hP
  have hBrat : (0 : Rat) < B := by exact_mod_cast hBpos
  have hinv : (P : Rat)⁻¹ < (B : Rat)⁻¹ :=
    (inv_lt_inv₀ hPrat hBrat).mpr (by exact_mod_cast hBP)
  calc
    1 + (P : Rat)⁻¹ < 1 + (B : Rat)⁻¹ := by linarith
    _ <= (A : Rat) / (B : Rat) := by
      apply (le_div_iff₀ hBrat).2
      rw [add_mul, one_mul, inv_mul_cancel₀ (ne_of_gt hBrat)]
      exact_mod_cast hBA
    _ = d1.abundancyIndex / d2.abundancyIndex := by
      rw [abundancyIndex_eq_sigma_div, abundancyIndex_eq_sigma_div]
      dsimp [A, B]
      push_cast
      field_simp

private theorem pnd_abundancy_ratio_upper {P : Nat} (hP : 0 < P)
    (z1 z2 : PNDQuotientDatum P) :
    z1.m.abundancyIndex / z2.m.abundancyIndex < 1 + (P : Rat)⁻¹ := by
  have hupper := z1.index_upper hP
  have hlower := z2.index_lower
  have hden : (0 : Rat) < z2.m.abundancyIndex := lt_of_lt_of_le (by norm_num) hlower
  apply (div_lt_iff₀ hden).2
  have hPpos : (0 : Rat) < P := by exact_mod_cast hP
  have hfactor : (0 : Rat) < 1 + (P : Rat)⁻¹ := by positivity
  have hupper' : z1.m.abundancyIndex < 2 * (1 + (P : Rat)⁻¹) := by
    rw [div_eq_mul_inv] at hupper
    convert hupper using 1
    all_goals ring
  exact hupper'.trans_le (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hlower hfactor.le)

private theorem abundancyIndex_pos_of_pos {n : Nat} (hn : 0 < n) :
    (0 : Rat) < n.abundancyIndex := by
  rw [abundancyIndex_eq_sigma_div]
  apply div_pos
  · exact_mod_cast (show 0 < sigma n by
      simpa [sigma] using ArithmeticFunction.sigma_pos 1 n hn.ne')
  · exact_mod_cast hn

/-- The quotient map is one-to-one on the remaining large-prime,
small-powerful-part family once the removed divisor is below the square-root
cutoff. -/
theorem pndQuotient_injective {P : Nat} (hP : 0 < P) :
    Function.Injective (PNDQuotientDatum.quotient (P := P)) := by
  intro z1 z2 hquot
  have hd1Squarefree := z1.d_squarefree
  have hd2Squarefree := z2.d_squarefree
  have hdEq : z1.d = z2.d := by
    by_contra hddiff
    have hindexNe : z1.d.abundancyIndex ≠ z2.d.abundancyIndex := by
      intro heq
      exact hddiff (squarefree_abundancyIndex_injective
        ⟨z1.hdPos, hd1Squarefree⟩ ⟨z2.hdPos, hd2Squarefree⟩ heq)
    have hquotIndex : z1.quotient.abundancyIndex = z2.quotient.abundancyIndex := by
      rw [hquot]
    have hratio : z1.d.abundancyIndex / z2.d.abundancyIndex =
        z1.m.abundancyIndex / z2.m.abundancyIndex := by
      rw [z1.abundancyIndex_eq_quotient_mul_d,
        z2.abundancyIndex_eq_quotient_mul_d, hquotIndex]
      have hqpos : (0 : Rat) < z2.quotient.abundancyIndex :=
        abundancyIndex_pos_of_pos z2.quotient_pos
      field_simp [ne_of_gt hqpos]
    have hratioRev : z2.d.abundancyIndex / z1.d.abundancyIndex =
        z2.m.abundancyIndex / z1.m.abundancyIndex := by
      rw [z1.abundancyIndex_eq_quotient_mul_d,
        z2.abundancyIndex_eq_quotient_mul_d, hquotIndex]
      have hqpos : (0 : Rat) < z2.quotient.abundancyIndex :=
        abundancyIndex_pos_of_pos z2.quotient_pos
      field_simp [ne_of_gt hqpos]
    rcases lt_or_gt_of_ne hindexNe with hlt | hgt
    · have hsmall : 4 * z2.d * z1.d <= P := by
        have hsqrtMul : P.sqrt * P.sqrt <= P := Nat.sqrt_le P
        nlinarith [z1.hdSmall, z2.hdSmall]
      have hlower := squarefree_abundancy_ratio_gap hP z2.hdPos z1.hdPos
        z1.d_deficient hlt hsmall
      have hupper := pnd_abundancy_ratio_upper hP z2 z1
      rw [hratioRev] at hlower
      exact (not_lt_of_ge hlower.le) hupper
    · have hsmall : 4 * z1.d * z2.d <= P := by
        have hsqrtMul : P.sqrt * P.sqrt <= P := Nat.sqrt_le P
        nlinarith [z1.hdSmall, z2.hdSmall]
      have hlower := squarefree_abundancy_ratio_gap hP z1.hdPos z2.hdPos
        z2.d_deficient hgt hsmall
      have hupper := pnd_abundancy_ratio_upper hP z1 z2
      rw [hratio] at hlower
      exact (not_lt_of_ge hlower.le) hupper
  have hmEq : z1.m = z2.m := by
    calc
      z1.m = z1.quotient * z1.d := (Nat.div_mul_cancel z1.d_dvd_m).symm
      _ = z2.quotient * z2.d := by rw [hquot, hdEq]
      _ = z2.m := Nat.div_mul_cancel z2.d_dvd_m
  have hpEq : z1.p = z2.p := by
    have h1 := z1.recovered_largestPrime
    have h2 := z2.recovered_largestPrime
    rw [hquot] at h1
    exact Nat.le_antisymm
      (h2.2.2 z1.p h1.prime h1.dvd)
      (h1.2.2 z2.p h2.prime h2.dvd)
  cases z1
  cases z2
  simp_all

theorem pndQuotientCode_injective {P : Nat} (hP : 0 < P) :
    Function.Injective (PNDQuotientDatum.quotientCode (P := P)) := by
  intro z1 z2 hcode
  apply pndQuotient_injective hP
  have hq1 := z1.quotient_pos
  have hq2 := z2.quotient_pos
  calc
    z1.quotient = z1.quotientCode + 1 := by
      symm
      exact Nat.sub_add_cancel hq1
    _ = z2.quotientCode + 1 := by rw [hcode]
    _ = z2.quotient := Nat.sub_add_cancel hq2

/-! ## Finite counting consequence -/

/-- Any finite quotient-encoding family with `m <= x` and selected divisors
`d >= L` has cardinality at most `floor(x / L)`. -/
theorem card_pndQuotientDatum_le_div {P x L : Nat} (hP : 0 < P) (hL : 0 < L)
    (s : Finset (PNDQuotientDatum P))
    (hmx : forall z, z ∈ s -> z.m <= x)
    (hLd : forall z, z ∈ s -> L <= z.d) :
    s.card <= x / L := by
  let target := Finset.range (x / L)
  have hmaps : Set.MapsTo (PNDQuotientDatum.quotientCode (P := P)) (↑s : Set _)
      (↑target : Set Nat) := by
    intro z hz
    have hquotientLe : z.quotient <= x / L := by
      calc
        z.m / z.d <= x / z.d := Nat.div_le_div_right (hmx z hz)
        _ <= x / L := Nat.div_le_div_left (hLd z hz) hL
    have hquotientPos := z.quotient_pos
    simp only [target, Finset.mem_coe, Finset.mem_range]
    change z.quotient - 1 < x / L
    omega
  calc
    s.card <= target.card := Finset.card_le_card_of_injOn
      PNDQuotientDatum.quotientCode hmaps
      (pndQuotientCode_injective hP).injOn
    _ = x / L := by simp [target]

/-- Finite counting form for a family of PND integers.  The selected divisor
may initially meet the powerful part; `ofSelectedDivisor` removes that gcd.
The hypothesis `powerfulPart m < p^2` supplies the exponent-one condition for
the large prime automatically. -/
theorem card_pndFamily_with_selectedDivisors_le_div {P x L : Nat}
    (hP : 0 < P) (hL : 0 < L) (s : Finset Nat)
    (largest selected : Nat -> Nat)
    (hpnd : forall m, m ∈ s -> PND m)
    (hmx : forall m, m ∈ s -> m <= x)
    (hlargest : forall m, m ∈ s -> IsLargestPrimeFactor m (largest m))
    (hpLower : forall m, m ∈ s -> P <= largest m)
    (hpowerfulSmall : forall m, m ∈ s ->
      powerfulPart m < (largest m) ^ 2)
    (hselectedPos : forall m, m ∈ s -> 0 < selected m)
    (hselectedDvd : forall m, m ∈ s -> selected m ∣ m)
    (hselectedSmall : forall m, m ∈ s -> 2 * selected m <= P.sqrt)
    (hselectedLower : forall m, m ∈ s ->
      L * powerfulPart m <= selected m) :
    s.card <= x / L := by
  let datum (m : Nat) (hm : m ∈ s) : PNDQuotientDatum P :=
    PNDQuotientDatum.ofSelectedDivisor
      (hpnd m hm) (hlargest m hm) (hpLower m hm)
      (factorization_eq_one_of_powerfulPart_lt_sq
        (hpnd m hm).1.1 (hlargest m hm).prime (hlargest m hm).dvd
        (hpowerfulSmall m hm))
      (hselectedPos m hm) (hselectedDvd m hm) (hselectedSmall m hm)
  let encode (m : Nat) : Nat :=
    if hm : m ∈ s then (datum m hm).quotientCode else 0
  have encode_eq (m : Nat) (hm : m ∈ s) :
      encode m = (datum m hm).quotientCode := by
    simp only [encode, dif_pos hm]
  have hdatumLower (m : Nat) (hm : m ∈ s) : L <= (datum m hm).d := by
    exact PNDQuotientDatum.ofSelectedDivisor_lower
      (hpnd m hm) (hlargest m hm) (hpLower m hm)
      (factorization_eq_one_of_powerfulPart_lt_sq
        (hpnd m hm).1.1 (hlargest m hm).prime (hlargest m hm).dvd
        (hpowerfulSmall m hm))
      (hselectedPos m hm) (hselectedDvd m hm) (hselectedSmall m hm)
      (hselectedLower m hm)
  have hinj : Set.InjOn encode (↑s : Set Nat) := by
    intro m hm n hn hcode
    have hdatumCode : (datum m hm).quotientCode = (datum n hn).quotientCode := by
      rw [← encode_eq m hm, ← encode_eq n hn]
      exact hcode
    have hdatumEq := pndQuotientCode_injective hP hdatumCode
    exact congrArg PNDQuotientDatum.m hdatumEq
  let target := Finset.range (x / L)
  have hmaps : Set.MapsTo encode (↑s : Set Nat) (↑target : Set Nat) := by
    intro m hm
    have hquotientLe : (datum m hm).quotient <= x / L := by
      have hdatumM : (datum m hm).m = m := rfl
      calc
        (datum m hm).m / (datum m hm).d <= x / (datum m hm).d := by
          exact Nat.div_le_div_right (by simpa [hdatumM] using hmx m hm)
        _ <= x / L := Nat.div_le_div_left (hdatumLower m hm) hL
    have hquotientPos := (datum m hm).quotient_pos
    rw [encode_eq m hm]
    simp only [target, Finset.mem_coe, Finset.mem_range]
    change (datum m hm).quotient - 1 < x / L
    omega
  calc
    s.card <= target.card := Finset.card_le_card_of_injOn encode hmaps hinj
    _ = x / L := by simp [target]

end

end LeanProofs.E469.Main
