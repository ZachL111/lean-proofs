-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PNDCountingReduction.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PNDOverlap
import LeanProofs.E469.Main.Transition
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.NumberTheory.SmoothNumbers

/-!
# Finite reductions for primitive-nondeficient counting

This module formalizes the arithmetic and finite counting reductions at the
start of Avidon's upper-bound proof. It does not assume Avidon's final
stretched-exponential estimate.

The main points are:

* the paper's primitive-abundant predicate agrees exactly with `PND`;
* the exponent-at-least-two part is the largest powerful divisor;
* PND integers with a fixed powerful part inject into their squarefree parts;
* the large-powerful-part case is bounded by an explicit finite sum;
* a largest-prime restriction is exactly a smooth-number restriction; and
* Avidon's Lemma 8 is proved for a prime whose exponent is one.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators ArithmeticFunction.sigma

local instance pndCountingReductionDecidablePND : DecidablePred PND :=
  Classical.decPred PND
local instance pndCountingReductionDecidablePowerful : DecidablePred Powerful :=
  Classical.decPred Powerful

/-! ## Compatibility with Avidon's terminology -/

/-- Avidon's primitive-abundant predicate, including the nondeficient
equality case used in the 1996 paper. -/
def AvidonPrimitiveAbundant (n : Nat) : Prop :=
  0 < n /\
    2 * n <= sigma n /\
    forall d, d ∣ n -> d < n -> sigma d < 2 * d

/-- The project predicate `PND` is exactly Avidon's primitive-abundant
predicate. -/
theorem pnd_iff_avidonPrimitiveAbundant {n : Nat} :
    PND n <-> AvidonPrimitiveAbundant n := by
  constructor
  · intro hn
    refine ⟨hn.1.1, hn.1.2, ?_⟩
    intro d hdvd hdlt
    exact (hn.2 d (Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩)).2
  · rintro ⟨hnpos, hnnd, hproper⟩
    refine ⟨⟨hnpos, hnnd⟩, ?_⟩
    intro d hd
    have hddata := Nat.mem_properDivisors.mp hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddata.1 hnpos
    exact ⟨hdpos, hproper d hddata.1 hddata.2⟩

/-- Avidon's counting function written with his primitive-abundant
predicate. -/
def avidonCountThrough (x : Nat) : Nat :=
  by
    classical
    exact ((Finset.range (x + 1)).filter AvidonPrimitiveAbundant).card

/-- The finite counting function in `RootSummation` is definitionally
compatible with Avidon's counting function. -/
theorem avidonCountThrough_eq_pndCountThrough (x : Nat) :
    avidonCountThrough x = pndCountThrough x := by
  classical
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => pnd_iff_avidonPrimitiveAbundant.symm

/-! ## Elementary consequences of PND minimality -/

/-- A divisor strictly below a PND integer is deficient. -/
theorem PND.deficient_of_dvd_lt {n d : Nat} (hn : PND n)
    (hdvd : d ∣ n) (hdlt : d < n) : Deficient d :=
  hn.2 d (Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩)

/-- Every PND integer is greater than one. -/
theorem PND.one_lt {n : Nat} (hn : PND n) : 1 < n := by
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    norm_num [PND, Nondeficient, sigma] at hn
  exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hn.1.1.ne')
    (Ne.symm hn1)

/-- Removing a prime factor from a PND integer gives a deficient proper
divisor. -/
theorem PND.primeCofactor_deficient {n p : Nat} (hn : PND n)
    (hp : p.Prime) (hpn : p ∣ n) : Deficient (n / p) := by
  have hcofactorPos : 0 < n / p :=
    Nat.div_pos (Nat.le_of_dvd hn.1.1 hpn) hp.pos
  have hcofactorDvd : n / p ∣ n :=
    ⟨p, (Nat.div_mul_cancel hpn).symm⟩
  have hcofactorLt : n / p < n := Nat.div_lt_self hn.1.1 hp.one_lt
  exact hn.deficient_of_dvd_lt hcofactorDvd hcofactorLt

/-- The number of distinct prime factors has the elementary product bound
used in Avidon's Lemma 4. -/
theorem two_pow_card_primeFactors_le {n : Nat} (hn : 0 < n) :
    2 ^ n.primeFactors.card <= n := by
  calc
    2 ^ n.primeFactors.card =
        n.primeFactors.prod (fun _ => 2) := by simp
    _ <= n.primeFactors.prod id := by
      apply Finset.prod_le_prod
      · intro p hp
        omega
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ = radical n := by rfl
    _ <= n := Nat.le_of_dvd hn (radical_dvd n)

/-! ## The canonical squarefull part -/

/-- Both canonical factorization parts of a positive integer are positive. -/
theorem powerfulPart_pos_and_squarefreePart_pos {n : Nat} (hn : 0 < n) :
    0 < powerfulPart n /\ 0 < squarefreePart n := by
  have hproduct := powerfulPart_mul_squarefreePart hn.ne'
  constructor
  · by_contra h
    have hz : powerfulPart n = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, Nat.zero_mul] at hproduct
    exact hn.ne' hproduct.symm
  · by_contra h
    have hz : squarefreePart n = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, Nat.mul_zero] at hproduct
    exact hn.ne' hproduct.symm

/-- The canonical powerful part divides the original positive integer. -/
theorem powerfulPart_dvd {n : Nat} (hn : 0 < n) : powerfulPart n ∣ n := by
  exact ⟨squarefreePart n, (powerfulPart_mul_squarefreePart hn.ne').symm⟩

/-- The canonical powerful part is no larger than the original positive
integer. -/
theorem powerfulPart_le {n : Nat} (hn : 0 < n) : powerfulPart n <= n :=
  Nat.le_of_dvd hn (powerfulPart_dvd hn)

/-- Every nonzero powerful divisor divides the canonical powerful part. This
justifies Avidon's description of it as the largest squarefull divisor. -/
theorem powerful_dvd_powerfulPart {n q : Nat} (hn : n ≠ 0)
    (hq : q ≠ 0) (hqPowerful : Powerful q) (hqn : q ∣ n) :
    q ∣ powerfulPart n := by
  have hpart : powerfulPart n ≠ 0 :=
    (powerfulPart_pos_and_squarefreePart_pos (Nat.pos_of_ne_zero hn)).1.ne'
  rw [← Nat.factorization_le_iff_dvd hq hpart,
    factorization_powerfulPart]
  have hfac : q.factorization <= n.factorization :=
    (Nat.factorization_le_iff_dvd hq hn).mpr hqn
  intro p
  by_cases hpq : q.factorization p = 0
  · simp [hpq]
  · have hpSupport : p ∈ q.factorization.support :=
      Finsupp.mem_support_iff.mpr hpq
    have htwo : 2 <= q.factorization p := hqPowerful p hpSupport
    have hnTwo : 2 <= n.factorization p := htwo.trans (hfac p)
    rw [repeatedFactorization, Finsupp.filter_apply, if_pos hnTwo]
    exact hfac p

/-- The PND specialization of the powerful and squarefree factorization used
throughout Avidon's upper-bound proof. -/
theorem PND.avidon_decomposition {n : Nat} (hn : PND n) :
    Powerful (powerfulPart n) /\
      Squarefree (squarefreePart n) /\
      (powerfulPart n).Coprime (squarefreePart n) /\
      powerfulPart n * squarefreePart n = n := by
  exact ⟨powerfulPart_powerful n,
    squarefreePart_squarefree hn.1.1.ne',
    powerfulPart_coprime_squarefreePart hn.1.1.ne',
    powerfulPart_mul_squarefreePart hn.1.1.ne'⟩

/-! ## Fixed-powerful-part fibers -/

/-- PND integers at most `x` with a prescribed canonical powerful part. -/
def pndPowerfulFiber (x q : Nat) : Finset Nat :=
  (Finset.range (x + 1)).filter fun n => PND n /\ powerfulPart n = q

theorem mem_pndPowerfulFiber {x q n : Nat} :
    n ∈ pndPowerfulFiber x q <->
      n <= x /\ PND n /\ powerfulPart n = q := by
  simp [pndPowerfulFiber]

/-- On a fixed powerful-part fiber, the squarefree part determines the
integer. -/
theorem squarefreePart_injOn_pndPowerfulFiber (x q : Nat) :
    Set.InjOn squarefreePart (pndPowerfulFiber x q) := by
  intro m hm n hn heq
  have hmData := mem_pndPowerfulFiber.mp hm
  have hnData := mem_pndPowerfulFiber.mp hn
  calc
    m = powerfulPart m * squarefreePart m :=
      (powerfulPart_mul_squarefreePart hmData.2.1.1.1.ne').symm
    _ = q * squarefreePart m := by rw [hmData.2.2]
    _ = q * squarefreePart n := by rw [heq]
    _ = powerfulPart n * squarefreePart n := by rw [hnData.2.2]
    _ = n := powerfulPart_mul_squarefreePart hnData.2.1.1.1.ne'

/-- For a positive fixed powerful part `q`, every squarefree-part image lies
at most at `x / q`. -/
theorem squarefreePart_maps_pndPowerfulFiber (x q : Nat) (hq : 0 < q) :
    Set.MapsTo squarefreePart (pndPowerfulFiber x q)
      (Finset.range (x / q + 1)) := by
  intro n hn
  have hnData := mem_pndPowerfulFiber.mp hn
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_iff.mpr
  apply (Nat.le_div_iff_mul_le hq).mpr
  calc
    squarefreePart n * q = powerfulPart n * squarefreePart n := by
      rw [hnData.2.2, Nat.mul_comm]
    _ = n := powerfulPart_mul_squarefreePart hnData.2.1.1.1.ne'
    _ <= x := hnData.1

/-- A fixed powerful-part fiber contains at most `floor(x / q) + 1`
integers. This is the finite fiber estimate behind Avidon's Lemma 5. -/
theorem card_pndPowerfulFiber_le (x q : Nat) (hq : 0 < q) :
    (pndPowerfulFiber x q).card <= x / q + 1 := by
  simpa using Finset.card_le_card_of_injOn squarefreePart
    (squarefreePart_maps_pndPowerfulFiber x q hq)
    (squarefreePart_injOn_pndPowerfulFiber x q)

/-- PND integers at most `x` whose canonical powerful part is at least `Q`. -/
def pndLargePowerfulPartThrough (x Q : Nat) : Finset Nat :=
  (Finset.range (x + 1)).filter fun n =>
    PND n /\ Q <= powerfulPart n

/-- Exact partition of the large-powerful-part family by the canonical
powerful part. -/
theorem card_pndLargePowerfulPartThrough_eq_sum (x Q : Nat) :
    (pndLargePowerfulPartThrough x Q).card =
      ∑ q ∈ Finset.Icc Q x, (pndPowerfulFiber x q).card := by
  classical
  let s := pndLargePowerfulPartThrough x Q
  have hmaps : (s : Set Nat).MapsTo powerfulPart (Finset.Icc Q x) := by
    intro n hn
    have hnData : n <= x /\ PND n /\ Q <= powerfulPart n := by
      simpa [s, pndLargePowerfulPartThrough, and_assoc] using hn
    exact Finset.mem_Icc.mpr
      ⟨hnData.2.2, (powerfulPart_le hnData.2.1.1.1).trans hnData.1⟩
  have hpartition := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpartition]
  apply Finset.sum_congr rfl
  intro q hq
  have hQq : Q <= q := (Finset.mem_Icc.mp hq).1
  apply congrArg Finset.card
  ext n
  simp only [s, pndLargePowerfulPartThrough, pndPowerfulFiber,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hnRange, hnPND, _⟩, hnPart⟩
    exact ⟨hnRange, hnPND, hnPart⟩
  · rintro ⟨hnRange, hnPND, hnPart⟩
    exact ⟨⟨hnRange, hnPND, hnPart ▸ hQq⟩, hnPart⟩

/-- A non-powerful value cannot occur as a canonical powerful part. -/
theorem pndPowerfulFiber_eq_empty_of_not_powerful {x q : Nat}
    (hq : ¬Powerful q) : pndPowerfulFiber x q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have hnData := mem_pndPowerfulFiber.mp hn
  exact hq (hnData.2.2 ▸ powerfulPart_powerful n)

/-- Fully finite form of the large-squarefull-part counting reduction in
Avidon's Lemma 5. The remaining analytic task is to estimate this sum using
the counting theory of powerful numbers. -/
theorem card_pndLargePowerfulPartThrough_le_sum (x Q : Nat) (hQ : 0 < Q) :
    (pndLargePowerfulPartThrough x Q).card <=
      ∑ q ∈ (Finset.Icc Q x).filter Powerful, (x / q + 1) := by
  rw [card_pndLargePowerfulPartThrough_eq_sum]
  calc
    (∑ q ∈ Finset.Icc Q x, (pndPowerfulFiber x q).card) =
        ∑ q ∈ (Finset.Icc Q x).filter Powerful,
          (pndPowerfulFiber x q).card := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hqRange
      by_cases hqPowerful : Powerful q
      · simp [hqPowerful]
      · simp [hqPowerful,
          pndPowerfulFiber_eq_empty_of_not_powerful hqPowerful]
    _ <= ∑ q ∈ (Finset.Icc Q x).filter Powerful, (x / q + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q := hQ.trans_le (Finset.mem_Icc.mp
        (Finset.mem_filter.mp hq).1).1
      exact card_pndPowerfulFiber_le x q hqPos

/-! ## Smooth-number reduction -/

/-- Every prime factor of `n` is at most `y`. -/
def PrimeFactorsAtMost (n y : Nat) : Prop :=
  forall p, p.Prime -> p ∣ n -> p <= y

/-- For positive integers, a largest-prime restriction is exactly membership
in mathlib's `(y + 1)`-smooth numbers. -/
theorem primeFactorsAtMost_iff_mem_smoothNumbers {n y : Nat} :
    PrimeFactorsAtMost n y <-> n ∈ Nat.smoothNumbers (y + 1) := by
  rw [Nat.mem_smoothNumbers']
  constructor
  · intro h p hp hpn
    exact Nat.lt_succ_iff.mpr (h p hp hpn)
  · intro h p hp hpn
    exact Nat.lt_succ_iff.mp (h p hp hpn)

/-- PND integers at most `x` whose prime factors are all at most `y`. -/
def pndWithPrimeFactorsAtMost (x y : Nat) : Finset Nat :=
  by
    classical
    exact (Finset.range (x + 1)).filter fun n =>
      PND n /\ PrimeFactorsAtMost n y

/-- The small-largest-prime family injects into the corresponding finite set
of smooth numbers. This is the exact finite reduction before Avidon applies
de Bruijn's smooth-number estimate. -/
theorem pndWithPrimeFactorsAtMost_subset_smoothNumbersUpTo (x y : Nat) :
    pndWithPrimeFactorsAtMost x y ⊆ Nat.smoothNumbersUpTo x (y + 1) := by
  intro n hn
  have hnData : n <= x /\ PND n /\ PrimeFactorsAtMost n y := by
    simpa [pndWithPrimeFactorsAtMost, and_assoc] using hn
  exact Nat.mem_smoothNumbersUpTo.mpr
    ⟨hnData.1,
      primeFactorsAtMost_iff_mem_smoothNumbers.mp hnData.2.2⟩

/-- Cardinal form of the smooth-number reduction. -/
theorem card_pndWithPrimeFactorsAtMost_le_smoothNumbersUpTo (x y : Nat) :
    (pndWithPrimeFactorsAtMost x y).card <=
      (Nat.smoothNumbersUpTo x (y + 1)).card :=
  Finset.card_le_card (pndWithPrimeFactorsAtMost_subset_smoothNumbersUpTo x y)

/-! ## Avidon's Lemma 8 -/

/-- The abundancy index is multiplicative on coprime positive inputs. -/
theorem abundancyIndex_mul_of_coprime {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    (m * n).abundancyIndex = m.abundancyIndex * n.abundancyIndex := by
  rw [abundancyIndex_eq_sigma_div, abundancyIndex_eq_sigma_div,
    abundancyIndex_eq_sigma_div, sigma_mul_of_coprime hcop]
  push_cast
  field_simp

/-- The abundancy index of a prime is `1 + 1 / p`. -/
theorem abundancyIndex_prime {p : Nat} (hp : p.Prime) :
    p.abundancyIndex = 1 + (p : Rat)⁻¹ := by
  rw [abundancyIndex_eq_sigma_div, sigma_prime hp]
  push_cast
  field_simp [hp.ne_zero]

/-- Nondeficiency is the lower abundancy-index bound two. -/
theorem two_le_abundancyIndex_of_nondeficient {n : Nat} (hn : Nondeficient n) :
    (2 : Rat) <= n.abundancyIndex := by
  rw [abundancyIndex_eq_sigma_div]
  apply (le_div_iff₀ ?_).mpr
  · exact_mod_cast hn.2
  · exact_mod_cast hn.1

/-- If `p` occurs to exponent one in `n`, then the cofactor `n / p` is
coprime to `p`. -/
theorem coprime_primeCofactor_of_factorization_eq_one {n p : Nat}
    (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hexponent : n.factorization p = 1) : (n / p).Coprime p := by
  have hcofactorPos : 0 < n / p :=
    Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hfactor : (n / p).factorization p = 0 := by
    rw [Nat.factorization_div hpn]
    simp [hp.factorization, hexponent]
  apply ((hp.coprime_iff_not_dvd).mpr ?_).symm
  intro hpdvd
  have hone : 1 <= (n / p).factorization p :=
    (hp.dvd_iff_one_le_factorization hcofactorPos.ne').mp hpdvd
  omega

/-- Avidon's Lemma 8 in exact rational form. If a prime `p` occurs once in a
PND integer `n`, then its abundancy index lies in `[2, 2 + 2/p)`. -/
theorem avidon_lemma8 {n p : Nat} (hn : PND n) (hp : p.Prime)
    (hpn : p ∣ n) (hexponent : n.factorization p = 1) :
    (2 : Rat) <= n.abundancyIndex /\
      n.abundancyIndex < 2 + 2 / (p : Rat) := by
  have hcofactorPos : 0 < n / p :=
    Nat.div_pos (Nat.le_of_dvd hn.1.1 hpn) hp.pos
  have hcofactorDef : Deficient (n / p) :=
    hn.primeCofactor_deficient hp hpn
  have hcop : (n / p).Coprime p :=
    coprime_primeCofactor_of_factorization_eq_one hn.1.1 hp hpn hexponent
  have hindexFactorization :
      n.abundancyIndex =
        (n / p).abundancyIndex * (1 + (p : Rat)⁻¹) := by
    calc
      n.abundancyIndex = ((n / p) * p).abundancyIndex := by
        rw [Nat.div_mul_cancel hpn]
      _ = (n / p).abundancyIndex * p.abundancyIndex :=
        abundancyIndex_mul_of_coprime hcofactorPos hp.pos hcop
      _ = (n / p).abundancyIndex * (1 + (p : Rat)⁻¹) := by
        rw [abundancyIndex_prime hp]
  constructor
  · exact two_le_abundancyIndex_of_nondeficient hn.1
  · rw [hindexFactorization]
    have hfactorPos : (0 : Rat) < 1 + (p : Rat)⁻¹ := by positivity
    have hupper := mul_lt_mul_of_pos_right
      (abundancyIndex_lt_two_of_deficient hcofactorDef) hfactorPos
    calc
      (n / p).abundancyIndex * (1 + (p : Rat)⁻¹) <
          2 * (1 + (p : Rat)⁻¹) := hupper
      _ = 2 + 2 / (p : Rat) := by
        rw [div_eq_mul_inv]
        ring

end

end LeanProofs.E469.Main
