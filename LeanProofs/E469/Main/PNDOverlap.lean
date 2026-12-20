-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PNDOverlap.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.RootSummation

/-!
# The overlap bound for primitive nondeficient roots

This module proves the uniform overlap estimate used in the root summation.
The key step removes one prime divisor from a PND integer. The product of the
remaining distinct primes divides a deficient proper divisor, so monotonicity
of the abundancy index supplies the strict estimate.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-- The product of a finite set of natural numbers. -/
def primeSetProduct (s : Finset Nat) : Nat := s.prod id

/-- A product of distinct primes is squarefree. -/
theorem primeSetProduct_squarefree {s : Finset Nat}
    (hs : forall p, p ∈ s -> p.Prime) : Squarefree (primeSetProduct s) := by
  unfold primeSetProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq
  · intro p hp
    exact (hs p hp).squarefree

/-- The prime factors of a finite product of distinct primes are exactly the
original finite set. -/
theorem primeFactors_primeSetProduct {s : Finset Nat}
    (hs : forall p, p ∈ s -> p.Prime) : (primeSetProduct s).primeFactors = s := by
  simpa [primeSetProduct] using Nat.primeFactors_prod hs

/-- The divisor sum of a product of distinct primes is the product of their
successors. -/
theorem sum_divisors_primeSetProduct {s : Finset Nat}
    (hs : forall p, p ∈ s -> p.Prime) :
    (∑ d ∈ (primeSetProduct s).divisors, d) = ∏ p ∈ s, (p + 1) := by
  have hsq : Squarefree (primeSetProduct s) := primeSetProduct_squarefree hs
  rw [Nat.sum_divisors hsq.ne_zero, primeFactors_primeSetProduct hs]
  apply Finset.prod_congr rfl
  intro p hp
  have hpdvd : p ∣ primeSetProduct s := by
    exact Finset.dvd_prod_of_mem id hp
  rw [Nat.factorization_eq_one_of_squarefree hsq (hs p hp) hpdvd]
  simp [Finset.sum_range_succ, Nat.add_comm]

/-- The abundancy index of a product of distinct primes is its Euler product. -/
theorem abundancyIndex_primeSetProduct {s : Finset Nat}
    (hs : forall p, p ∈ s -> p.Prime) :
    (primeSetProduct s).abundancyIndex =
      ∏ p ∈ s, (1 + ((p : Rat)⁻¹)) := by
  rw [Nat.abundancyIndex, sum_divisors_primeSetProduct hs]
  unfold primeSetProduct
  push_cast
  simp only [id_eq]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  field_simp [(hs p hp).ne_zero]

/-- The project divisor sum is the numerator of mathlib's abundancy index. -/
theorem abundancyIndex_eq_sigma_div (n : Nat) :
    n.abundancyIndex = (sigma n : Rat) / (n : Rat) := by
  rw [Nat.abundancyIndex, sigma_eq_sum_divisors]

/-- Project deficiency is strict abundancy below two. -/
theorem abundancyIndex_lt_two_of_deficient {n : Nat} (hn : Deficient n) :
    n.abundancyIndex < 2 := by
  rw [abundancyIndex_eq_sigma_div]
  rw [div_lt_iff₀]
  · exact_mod_cast hn.2
  · exact_mod_cast hn.1

/-- Removing one prime from the radical of `w` leaves a divisor of the
corresponding cofactor. -/
theorem primeSetProduct_erase_dvd_div {w p : Nat} (hw : 0 < w)
    (hp : p.Prime) (hpw : p ∣ w) :
    primeSetProduct (w.primeFactors.erase p) ∣ w / p := by
  have hdpos : 0 < w / p :=
    Nat.div_pos (Nat.le_of_dvd hw hpw) hp.pos
  have hsubset : w.primeFactors.erase p ⊆ (w / p).primeFactors := by
    intro q hq
    have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqmem : q ∈ w.primeFactors := (Finset.mem_erase.mp hq).2
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqdvdw : q ∣ w := Nat.dvd_of_mem_primeFactors hqmem
    have hqdvdprod : q ∣ (w / p) * p := by
      rwa [Nat.div_mul_cancel hpw]
    have hqdvd : q ∣ w / p := by
      rcases hqprime.dvd_mul.mp hqdvdprod with hqd | hqp
      · exact hqd
      · exact False.elim (hqne ((Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp))
    exact Nat.mem_primeFactors.mpr ⟨hqprime, hqdvd, hdpos.ne'⟩
  have hradDvd :
      primeSetProduct (w.primeFactors.erase p) ∣
        primeSetProduct ((w / p).primeFactors) := by
    exact Finset.prod_dvd_prod_of_subset
      (w.primeFactors.erase p) (w / p).primeFactors id hsubset
  exact hradDvd.trans (by
    simpa [primeSetProduct] using Nat.prod_primeFactors_dvd (w / p))

/-- If `p` divides a PND integer `w`, removing `p` from the overlap product
leaves a factor strictly below two. -/
theorem overlapProduct_erase_lt_two {w p : Nat} (hw : PND w)
    (hp : p.Prime) (hpw : p ∣ w) :
    (∏ q ∈ w.primeFactors.erase p, (1 + ((q : Real)⁻¹))) < 2 := by
  have hwpos : 0 < w := hw.1.1
  have hdpos : 0 < w / p :=
    Nat.div_pos (Nat.le_of_dvd hwpos hpw) hp.pos
  have hddvd : w / p ∣ w :=
    ⟨p, (Nat.div_mul_cancel hpw).symm⟩
  have hdlt : w / p < w := Nat.div_lt_self hwpos hp.one_lt
  have hdproper : w / p ∈ w.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨hddvd, hdlt⟩
  have hddef : Deficient (w / p) := hw.2 (w / p) hdproper
  have hradDvd : primeSetProduct (w.primeFactors.erase p) ∣ w / p :=
    primeSetProduct_erase_dvd_div hwpos hp hpw
  have hsPrime : forall q, q ∈ w.primeFactors.erase p -> q.Prime := by
    intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  have hindex :
      (primeSetProduct (w.primeFactors.erase p)).abundancyIndex < 2 :=
    (Nat.abundancyIndex_le_of_dvd hdpos.ne' hradDvd).trans_lt
      (abundancyIndex_lt_two_of_deficient hddef)
  rw [abundancyIndex_primeSetProduct hsPrime] at hindex
  have hcast :
      (((∏ q ∈ w.primeFactors.erase p,
          (1 + ((q : Rat)⁻¹))) : Rat) : Real) < 2 :=
    (Rat.cast_lt (K := Real)).mpr hindex
  simpa using hcast

/-- The overlap product of a PND integer is strictly below three. -/
theorem overlapReciprocalSum_lt_three_of_prime {w p : Nat} (hw : PND w)
    (hp : p.Prime) (hpw : p ∣ w) : overlapReciprocalSum w < 3 := by
  have hwpos : 0 < w := hw.1.1
  have hpMem : p ∈ w.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpw, hwpos.ne'⟩
  have hrest :
      (∏ q ∈ w.primeFactors.erase p, (1 + ((q : Real)⁻¹))) < 2 :=
    overlapProduct_erase_lt_two hw hp hpw
  have hpRealPos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hpTwo : (2 : Real) ≤ p := by exact_mod_cast hp.two_le
  have hpInv : ((p : Real)⁻¹) ≤ (2 : Real)⁻¹ :=
    (inv_le_inv₀ hpRealPos (by norm_num)).mpr hpTwo
  rw [overlapReciprocalSum_eq_prod]
  rw [← Finset.mul_prod_erase w.primeFactors
    (fun q => 1 + ((q : Real)⁻¹)) hpMem]
  calc
    (1 + ((p : Real)⁻¹)) *
          (∏ q ∈ w.primeFactors.erase p, (1 + ((q : Real)⁻¹))) <
        (1 + ((p : Real)⁻¹)) * 2 := by
      exact mul_lt_mul_of_pos_left hrest (by positivity)
    _ ≤ (1 + (2 : Real)⁻¹) * 2 := by gcongr
    _ = 3 := by norm_num

/-- Every PND integer has overlap reciprocal sum strictly below three. -/
theorem overlapReciprocalSum_lt_three {w : Nat} (hw : PND w) :
    overlapReciprocalSum w < 3 := by
  have hwneone : w ≠ 1 := by
    intro hwone
    subst w
    norm_num [PND, Nondeficient, sigma] at hw
  obtain ⟨p, hp, hpw⟩ := Nat.exists_prime_and_dvd hwneone
  exact overlapReciprocalSum_lt_three_of_prime hw hp hpw

/-- Non-strict form of the uniform overlap estimate. -/
theorem overlapReciprocalSum_le_three {w : Nat} (hw : PND w) :
    overlapReciprocalSum w ≤ 3 :=
  (overlapReciprocalSum_lt_three hw).le

/-- The PND hypothesis discharges the overlap premise in the logarithmic
estimate from `RootSummation`. -/
theorem overlapLogSum_lt_three_log_of_PND {w : Nat} (hw : PND w) :
    overlapLogSum w < 3 * Real.log (w : Real) := by
  have hwpos : 0 < w := hw.1.1
  have hlogpos : 0 < Real.log (w : Real) := by
    apply Real.log_pos
    have hwneone : w ≠ 1 := by
      intro hwone
      subst w
      norm_num [PND, Nondeficient, sigma] at hw
    exact_mod_cast (lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hwpos.ne')
      (Ne.symm hwneone))
  calc
    overlapLogSum w ≤ Real.log (w : Real) * overlapReciprocalSum w :=
      overlapLogSum_le_log_mul w hwpos
    _ < Real.log (w : Real) * 3 := by
      exact mul_lt_mul_of_pos_left (overlapReciprocalSum_lt_three hw) hlogpos
    _ = 3 * Real.log (w : Real) := by ring

end

end LeanProofs.E469.Main
