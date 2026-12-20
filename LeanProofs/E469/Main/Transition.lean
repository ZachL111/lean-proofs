-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/Transition.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.SubsetSums
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Coprime prime transitions

This module proves the arithmetic decomposition behind equation (2.5) of the
manuscript.  If `p` is prime and coprime to the positive integer `n`, the
proper divisors of `n * p` split into the old divisors of `n` and the
`p`-multiples of the proper divisors of `n`.
-/

namespace LeanProofs.E469.Main

open scoped Pointwise
open scoped ArithmeticFunction.sigma

/-- The natural-number abundance excess `sigma n - 2 * n`. -/
def abundanceExcess (n : ℕ) : ℕ := sigma n - 2 * n

/-- The project divisor sum is multiplicative on coprime inputs. -/
theorem sigma_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    sigma (m * n) = sigma m * sigma n := by
  simpa [sigma] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop

/-- The divisor sum of a prime is `p + 1`. -/
theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p + 1 := by
  rw [sigma_eq_sum_divisors, hp.divisors]
  simpa [Nat.add_comm] using
    (Finset.sum_pair (f := fun d : ℕ => d) hp.ne_one.symm)

/-- Multiplication by a coprime prime multiplies the divisor sum by `p + 1`. -/
theorem sigma_mul_prime {n p : ℕ} (hp : p.Prime) (hcop : n.Coprime p) :
    sigma (n * p) = sigma n * (p + 1) := by
  rw [sigma_mul_of_coprime hcop, sigma_prime hp]

/-- Equation (2.6): the abundance excess has the exact prime-transition formula. -/
theorem abundanceExcess_mul_prime {n p : ℕ} (hp : p.Prime)
    (hcop : n.Coprime p) (hnd : 2 * n ≤ sigma n) :
    abundanceExcess (n * p) = p * abundanceExcess n + sigma n := by
  have hsplit : 2 * n + abundanceExcess n = sigma n := by
    exact Nat.add_sub_of_le hnd
  have hle : 2 * (n * p) ≤ sigma n * (p + 1) := by
    calc
      2 * (n * p) = (2 * n) * p := by ring
      _ ≤ sigma n * p := Nat.mul_le_mul_right p hnd
      _ ≤ sigma n * (p + 1) := Nat.mul_le_mul_left (sigma n) (Nat.le_succ p)
  change sigma (n * p) - 2 * (n * p) = p * abundanceExcess n + sigma n
  rw [sigma_mul_prime hp hcop]
  apply (tsub_eq_iff_eq_add_of_le hle).2
  rw [← hsplit]
  ring

/-- The block of proper divisors of `n` scaled by the new prime `p`. -/
def primeScaledProperDivisors (n p : ℕ) : Finset ℕ :=
  n.properDivisors.image fun d ↦ p * d

/-- Membership form of the exact proper-divisor block decomposition. -/
theorem mem_properDivisors_mul_prime_iff {n p d : ℕ} (hn : 0 < n)
    (hp : p.Prime) :
    d ∈ (n * p).properDivisors ↔
      d ∈ n.divisors ∨ ∃ e ∈ n.properDivisors, p * e = d := by
  constructor
  · intro hd
    obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
    by_cases hpd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpd
      right
      refine ⟨e, ?_, rfl⟩
      apply Nat.mem_properDivisors.mpr
      constructor
      · apply (Nat.mul_dvd_mul_iff_left hp.pos).mp
        simpa [Nat.mul_comm] using hdvd
      · apply (Nat.mul_lt_mul_left hp.pos).mp
        simpa [Nat.mul_comm] using hdlt
    · left
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hn.ne'⟩
      exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hdvd
  · rintro (hd | ⟨e, he, rfl⟩)
    · apply Nat.mem_properDivisors.mpr
      refine ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hd) p, ?_⟩
      exact (Nat.divisor_le hd).trans_lt (lt_mul_of_one_lt_right hn hp.one_lt)
    · obtain ⟨hedvd, helt⟩ := Nat.mem_properDivisors.mp he
      apply Nat.mem_properDivisors.mpr
      constructor
      · simpa [Nat.mul_comm] using mul_dvd_mul_left p hedvd
      · simpa [Nat.mul_comm] using (Nat.mul_lt_mul_left hp.pos).mpr helt

/-- Exact proper-divisor decomposition for a coprime prime extension. -/
theorem properDivisors_mul_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (n * p).properDivisors = n.divisors ∪ primeScaledProperDivisors n p := by
  ext d
  rw [mem_properDivisors_mul_prime_iff hn hp]
  simp only [Finset.mem_union, primeScaledProperDivisors, Finset.mem_image]

/-- The two blocks in `properDivisors_mul_prime` are disjoint. -/
theorem divisor_primeScaledProperDivisors_disjoint {n p : ℕ} (hp : p.Prime)
    (hcop : n.Coprime p) :
    Disjoint n.divisors (primeScaledProperDivisors n p) := by
  rw [Finset.disjoint_left]
  intro d hd hscaled
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hscaled
  have hnot : ¬p ∣ n := hp.coprime_iff_not_dvd.mp hcop.symm
  apply hnot
  exact (dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors hd)

/-- Subset sums of a disjoint union are the pointwise sums of the block subset sums. -/
theorem subsetSum_union_eq_add_of_disjoint {A B : Finset ℕ} (hdis : Disjoint A B) :
    (A ∪ B).subsetSum = A.subsetSum + B.subsetSum := by
  ext x
  constructor
  · intro hx
    obtain ⟨S, hS, rfl⟩ := Finset.mem_subsetSum_iff.mp hx
    have hparts : (S ∩ A) ∪ (S ∩ B) = S := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases Finset.mem_union.mp (hS hz) with ha | hb
        · exact Or.inl ⟨hz, ha⟩
        · exact Or.inr ⟨hz, hb⟩
    have hpartsDisjoint : Disjoint (S ∩ A) (S ∩ B) :=
      hdis.mono Finset.inter_subset_right Finset.inter_subset_right
    apply Finset.mem_add.mpr
    refine ⟨(∑ z ∈ S ∩ A, z), ?_, (∑ z ∈ S ∩ B, z), ?_, ?_⟩
    · exact Finset.mem_subsetSum_iff.mpr ⟨S ∩ A, Finset.inter_subset_right, rfl⟩
    · exact Finset.mem_subsetSum_iff.mpr ⟨S ∩ B, Finset.inter_subset_right, rfl⟩
    · rw [← Finset.sum_union hpartsDisjoint, hparts]
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨SA, hSA, rfl⟩ := Finset.mem_subsetSum_iff.mp ha
    obtain ⟨SB, hSB, rfl⟩ := Finset.mem_subsetSum_iff.mp hb
    have hSdis : Disjoint SA SB := hdis.mono hSA hSB
    apply Finset.mem_subsetSum_iff.mpr
    refine ⟨SA ∪ SB, Finset.union_subset (hSA.trans Finset.subset_union_left)
      (hSB.trans Finset.subset_union_right), ?_⟩
    exact Finset.sum_union hSdis

/-- Scaling every generator by a positive integer scales every subset sum. -/
theorem subsetSum_image_mul_left {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    (D.image fun d ↦ p * d).subsetSum =
      D.subsetSum.image fun s ↦ p * s := by
  unfold Finset.subsetSum
  rw [Finset.powerset_image, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro S hS
  simp only [Function.comp_apply]
  calc
    (S.image fun d ↦ p * d).sum id = S.sum (fun d ↦ p * d) := by
      apply Finset.sum_image
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hp hab
    _ = p * S.sum id := by simp [Finset.mul_sum]

/-- Equation (2.5): exact subset-sum decomposition for a coprime prime extension. -/
theorem properDivisorSubsetSums_mul_prime {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hcop : n.Coprime p) :
    (n * p).properDivisors.subsetSum =
      n.divisors.subsetSum +
        (n.properDivisors.subsetSum.image fun s ↦ p * s) := by
  rw [properDivisors_mul_prime hn hp,
    subsetSum_union_eq_add_of_disjoint
      (divisor_primeScaledProperDivisors_disjoint hp hcop)]
  congr 1
  exact subsetSum_image_mul_left hp.pos

end LeanProofs.E469.Main
