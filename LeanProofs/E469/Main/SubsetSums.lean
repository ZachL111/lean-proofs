-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/SubsetSums.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.Definitions

/-!
# Subset-sum complements

This module proves the elementary subset-sum complement identities used in
the semiperfect characterization. The generic lemmas isolate the natural
subtraction side condition, and the final lemmas specialize them to proper
divisors.
-/

namespace LeanProofs.E469.Main

/-- The sum over the complement of a sub-finset is the total sum minus the
sum over the sub-finset. -/
theorem sum_sdiff_eq_sum_sub {s t : Finset ℕ} (ht : t ⊆ s) :
    ∑ x ∈ s \ t, x = (∑ x ∈ s, x) - ∑ x ∈ t, x := by
  apply Nat.eq_sub_of_add_eq
  simpa using (Finset.sum_sdiff (f := fun x : ℕ ↦ x) ht)

/-- Complementing a witness for membership in a subset-sum set produces a
witness for the complementary sum. -/
theorem subsetSum_complement_mem {s : Finset ℕ} {x : ℕ}
    (hx : x ∈ s.subsetSum) :
    (∑ a ∈ s, a) - x ∈ s.subsetSum := by
  obtain ⟨t, ht, htx⟩ := Finset.mem_subsetSum_iff.mp hx
  refine Finset.mem_subsetSum_iff.mpr ⟨s \ t, Finset.sdiff_subset, ?_⟩
  rw [sum_sdiff_eq_sum_sub ht, htx]

/-- A member of a subset-sum set is at most the sum of all generators. -/
theorem subsetSum_mem_le_sum {s : Finset ℕ} {x : ℕ}
    (hx : x ∈ s.subsetSum) :
    x ≤ ∑ a ∈ s, a := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_subsetSum_iff.mp hx
  have hsum := Finset.sum_sdiff (f := fun x : ℕ ↦ x) ht
  calc
    (∑ a ∈ t, a) ≤ (∑ a ∈ s \ t, a) + ∑ a ∈ t, a := Nat.le_add_left _ _
    _ = ∑ a ∈ s, a := by simpa using hsum

/-- Below the total generator sum, subset-sum membership is invariant under
complementation. -/
theorem mem_subsetSum_iff_sum_sub_mem {s : Finset ℕ} {x : ℕ}
    (hx : x ≤ ∑ a ∈ s, a) :
    x ∈ s.subsetSum ↔ (∑ a ∈ s, a) - x ∈ s.subsetSum := by
  constructor
  · exact subsetSum_complement_mem
  · intro hcomplement
    obtain ⟨t, ht, htsum⟩ := Finset.mem_subsetSum_iff.mp hcomplement
    refine Finset.mem_subsetSum_iff.mpr ⟨s \ t, Finset.sdiff_subset, ?_⟩
    rw [sum_sdiff_eq_sum_sub ht, htsum, Nat.sub_sub_self hx]

/-- The project divisor-sum function agrees with the sum over `Nat.divisors`. -/
theorem sigma_eq_sum_divisors (n : ℕ) :
    sigma n = ∑ d ∈ n.divisors, d := by
  simpa [sigma] using ArithmeticFunction.sigma_one_apply n

/-- The sum of the proper divisors is `sigma n - n`. -/
theorem sum_properDivisors_eq_sigma_sub (n : ℕ) :
    ∑ d ∈ n.properDivisors, d = sigma n - n := by
  apply Nat.eq_sub_of_add_eq
  calc
    (∑ d ∈ n.properDivisors, d) + n = ∑ d ∈ n.divisors, d :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self.symm
    _ = sigma n := (sigma_eq_sum_divisors n).symm

/-- For a nondeficient integer, complementing proper divisors exchanges the
integer itself with its abundance offset `sigma n - 2 * n`. -/
theorem nondeficient_complement_characterization {n : ℕ}
    (hn : 2 * n ≤ sigma n) :
    sigma n - 2 * n ∈ n.properDivisors.subsetSum ↔
      n ∈ n.properDivisors.subsetSum := by
  have hsum := sum_properDivisors_eq_sigma_sub n
  have hnle : n ≤ ∑ d ∈ n.properDivisors, d := by
    rw [hsum]
    apply Nat.le_sub_of_add_le
    simpa [two_mul] using hn
  have hcomplement :=
    mem_subsetSum_iff_sum_sub_mem (s := n.properDivisors) (x := n) hnle
  have hoffset :
      (∑ d ∈ n.properDivisors, d) - n = sigma n - 2 * n := by
    rw [hsum, Nat.sub_sub, two_mul]
  rw [hoffset] at hcomplement
  exact hcomplement.symm

/-- A positive nondeficient integer is semiperfect exactly when its abundance
offset is a subset sum of its proper divisors. -/
theorem semiperfect_iff_abundance_offset_mem {n : ℕ} (hpos : 0 < n)
    (hn : 2 * n ≤ sigma n) :
    Semiperfect n ↔ sigma n - 2 * n ∈ n.properDivisors.subsetSum := by
  simp only [Semiperfect, hpos, true_and]
  exact (nondeficient_complement_characterization hn).symm

/-- Every semiperfect integer is nondeficient. -/
theorem Semiperfect.nondeficient {n : ℕ} (h : Semiperfect n) :
    Nondeficient n := by
  refine ⟨h.1, ?_⟩
  have hle := subsetSum_mem_le_sum h.2
  rw [sum_properDivisors_eq_sigma_sub] at hle
  have hn_sigma : n ≤ sigma n := hle.trans (Nat.sub_le _ _)
  simpa [two_mul] using Nat.add_le_of_le_sub hn_sigma hle

/-- The abundance offset of a semiperfect integer is a subset sum of its
proper divisors. -/
theorem Semiperfect.abundance_offset_mem {n : ℕ} (h : Semiperfect n) :
    sigma n - 2 * n ∈ n.properDivisors.subsetSum :=
  (semiperfect_iff_abundance_offset_mem h.1 h.nondeficient.2).mp h

end LeanProofs.E469.Main
