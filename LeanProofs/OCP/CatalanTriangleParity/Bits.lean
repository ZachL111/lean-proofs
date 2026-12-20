import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
Copied from open-conjectures-public problems/catalan-triangle-parity/lean/CatParity/Bits.lean at commit
ba5d7c6 (namespace and imports changed only).

# Binary digits as finite sets, and Lucas' theorem modulo two
-/

namespace LeanProofs.OCP.CatalanTriangleParity
open Finset

/-- The set of positions of the one bits of `n`. -/
def bs (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

/-- The number whose one bits are the elements of `S`. -/
def ofs (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i

lemma mem_bs {i n : ℕ} : i ∈ bs n ↔ n.testBit i = true := by
  simp [bs]

lemma bs_ofs (S : Finset ℕ) : bs (ofs S) = S := Finset.toFinset_bitIndices_sum_two_pow S

lemma ofs_bs (n : ℕ) : ofs (bs n) = n := Finset.sum_toFinset_bitIndices_two_pow n

lemma bs_subset_iff {u z : ℕ} : bs u ⊆ bs z ↔ ∀ i, u.testBit i = true → z.testBit i = true := by
  simp only [Finset.subset_iff, mem_bs]

lemma sub_iff (u z : ℕ) :
    (∀ i, u.testBit i = true → z.testBit i = true)
      ↔ (u % 2 = 1 → z % 2 = 1) ∧ (∀ i, (u / 2).testBit i = true → (z / 2).testBit i = true) := by
  constructor
  · intro h
    refine ⟨fun hu => ?_, fun i hi => ?_⟩
    · have := h 0
      simp only [Nat.testBit_zero, decide_eq_true_eq] at this
      exact this hu
    · have := h (i + 1)
      rw [Nat.testBit_add_one, Nat.testBit_add_one] at this
      exact this hi
  · rintro ⟨h0, h1⟩ i
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      exact h0
    | succ i =>
      rw [Nat.testBit_add_one, Nat.testBit_add_one]
      exact h1 i

lemma bs_subset_iff' (u z : ℕ) :
    bs u ⊆ bs z ↔ (u % 2 = 1 → z % 2 = 1) ∧ bs (u / 2) ⊆ bs (z / 2) := by
  rw [bs_subset_iff, bs_subset_iff, sub_iff]

lemma bs_eq_empty {u : ℕ} : bs u = ∅ ↔ u = 0 := by
  constructor
  · intro h
    rw [← ofs_bs u, h]
    simp [ofs]
  · rintro rfl
    simp [bs]

/-- Lucas' theorem for the prime two. -/
theorem choose_mod_two (z u : ℕ) :
    ((z.choose u : ℕ) : ZMod 2) = if bs u ⊆ bs z then 1 else 0 := by
  classical
  induction z using Nat.strong_induction_on generalizing u with
  | _ z ih =>
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · have hiff : bs u ⊆ bs 0 ↔ u = 0 := by
        rw [show bs 0 = ∅ by simp [bs], Finset.subset_empty, bs_eq_empty]
      rw [if_congr hiff rfl rfl]
      cases u with
      | zero => simp
      | succ u => simp
    · have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := z) (k := u)
      rw [← ZMod.natCast_eq_natCast_iff] at hl
      rw [hl, Nat.cast_mul, ih (z / 2) (by omega) (u / 2), if_congr (bs_subset_iff' u z) rfl rfl]
      rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2 <;>
        rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2 <;>
        simp [hz2, hu2]

lemma ofs_le {U : Finset ℕ} {z : ℕ} (h : U ⊆ bs z) : ofs U ≤ z := by
  calc ofs U ≤ ofs (bs z) := Finset.sum_le_sum_of_subset h
    _ = z := ofs_bs z

lemma bs_sub {u n : ℕ} (h : bs u ⊆ bs n) : bs (n - u) = bs n \ bs u := by
  have e : ofs (bs n) = ofs (bs n \ bs u) + ofs (bs u) := (Finset.sum_sdiff h).symm
  rw [ofs_bs, ofs_bs] at e
  rw [show n - u = ofs (bs n \ bs u) by omega, bs_ofs]

lemma ofs_eq_zero {U : Finset ℕ} : ofs U = 0 ↔ U = ∅ := by
  constructor
  · intro h
    rw [← bs_ofs U, h]
    simp [bs]
  · rintro rfl
    simp [ofs]

/-- Summing against `choose z u` modulo two is summing over the subsets of the bits of `z`. -/
theorem sum_choose_mod_two (z : ℕ) (X : ℕ → ZMod 2) :
    ∑ u ∈ range (z + 1), ((z.choose u : ℕ) : ZMod 2) * X u
      = ∑ U ∈ (bs z).powerset, X (ofs U) := by
  simp_rw [choose_mod_two, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' bs ofs ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter] at hu
    simpa using hu.2
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    simp only [Finset.mem_filter, Finset.mem_range, bs_ofs]
    exact ⟨Nat.lt_succ_of_le (ofs_le hU), hU⟩
  · intro u _
    exact ofs_bs u
  · intro U _
    exact bs_ofs U
  · intro u _
    rw [ofs_bs]

lemma mem_bs_odd (n i : ℕ) : i ∈ bs (2 * n + 1) ↔ i = 0 ∨ ∃ j, i = j + 1 ∧ n.testBit j = true := by
  rw [mem_bs]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_add_one, show (2 * n + 1) / 2 = n by omega]
    simp

lemma mem_bs_double (n i : ℕ) : i ∈ bs (2 * n) ↔ ∃ j, i = j + 1 ∧ n.testBit j = true := by
  rw [mem_bs]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_add_one, show (2 * n) / 2 = n by omega]
    simp

lemma zero_mem_bs (u : ℕ) : 0 ∈ bs u ↔ u % 2 = 1 := by
  rw [mem_bs, Nat.testBit_zero, decide_eq_true_eq]

end LeanProofs.OCP.CatalanTriangleParity
