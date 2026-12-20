import LeanProofs.E142.FiveTerms.Circle
import LeanProofs.E142.FiveTerms.Digits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean

/-!
# five-terms, Lemma 3: allowed digits, words and cells

A digit `b < q` is allowed when its cell `[b/q, (b+1)/q)` lies in `[η, 1/3)` or in `[2/3, 1-η)`, i.e. in
`X_η` modulo one. Words of length `d` are functions `Fin d → Fin q`, read as integers in `[0, q^d)` through
Mathlib's `finFunctionFinEquiv` (digit `j` has weight `q^j`).
-/

namespace LeanProofs.E142.FiveTerms

open Finset

/-- The allowed digits, as natural numbers. -/
noncomputable def digN (q : ℕ) (η : ℝ) : Finset ℕ :=
  Ico ⌈η * q⌉₊ ⌊(q : ℝ) / 3⌋₊ ∪ Ico ⌈2 * (q : ℝ) / 3⌉₊ ⌊(1 - η) * q⌋₊

/-- The allowed digits, in `Fin q`. -/
noncomputable def dig (q : ℕ) (η : ℝ) : Finset (Fin q) := univ.filter (fun b => (b : ℕ) ∈ digN q η)

/-- The integer with base-`q` digits `f 0, f 1, …` (least significant first). -/
def num (q d : ℕ) (f : Fin d → Fin q) : ℕ := (finFunctionFinEquiv f : ℕ)

theorem num_lt (q d : ℕ) (f : Fin d → Fin q) : num q d f < q ^ d := (finFunctionFinEquiv f).isLt

theorem num_injective (q d : ℕ) : Function.Injective (num q d) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

theorem num_digit (q d : ℕ) (f : Fin d → Fin q) (j : Fin d) : num q d f / q ^ (j : ℕ) % q = f j := by
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) j
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- The prefix `x_j` of a word lies in the cell of its digit `j`. -/
theorem xj_mem_cell (q d : ℕ) (hq : 0 < q) (f : Fin d → Fin q) (j : Fin d) :
    ((f j : ℕ) : ℝ) / q ≤ xj q j (num q d f) ∧ xj q j (num q d f) < (((f j : ℕ) : ℝ) + 1) / q := by
  have hm : num q d f % q ^ ((j : ℕ) + 1) = num q d f % q ^ (j : ℕ) + q ^ (j : ℕ) * (f j : ℕ) := by
    rw [Nat.mod_pow_succ, num_digit]
  have hlt : num q d f % q ^ (j : ℕ) < q ^ (j : ℕ) := Nat.mod_lt _ (by positivity)
  unfold xj
  rw [hm]
  have hqj : (0 : ℝ) < (q : ℝ) ^ (j : ℕ) := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlt' : ((num q d f % q ^ (j : ℕ) : ℕ) : ℝ) < (q : ℝ) ^ (j : ℕ) := by exact_mod_cast hlt
  have h0 : (0 : ℝ) ≤ ((num q d f % q ^ (j : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  rw [pow_succ]
  constructor
  · rw [div_le_div_iff₀ hq' (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) hq']; nlinarith

/-- Facts about a point in the cell of an allowed digit: it is in `X_η`, `w` is in `[0, 1/3]`, and `w`
moves by less than `1/q` across the cell. -/
theorem cell_facts {q : ℕ} {η : ℝ} (hq : 0 < q) (hη : 0 ≤ η) (hη1 : η < 1 / 3) {b : ℕ} (hb : b ∈ digN q η)
    {x : ℝ} (hx1 : (b : ℝ) / q ≤ x) (hx2 : x < ((b : ℝ) + 1) / q) :
    InX η x ∧ 0 ≤ |sRep ((b : ℝ) / q)| ∧ |sRep ((b : ℝ) / q)| ≤ 1 / 3 ∧
      abs (|sRep x| - |sRep ((b : ℝ) / q)|) < 1 / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hcell : x - (b : ℝ) / q < 1 / q := by
    have : ((b : ℝ) + 1) / q = (b : ℝ) / q + 1 / q := by ring
    linarith
  have sRep_eq : ∀ y : ℝ, ∀ k : ℤ, (k : ℝ) - 1 / 2 ≤ y → y < k + 1 / 2 → sRep y = y - k := by
    intro y k h1 h2
    unfold sRep
    rw [show ⌊y + 1 / 2⌋ = k by rw [Int.floor_eq_iff]; constructor <;> linarith]
  rcases Finset.mem_union.1 hb with hb | hb
  · obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.1 hb
    have l1 : η * q ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hb1)
    have l2 : (b : ℝ) + 1 ≤ q / 3 := by
      have := Nat.floor_le (show (0 : ℝ) ≤ q / 3 by positivity)
      have h' : ((b + 1 : ℕ) : ℝ) ≤ (⌊(q : ℝ) / 3⌋₊ : ℝ) := by exact_mod_cast hb2
      push_cast at h'; linarith
    have e1 : η ≤ (b : ℝ) / q := by rw [le_div_iff₀ hq']; linarith
    have e2 : ((b : ℝ) + 1) / q ≤ 1 / 3 := by rw [div_le_iff₀ hq']; linarith
    have s1 := sRep_eq x 0 (by push_cast; linarith) (by push_cast; linarith)
    have s2 := sRep_eq ((b : ℝ) / q) 0 (by push_cast; linarith) (by push_cast; linarith)
    simp only [Int.cast_zero, sub_zero] at s1 s2
    refine ⟨Or.inr ⟨by rw [s1]; linarith, by rw [s1]; linarith⟩, abs_nonneg _, ?_, ?_⟩
    · rw [s2, abs_of_nonneg (by linarith)]; linarith
    · have ex : |sRep x| = x := by rw [s1, abs_of_nonneg (by linarith)]
      have eb : |sRep ((b : ℝ) / q)| = (b : ℝ) / q := by rw [s2, abs_of_nonneg (by linarith)]
      rw [ex, eb, abs_lt]; constructor <;> linarith
  · obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.1 hb
    have l1 : 2 * (q : ℝ) / 3 ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hb1)
    have l2 : (b : ℝ) + 1 ≤ (1 - η) * q := by
      have := Nat.floor_le (show (0 : ℝ) ≤ (1 - η) * q by nlinarith)
      have h' : ((b + 1 : ℕ) : ℝ) ≤ (⌊(1 - η) * (q : ℝ)⌋₊ : ℝ) := by exact_mod_cast hb2
      push_cast at h'; linarith
    have e1 : 2 / 3 ≤ (b : ℝ) / q := by rw [le_div_iff₀ hq']; linarith
    have e2 : ((b : ℝ) + 1) / q ≤ 1 - η := by rw [div_le_iff₀ hq']; linarith
    have s1 := sRep_eq x 1 (by push_cast; linarith) (by push_cast; linarith)
    have s2 := sRep_eq ((b : ℝ) / q) 1 (by push_cast; linarith) (by push_cast; linarith)
    simp only [Int.cast_one] at s1 s2
    refine ⟨Or.inl ⟨by rw [s1]; linarith, by rw [s1]; linarith⟩, abs_nonneg _, ?_, ?_⟩
    · rw [s2, abs_of_nonpos (by linarith)]; linarith
    · have ex : |sRep x| = 1 - x := by rw [s1, abs_of_nonpos (by linarith)]; ring
      have eb : |sRep ((b : ℝ) / q)| = 1 - (b : ℝ) / q := by
        rw [s2, abs_of_nonpos (by linarith)]; ring
      rw [ex, eb, abs_lt]; constructor <;> linarith

/-- `(a - b : ℕ) ≥ a - b` over the reals. -/
theorem cast_tsub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

/-- The number of allowed digits is at least `q(2/3 - 2η) - 4`. -/
theorem card_digN_ge {q : ℕ} {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (q : ℝ) * (2 / 3 - 2 * η) - 4 ≤ ((digN q η).card : ℝ) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hdisj : Disjoint (Ico ⌈η * q⌉₊ ⌊(q : ℝ) / 3⌋₊) (Ico ⌈2 * (q : ℝ) / 3⌉₊ ⌊(1 - η) * q⌋₊) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have a := (Finset.mem_Ico.1 h1).2
    have b := (Finset.mem_Ico.1 h2).1
    have c : ⌊(q : ℝ) / 3⌋₊ ≤ ⌈2 * (q : ℝ) / 3⌉₊ := by
      have := Nat.floor_le (show (0 : ℝ) ≤ q / 3 by positivity)
      have := Nat.le_ceil (2 * (q : ℝ) / 3)
      exact_mod_cast (show (⌊(q : ℝ) / 3⌋₊ : ℝ) ≤ ⌈2 * (q : ℝ) / 3⌉₊ by linarith)
    omega
  unfold digN
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico, Nat.cast_add]
  have a1 := cast_tsub_ge ⌊(q : ℝ) / 3⌋₊ ⌈η * q⌉₊
  have a2 := cast_tsub_ge ⌊(1 - η) * (q : ℝ)⌋₊ ⌈2 * (q : ℝ) / 3⌉₊
  have f1 := Nat.lt_floor_add_one ((q : ℝ) / 3)
  have f2 := Nat.lt_floor_add_one ((1 - η) * (q : ℝ))
  have c1 := Nat.ceil_lt_add_one (show 0 ≤ η * (q : ℝ) by positivity)
  have c2 := Nat.ceil_lt_add_one (show 0 ≤ 2 * (q : ℝ) / 3 by positivity)
  nlinarith

/-- `dig` has as many elements as `digN` (all allowed digits are below `q`). -/
theorem card_dig {q : ℕ} {η : ℝ} (hη : 0 ≤ η) : (dig q η).card = (digN q η).card := by
  refine Finset.card_bij (fun b _ => (b : ℕ)) (fun b hb => (Finset.mem_filter.1 hb).2)
    (fun _ _ _ _ h => Fin.ext h) (fun n hn => ?_)
  have hlt : n < q := by
    rcases Finset.mem_union.1 hn with h | h
    · have := (Finset.mem_Ico.1 h).2
      have : (⌊(q : ℝ) / 3⌋₊ : ℝ) ≤ q / 3 := Nat.floor_le (by positivity)
      have : (n : ℝ) < q / 3 := by
        have h' : (n : ℝ) < (⌊(q : ℝ) / 3⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 h).2
        linarith
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      exact_mod_cast (show (n : ℝ) < q by linarith)
    · have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have : (n : ℝ) < (⌊(1 - η) * (q : ℝ)⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 h).2
      by_cases hpos : 0 ≤ (1 - η) * (q : ℝ)
      · have := Nat.floor_le hpos
        exact_mod_cast (show (n : ℝ) < q by nlinarith)
      · rw [Nat.floor_of_nonpos (by linarith)] at this
        exact absurd this (not_lt.2 (by simp))
  exact ⟨⟨n, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩, rfl⟩

end LeanProofs.E142.FiveTerms
