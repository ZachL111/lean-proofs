import LeanProofs.Common.OddWeird.Sums

/-!
# Subset sums as bit masks, for kernel computation

`bitsOf l` is the natural number whose binary digit `t` is `1` exactly when `t` is a sum of a subset of the
list `l` (for a list without repetitions): start with `1` (the empty sum) and for each weight `x` take
`v ||| (v <<< x)`. The kernel evaluates `|||`, `<<<`, `>>>`, `&&&`, `^^^` on literals with GMP, so these
checks run by `decide` far beyond the reach of `Finset.powerset`.

* `testBit_bitsOf`: digit `t` of `bitsOf l` is set iff `t ∈ sums l.toFinset`;
* `intervalBits_spec`: a mask test for "every integer of `[B, top - B]` is a subset sum".
-/

namespace LeanProofs.OddWeird

open Finset

/-- Subset sums of the weights `l`, as a bit mask. -/
def bitsOf : List ℕ → ℕ
  | [] => 1
  | x :: l => bitsOf l ||| (bitsOf l <<< x)

theorem testBit_one_iff (t : ℕ) : (1 : ℕ).testBit t = true ↔ t = 0 := by
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]

theorem testBit_bitsOf : ∀ (l : List ℕ), l.Nodup → ∀ t, (bitsOf l).testBit t = true ↔ t ∈ sums l.toFinset
  | [], _, t => by
    rw [bitsOf, testBit_one_iff]
    simp [sums]
  | x :: l, hl, t => by
    have hx : x ∉ l.toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.1 hl).1
    rw [List.toFinset_cons, mem_sums_insert hx, ← testBit_bitsOf l (List.nodup_cons.1 hl).2 t,
      ← testBit_bitsOf l (List.nodup_cons.1 hl).2 (t - x)]
    simp only [bitsOf, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]

/-- `true` when the digits `B, …, top - B` of `v` are all set (for `2B ≤ top + 1`). -/
def intervalBits (v B top : ℕ) : Bool :=
  decide (2 * B ≤ top + 1) && (((v >>> B) &&& (2 ^ (top + 1 - 2 * B) - 1)) == 2 ^ (top + 1 - 2 * B) - 1)

theorem intervalBits_spec {v B top : ℕ} (h : intervalBits v B top = true) :
    ∀ y, B ≤ y → y + B ≤ top → v.testBit y = true := by
  intro y h1 h2
  unfold intervalBits at h
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨_, h⟩ := h
  have := congrArg (fun w => w.testBit (y - B)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at this
  have hlt : y - B < top + 1 - 2 * B := by omega
  simp only [hlt, decide_true, Bool.and_true] at this
  rwa [show B + (y - B) = y by omega] at this

theorem intervalIn_of_bits {l : List ℕ} (hl : l.Nodup) {B top : ℕ}
    (h : intervalBits (bitsOf l) B top = true) : IntervalIn (sums l.toFinset) B top := by
  intro y h1 h2
  exact (testBit_bitsOf l hl y).1 (intervalBits_spec h y h1 h2)

end LeanProofs.OddWeird

namespace LeanProofs.OddWeird

open Finset

/-- The gap recurrence of `erdos470-i/arithmetic`, Section 2, as a computation: the weights are adjoined from
the end of the list to its head (so a list sorted in decreasing order is processed in increasing order); the
result is a gap bound for the subset sums. -/
def gapRec : List ℕ → ℕ
  | [] => 0
  | x :: l => max (gapRec l) (x - l.sum)

theorem gapAll_gapRec : ∀ l : List ℕ, l.Nodup → GapAll (sums l.toFinset) l.sum (gapRec l)
  | [], _ => by intro y hy; simp at hy
  | x :: l, hl => by
    have hx : x ∉ l.toFinset := by rw [List.mem_toFinset]; exact (List.nodup_cons.1 hl).1
    have ih := gapAll_gapRec l (List.nodup_cons.1 hl).2
    have hs : ∑ i ∈ l.toFinset, i = l.sum := by
      rw [List.sum_toFinset _ (List.nodup_cons.1 hl).2]; simp
    rw [← hs] at ih
    have := gapAll_insert hx ih
    rw [sum_insert hx, hs] at this
    rw [List.toFinset_cons, List.sum_cons, gapRec]
    exact this

theorem maxGap_le_gapRec {l : List ℕ} (hl : l.Nodup) : maxGap (sums l.toFinset) ≤ gapRec l := by
  rw [maxGap_sums_le_iff]
  have hs : ∑ i ∈ l.toFinset, i = l.sum := by rw [List.sum_toFinset _ hl]; simp
  rw [hs]; exact gapAll_gapRec l hl

end LeanProofs.OddWeird
