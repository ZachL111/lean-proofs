import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Copied from open-conjectures-public problems/guo-zeng-parity/lean/GZParity/Base.lean at commit ba5d7c6
(namespace and imports changed only).

# The inner sums

For `alt = false` the weight is `(2k+1)^(2r+1)`, for `alt = true` it is
`(-1)^k (2k+1)^(2r+1)`. We show `u!^2 * hsum r u = (2u+1)! * ecoef r u`
for an explicitly recursive integer sequence `ecoef`.
-/

namespace LeanProofs.OCP.GuoZengParity
open Finset

def sg (alt : Bool) : ℤ := if alt then -1 else 1

def wt (alt : Bool) (r k : ℕ) : ℤ := sg alt ^ k * (2 * k + 1) ^ (2 * r + 1)

def hsum (alt : Bool) (r u : ℕ) : ℤ :=
  ∑ k ∈ range (u + 1), wt alt r k * ((2 * u + 1).choose (u - k) : ℤ)

def ecoef (alt : Bool) : ℕ → ℕ → ℤ
  | 0, u => if alt then (if u = 0 then 1 else 0) else 1
  | r + 1, u => (2 * u + 1) ^ 2 * ecoef alt r u - 4 * u ^ 2 * ecoef alt r (u - 1)

lemma key_term (j k : ℕ) :
    ((2 * k + 1 : ℤ)) ^ 2 * ((2 * (k + j) + 3).choose (j + 1) : ℤ)
      = (2 * (k + j) + 3 : ℤ) ^ 2 * ((2 * (k + j) + 3).choose (j + 1) : ℤ)
        - 8 * ((k + j : ℕ) + 1 : ℤ) * (2 * (k + j) + 3) * ((2 * (k + j) + 1).choose j : ℤ) := by
  have E1 := Nat.add_one_mul_choose_eq (2 * (k + j) + 2) j
  have E2 := Nat.choose_mul_succ_eq (2 * (k + j) + 1) j
  have h3 : 2 * (k + j) + 1 + 1 - j = 2 * k + j + 2 := by omega
  rw [h3] at E2
  have E1' : ((2 * (k + j) + 2 + 1 : ℕ) : ℤ) * ((2 * (k + j) + 2).choose j : ℤ)
      = ((2 * (k + j) + 2 + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast E1
  have E2' : ((2 * (k + j) + 1).choose j : ℤ) * ((2 * (k + j) + 1 + 1 : ℕ) : ℤ)
      = ((2 * (k + j) + 1 + 1).choose j : ℤ) * ((2 * k + j + 2 : ℕ) : ℤ) := by exact_mod_cast E2
  have a1 : 2 * (k + j) + 2 + 1 = 2 * (k + j) + 3 := by omega
  have a2 : 2 * (k + j) + 1 + 1 = 2 * (k + j) + 2 := by omega
  rw [a1] at E1'
  rw [a2] at E2'
  push_cast at E1' E2' ⊢
  linear_combination (4 * (2 * (k:ℤ) + j + 2)) * E1' + (4 * (2 * ((k:ℤ) + j) + 3)) * E2'


lemma wt_succ (alt : Bool) (r k : ℕ) : wt alt (r + 1) k = wt alt r k * (2 * k + 1) ^ 2 := by
  unfold wt; ring

lemma term_rec (alt : Bool) (r u k : ℕ) (hk : k ≤ u) :
    wt alt (r + 1) k * ((2 * (u + 1) + 1).choose (u + 1 - k) : ℤ)
      = (2 * ((u : ℤ) + 1) + 1) ^ 2 * (wt alt r k * ((2 * (u + 1) + 1).choose (u + 1 - k) : ℤ))
        - 8 * ((u : ℤ) + 1) * (2 * ((u : ℤ) + 1) + 1)
          * (wt alt r k * ((2 * u + 1).choose (u - k) : ℤ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : k + j + 1 - k = j + 1 := by omega
  have e2 : k + j - k = j := by omega
  have e3 : 2 * (k + j + 1) + 1 = 2 * (k + j) + 3 := by ring
  rw [e1, e2, e3, wt_succ]
  have := key_term j k
  push_cast at this ⊢
  linear_combination (wt alt r k) * this

lemma hsum_rec (alt : Bool) (r u : ℕ) :
    hsum alt (r + 1) (u + 1)
      = (2 * ((u : ℤ) + 1) + 1) ^ 2 * hsum alt r (u + 1)
        - 8 * ((u : ℤ) + 1) * (2 * ((u : ℤ) + 1) + 1) * hsum alt r u := by
  unfold hsum
  rw [sum_range_succ, sum_range_succ (fun k => wt alt r k * _)]
  rw [sum_congr rfl (fun k hk => term_rec alt r u k (Nat.lt_succ_iff.mp (mem_range.mp hk)))]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, wt_succ]
  have : u + 1 - (u + 1) = 0 := Nat.sub_self _
  rw [this]
  push_cast
  ring

lemma hsum_rec_zero (alt : Bool) (r : ℕ) : hsum alt (r + 1) 0 = hsum alt r 0 := by
  simp [hsum, wt]

/-- Reflection of a sum against `choose N (u - k)`. -/
lemma reflect (g : ℕ → ℤ) (N u : ℕ) :
    ∑ k ∈ range (u + 1), g k * (N.choose (u - k) : ℤ)
      = ∑ j ∈ range (u + 1), g (u - j) * (N.choose j : ℤ) := by
  rw [← sum_range_reflect]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have : u - (u + 1 - 1 - j) = j := by omega
  rw [show u + 1 - 1 - j = u - j by omega, show u - (u - j) = j by omega]

lemma partial_pos (M m : ℕ) :
    ∑ j ∈ range (m + 1), (((M : ℤ) + 1) - 2 * j) * ((M + 1).choose j : ℤ)
      = ((M : ℤ) + 1) * (M.choose m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have E := Nat.add_one_mul_choose_eq M m
    have P := Nat.choose_succ_succ' M m
    have E' : ((M : ℤ) + 1) * (M.choose m : ℤ) = ((M + 1).choose (m + 1) : ℤ) * ((m : ℤ) + 1) := by
      exact_mod_cast E
    have P' : ((M + 1).choose (m + 1) : ℤ) = (M.choose m : ℤ) + (M.choose (m + 1) : ℤ) := by
      exact_mod_cast P
    push_cast
    linear_combination 2 * E' + ((M : ℤ) + 1) * P'

lemma term_alt (M i : ℕ) :
    (((M : ℤ) + 1) - 2 * ((i : ℤ) + 1)) * ((M + 1).choose (i + 1) : ℤ)
      = ((M : ℤ) + 1) * (M.choose (i + 1) : ℤ) - ((M : ℤ) + 1) * (M.choose i : ℤ) := by
  have E := Nat.add_one_mul_choose_eq M i
  have P := Nat.choose_succ_succ' M i
  have E' : ((M : ℤ) + 1) * (M.choose i : ℤ) = ((M + 1).choose (i + 1) : ℤ) * ((i : ℤ) + 1) := by
    exact_mod_cast E
  have P' : ((M + 1).choose (i + 1) : ℤ) = (M.choose i : ℤ) + (M.choose (i + 1) : ℤ) := by
    exact_mod_cast P
  linear_combination 2 * E' + ((M : ℤ) + 1) * P'

lemma partial_alt (L m : ℕ) :
    ∑ j ∈ range (m + 2), (-1 : ℤ) ^ j * (((L : ℤ) + 2) - 2 * j) * ((L + 2).choose j : ℤ)
      = ((L : ℤ) + 2) * ((-1) ^ m * ((L.choose m : ℤ) - (L.choose (m + 1) : ℤ))) := by
  rw [sum_range_succ']
  have h1 : ∀ i ∈ range (m + 1),
      (-1 : ℤ) ^ (i + 1) * (((L : ℤ) + 2) - 2 * ((i + 1 : ℕ) : ℤ)) * ((L + 2).choose (i + 1) : ℤ)
        = ((L : ℤ) + 2) * ((-1) ^ (i + 1) * ((L + 1).choose (i + 1) : ℤ))
          + ((L : ℤ) + 2) * ((-1) ^ i * ((L + 1).choose i : ℤ)) := by
    intro i _
    have := term_alt (L + 1) i
    push_cast at this ⊢
    rw [pow_succ]
    linear_combination (-1 : ℤ) ^ i * (-1) * this
  rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum]
  have A := @Int.alternating_sum_range_choose_eq_choose L (m + 1)
  have B := @Int.alternating_sum_range_choose_eq_choose L m
  rw [sum_range_succ'] at A
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at A
  push_cast at A B ⊢
  rw [B, Nat.choose_zero_right]
  push_cast
  linear_combination ((L : ℤ) + 2) * A


lemma neg_one_pow_sub (j d : ℕ) : (-1 : ℤ) ^ (j + d - j) = (-1) ^ (j + d) * (-1) ^ j := by
  have h : ((-1 : ℤ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [show j + d - j = d by omega, pow_add]
  linear_combination (-(-1 : ℤ) ^ d) * h

lemma hsum_pos_zero (u : ℕ) : hsum false 0 u = (2 * (u : ℤ) + 1) * ((2 * u).choose u : ℤ) := by
  unfold hsum
  rw [reflect (wt false 0)]
  have h := partial_pos (2 * u) u
  push_cast at h
  rw [← h]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [wt, sg, Bool.false_eq_true, if_false, one_pow, one_mul, mul_zero, zero_add, pow_one]
  push_cast [Nat.cast_sub hj']
  ring

lemma hsum_alt_zero_succ (m : ℕ) : hsum true 0 (m + 1) = 0 := by
  unfold hsum
  rw [reflect (wt true 0)]
  have h := partial_alt (2 * m + 1) (m + 1 - 1)
  rw [show m + 1 - 1 + 2 = m + 1 + 1 by omega, show m + 1 - 1 = m by omega,
    Nat.choose_symm_half, sub_self, mul_zero, mul_zero] at h
  have key : ∀ j ∈ range (m + 1 + 1),
      wt true 0 (m + 1 - j) * ((2 * (m + 1) + 1).choose j : ℤ)
        = (-1) ^ (m + 1) * ((-1 : ℤ) ^ j * (((2 * m + 1 : ℕ) : ℤ) + 2 - 2 * j)
            * ((2 * m + 1 + 2).choose j : ℤ)) := by
    intro j hj
    have hj' : j ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj'
    have hs : ((-1 : ℤ)) ^ (m + 1 - j) = (-1) ^ (m + 1) * (-1) ^ j := by
      rw [hd]; exact neg_one_pow_sub j d
    simp only [wt, sg, if_true]
    rw [hs, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring]
    push_cast [Nat.cast_sub hj']
    ring
  rw [sum_congr rfl key, ← mul_sum, h, mul_zero]

lemma hsum_alt_zero_zero : hsum true 0 0 = 1 := by
  simp [hsum, wt]

/-- The base identity `u!^2 * hsum = (2u+1)! * ecoef`. -/
theorem hsum_eq (alt : Bool) (r u : ℕ) :
    ((u.factorial : ℤ)) ^ 2 * hsum alt r u = ((2 * u + 1).factorial : ℤ) * ecoef alt r u := by
  induction r generalizing u with
  | zero =>
    cases alt with
    | false =>
      rw [hsum_pos_zero]
      simp only [ecoef, Bool.false_eq_true, if_false, mul_one]
      have h1 := Nat.choose_mul_factorial_mul_factorial (show u ≤ 2 * u by omega)
      rw [show 2 * u - u = u by omega] at h1
      rw [Nat.factorial_succ, ← h1]
      push_cast
      ring
    | true =>
      cases u with
      | zero => simp [hsum_alt_zero_zero, ecoef]
      | succ m => simp [hsum_alt_zero_succ, ecoef]
  | succ r ih =>
    cases u with
    | zero =>
      rw [hsum_rec_zero]
      have := ih 0
      simp only [ecoef]
      simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero] at this ⊢
      linear_combination this
    | succ m =>
      rw [hsum_rec]
      have I1 := ih (m + 1)
      have I0 := ih m
      simp only [ecoef, show m + 1 - 1 = m by omega]
      rw [Nat.factorial_succ] at I1 ⊢
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ] at I1 ⊢
      push_cast at I1 I0 ⊢
      linear_combination (2 * (m : ℤ) + 3) ^ 2 * I1
        - 8 * ((m : ℤ) + 1) ^ 3 * (2 * m + 3) * I0

end LeanProofs.OCP.GuoZengParity
