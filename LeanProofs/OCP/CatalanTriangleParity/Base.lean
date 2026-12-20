import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Copied from open-conjectures-public problems/catalan-triangle-parity/lean/CatParity/Base.lean at commit
ba5d7c6 (namespace and imports changed only).

# The inner sums

`hsum R u = ∑_{k=0}^{u} k^(2R+1) C(2u, u-k)`. We show
`v!^2 * hsum R (v+1) = (2v+1)! * ecoef R (v+1)` for an explicitly recursive integer
sequence `ecoef`, and `hsum R 0 = 0`.
-/

namespace LeanProofs.OCP.CatalanTriangleParity
open Finset

/-- The inner sum `∑_{k=0}^{u} k^(2R+1) C(2u, u-k)`. -/
def hsum (R u : ℕ) : ℤ :=
  ∑ k ∈ range (u + 1), (k : ℤ) ^ (2 * R + 1) * ((2 * u).choose (u - k) : ℤ)

/-- `e_0(u) = [u ≠ 0]`, `e_{R+1}(u) = u^2 e_R(u) - u(u-1) e_R(u-1)`. -/
def ecoef : ℕ → ℕ → ℤ
  | 0, u => if u = 0 then 0 else 1
  | R + 1, u => (u : ℤ) ^ 2 * ecoef R u - (u : ℤ) * ((u : ℤ) - 1) * ecoef R (u - 1)

lemma key_term (j k : ℕ) :
    (k : ℤ) ^ 2 * ((2 * (k + j) + 2).choose (j + 1) : ℤ)
      = ((k : ℤ) + j + 1) ^ 2 * ((2 * (k + j) + 2).choose (j + 1) : ℤ)
        - 2 * ((k : ℤ) + j + 1) * (2 * ((k : ℤ) + j) + 1) * ((2 * (k + j)).choose j : ℤ) := by
  have E1 := Nat.add_one_mul_choose_eq (2 * (k + j) + 1) j
  have E2 := Nat.choose_mul_succ_eq (2 * (k + j)) j
  have h3 : 2 * (k + j) + 1 - j = 2 * k + j + 1 := by omega
  rw [h3] at E2
  have a1 : 2 * (k + j) + 1 + 1 = 2 * (k + j) + 2 := by omega
  rw [a1] at E1
  have E1' : ((2 * (k + j) + 2 : ℕ) : ℤ) * ((2 * (k + j) + 1).choose j : ℤ)
      = ((2 * (k + j) + 2).choose (j + 1) : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast E1
  have E2' : ((2 * (k + j)).choose j : ℤ) * ((2 * (k + j) + 1 : ℕ) : ℤ)
      = ((2 * (k + j) + 1).choose j : ℤ) * ((2 * k + j + 1 : ℕ) : ℤ) := by exact_mod_cast E2
  push_cast at E1' E2' ⊢
  linear_combination (2 * (k : ℤ) + j + 1) * E1' + (2 * ((k : ℤ) + j) + 2) * E2'

lemma term_rec (R v k : ℕ) (hk : k ≤ v) :
    (k : ℤ) ^ (2 * (R + 1) + 1) * ((2 * (v + 1)).choose (v + 1 - k) : ℤ)
      = ((v : ℤ) + 1) ^ 2 * ((k : ℤ) ^ (2 * R + 1) * ((2 * (v + 1)).choose (v + 1 - k) : ℤ))
        - 2 * ((v : ℤ) + 1) * (2 * (v : ℤ) + 1)
          * ((k : ℤ) ^ (2 * R + 1) * ((2 * v).choose (v - k) : ℤ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : k + j + 1 - k = j + 1 := by omega
  have e2 : k + j - k = j := by omega
  have e3 : 2 * (k + j + 1) = 2 * (k + j) + 2 := by ring
  rw [e1, e2, e3]
  have := key_term j k
  push_cast at this ⊢
  rw [show 2 * (R + 1) + 1 = (2 * R + 1) + 2 by ring, pow_add]
  linear_combination ((k : ℤ) ^ (2 * R + 1)) * this

lemma hsum_rec (R v : ℕ) :
    hsum (R + 1) (v + 1)
      = ((v : ℤ) + 1) ^ 2 * hsum R (v + 1)
        - 2 * ((v : ℤ) + 1) * (2 * (v : ℤ) + 1) * hsum R v := by
  unfold hsum
  rw [sum_range_succ, sum_range_succ (fun k => (k : ℤ) ^ (2 * R + 1) * _)]
  rw [sum_congr rfl (fun k hk => term_rec R v k (Nat.lt_succ_iff.mp (mem_range.mp hk)))]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [Nat.sub_self]
  push_cast
  ring

lemma hsum_zero (R : ℕ) : hsum R 0 = 0 := by
  simp [hsum]

/-- Reflection of a sum against `choose N (u - k)`. -/
lemma reflect (g : ℕ → ℤ) (N u : ℕ) :
    ∑ k ∈ range (u + 1), g k * (N.choose (u - k) : ℤ)
      = ∑ j ∈ range (u + 1), g (u - j) * (N.choose j : ℤ) := by
  rw [← sum_range_reflect]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show u + 1 - 1 - j = u - j by omega, show u - (u - j) = j by omega]

lemma partial_sum (v m : ℕ) :
    ∑ j ∈ range (m + 1), (((v : ℤ) + 1) - j) * ((2 * v + 2).choose j : ℤ)
      = ((v : ℤ) + 1) * ((2 * v + 1).choose m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have E := Nat.add_one_mul_choose_eq (2 * v + 1) m
    have P := Nat.choose_succ_succ' (2 * v + 1) m
    rw [show 2 * v + 1 + 1 = 2 * v + 2 by omega] at E P
    have E' : ((2 * v + 2 : ℕ) : ℤ) * ((2 * v + 1).choose m : ℤ)
        = ((2 * v + 2).choose (m + 1) : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast E
    have P' : ((2 * v + 2).choose (m + 1) : ℤ)
        = ((2 * v + 1).choose m : ℤ) + ((2 * v + 1).choose (m + 1) : ℤ) := by exact_mod_cast P
    push_cast at E' ⊢
    linear_combination E' + ((v : ℤ) + 1) * P'

lemma hsum_zero_succ (v : ℕ) : hsum 0 (v + 1) = ((v : ℤ) + 1) * ((2 * v + 1).choose (v + 1) : ℤ) := by
  unfold hsum
  rw [reflect (fun k => (k : ℤ) ^ (2 * 0 + 1))]
  rw [show 2 * (v + 1) = 2 * v + 2 by ring]
  rw [← partial_sum v (v + 1)]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ v + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  push_cast [Nat.cast_sub hj']
  ring

/-- The base identity `v!^2 * hsum R (v+1) = (2v+1)! * ecoef R (v+1)`. -/
theorem hsum_eq (R v : ℕ) :
    ((v.factorial : ℤ)) ^ 2 * hsum R (v + 1) = ((2 * v + 1).factorial : ℤ) * ecoef R (v + 1) := by
  induction R generalizing v with
  | zero =>
    rw [hsum_zero_succ]
    simp only [ecoef, Nat.add_one_ne_zero, if_false, mul_one]
    have h1 := Nat.choose_mul_factorial_mul_factorial (show v + 1 ≤ 2 * v + 1 by omega)
    rw [show 2 * v + 1 - (v + 1) = v by omega, Nat.factorial_succ] at h1
    rw [← h1]
    push_cast
    ring
  | succ R ih =>
    cases v with
    | zero =>
      rw [hsum_rec, hsum_zero]
      have := ih 0
      simp only [ecoef, show 0 + 1 - 1 = 0 by rfl]
      simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, zero_add] at this ⊢
      push_cast
      linear_combination this
    | succ w =>
      rw [hsum_rec]
      have I1 := ih (w + 1)
      have I0 := ih w
      simp only [ecoef, show w + 1 + 1 - 1 = w + 1 by omega]
      rw [Nat.factorial_succ] at I1 ⊢
      rw [show 2 * (w + 1) + 1 = (2 * w + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * w + 2 = (2 * w + 1) + 1 by ring, Nat.factorial_succ] at I1 ⊢
      push_cast at I1 I0 ⊢
      linear_combination ((w : ℤ) + 2) ^ 2 * I1
        - 2 * ((w : ℤ) + 2) * (2 * w + 3) * ((w : ℤ) + 1) ^ 2 * I0

end LeanProofs.OCP.CatalanTriangleParity
