import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Copied from open-conjectures-public problems/chen-wang-boolean/lean/Boolean/Basic.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-!
# Subset sums in the Boolean factorial inequality

Every coordinate is counted in half of the subsets. In subsequent estimates we
will keep all the subsets inside A and the subsets with one extra element.
-/
namespace LeanProofs.OCP.ChenWangBoolean
open Finset

variable {ι : Type*} {I A B : Finset ι} {i : ι} {x : ι → ℤ} {d : ℤ}

def mult (I : Finset ι) : ℤ := 2 ^ (I.card - 1)

lemma mult_pos (I : Finset ι) : 0 < mult I := by
  unfold mult
  positivity

lemma card_le_mult (I : Finset ι) : (I.card : ℤ) ≤ mult I := by
  unfold mult
  have h := Nat.lt_two_pow_self (n := I.card - 1)
  have : I.card ≤ 2 ^ (I.card - 1) := by omega
  exact_mod_cast this

variable [DecidableEq ι]

lemma split (hi : i ∈ I) (f : Finset ι → ℤ) :
    ∑ S ∈ I.powerset, f S =
      ∑ S ∈ (I.erase i).powerset, (f S + f (insert i S)) := by
  rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase i I) f, insert_erase hi]

lemma pairs (hi : i ∈ I) (f : Finset ι → ℤ) {b : ℤ}
    (h : ∀ S ⊆ I.erase i, b ≤ f S + f (insert i S)) :
    mult I * b ≤ ∑ S ∈ I.powerset, f S := by
  rw [split hi]
  have h' := sum_le_sum (s := (I.erase i).powerset)
    (f := fun _ => b) (g := fun S => f S + f (insert i S))
    (fun S hS => h S (mem_powerset.mp hS))
  simpa [mult, card_erase_of_mem hi] using h'

lemma layers (hAB : Disjoint A B) (f : Finset ι → ℤ)
    (hf : ∀ S ⊆ A ∪ B, 0 ≤ f S) :
    (∑ S ∈ A.powerset, f S) +
      (∑ j ∈ B, ∑ S ∈ A.powerset, f (insert j S)) ≤
      ∑ S ∈ (A ∪ B).powerset, f S := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert j B hj ih =>
    rw [disjoint_insert_right] at hAB
    rw [union_insert] at hf ⊢
    have hj' : j ∉ A ∪ B := by simp [hAB.1, hj]
    rw [sum_powerset_insert hj', sum_insert hj]
    have h₁ := ih hAB.2 (fun S hS => hf S (hS.trans (subset_insert _ _)))
    have h₂ : (∑ S ∈ A.powerset, f (insert j S)) ≤
        ∑ S ∈ (A ∪ B).powerset, f (insert j S) := by
      apply sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr subset_union_left)
      intro S hS _
      exact hf _ (insert_subset_insert j (mem_powerset.mp hS))
    omega

private lemma balance_twice (I : Finset ι) (x : ι → ℤ) :
    2 * (∑ S ∈ I.powerset, ∑ i ∈ S, x i) = 2 ^ I.card * ∑ i ∈ I, x i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_powerset_insert hi, card_insert_of_notMem hi, pow_succ, sum_insert hi]
    have ht : (∑ S ∈ I.powerset, ∑ j ∈ insert i S, x j) =
        ∑ S ∈ I.powerset, (x i + ∑ j ∈ S, x j) :=
      sum_congr rfl fun S hS => sum_insert (notMem_mono (mem_powerset.mp hS) hi)
    rw [ht, sum_add_distrib, sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    linarith

lemma balance (hI : I.Nonempty) (x : ι → ℤ) :
    (∑ S ∈ I.powerset, ∑ i ∈ S, x i) = ∑ i ∈ I, mult I * x i := by
  rw [← mul_sum]
  have h : 2 ^ I.card = (2 : ℤ) * mult I := by
    unfold mult
    rw [← pow_succ', Nat.sub_add_cancel (card_pos.mpr hI)]
  have h' := balance_twice I x
  rw [h, mul_assoc] at h'
  omega

end LeanProofs.OCP.ChenWangBoolean
