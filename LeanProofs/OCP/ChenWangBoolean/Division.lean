import LeanProofs.OCP.ChenWangBoolean.Positive
import LeanProofs.OCP.ChenWangBoolean.Negative

/-! Copied from open-conjectures-public problems/chen-wang-boolean/lean/Boolean/Division.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! The floor inequality, first for signed inputs and then for natural numbers. -/

namespace LeanProofs.OCP.ChenWangBoolean
open Finset

variable {ι : Type*} [DecidableEq ι] {I A B : Finset ι} {i : ι} {x : ι → ℤ} {d : ℤ}

theorem remainder_bound (hI : I.Nonempty) (hd : 0 < d) (x : ι → ℤ) :
    vertex I d x ≤ total I d x := by
  by_contra! h
  let y := center d ∘ x
  have hy : ∀ i ∈ I, -d ≤ 2 * y i ∧ 2 * y i < d := fun i _ => center_bounds hd (x i)
  have h' : total I d y < vertex I d y := by
    simpa only [y, total_center, vertex_center] using h
  have he := identity hI d y
  have hgap : (∑ i ∈ I, mult I * y i / d) <
      ∑ S ∈ I.powerset, (∑ i ∈ S, y i) / d := by
    apply lt_of_mul_lt_mul_left _ hd.le
    omega
  have h₁ := mul_le_mul_of_nonneg_left
    (show (∑ i ∈ I, mult I * y i / d) + 1 ≤
      ∑ S ∈ I.powerset, (∑ i ∈ S, y i) / d by omega) hd.le
  have h₂ := vertex_lt hI hd y
  have ht : total I d y < (I.card - 1 : ℤ) * d := by linarith only [he, h₁, h₂]
  have h₃ := all_sums_lt hd hy (h'.trans h₂)
  have hb := signed_bound hd hy ht (fun S hS => loss_nonneg hd (h₃ S hS))
  unfold loss at hb
  rw [sum_neg_distrib] at hb
  omega

theorem floor_bound (hI : I.Nonempty) (hd : 0 < d) (x : ι → ℤ) :
    (∑ S ∈ I.powerset, (∑ i ∈ S, x i) / d) ≤ ∑ i ∈ I, mult I * x i / d := by
  have := remainder_bound hI hd x
  have := identity hI d x
  apply le_of_mul_le_mul_left _ hd
  omega

theorem nat_floor_bound (hI : I.Nonempty) {b : ℕ} (hb : 0 < b) (a : ι → ℕ) :
    (∑ S ∈ I.powerset, (∑ i ∈ S, a i) / b) ≤ ∑ i ∈ I, 2 ^ (I.card - 1) * a i / b := by
  have h := floor_bound hI (d := b) (by exact_mod_cast hb) (fun i => (a i : ℤ))
  unfold mult at h
  exact_mod_cast h

end LeanProofs.OCP.ChenWangBoolean
