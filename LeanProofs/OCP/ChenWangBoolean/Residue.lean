import LeanProofs.OCP.ChenWangBoolean.Basic

/-! Copied from open-conjectures-public problems/chen-wang-boolean/lean/Boolean/Residue.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Centered representatives and localization of a possible floor inequality failure. -/

namespace LeanProofs.OCP.ChenWangBoolean
open Finset

variable {ι : Type*} {I A B : Finset ι} {i : ι} {x : ι → ℤ} {d : ℤ}

def center (d x : ℤ) := if 2 * (x % d) < d then x % d else x % d - d

lemma center_mod (d x : ℤ) : center d x % d = x % d := by
  unfold center
  split <;> simp

lemma center_bounds (hd : 0 < d) (x : ℤ) :
    -d ≤ 2 * center d x ∧ 2 * center d x < d := by
  have := Int.emod_nonneg x hd.ne'
  have := Int.emod_lt_of_pos x hd
  unfold center
  split <;> omega

lemma pair_cost (hd : 0 < d) (a b : ℤ) (ha : -d ≤ 2 * a ∧ 2 * a < d) :
    |a| ≤ b % d + (a + b) % d := by
  have h := Int.emod_add_mul_ediv b d
  have k := Int.emod_add_mul_ediv (a + b) d
  have := Int.emod_nonneg b hd.ne'
  have := Int.emod_nonneg (a + b) hd.ne'
  apply abs_le.mpr
  rcases lt_trichotomy (b / d) ((a + b) / d) with hl | he | hg
  · have ht := mul_le_mul_of_nonneg_left (show b / d + 1 ≤ (a + b) / d by omega) hd.le
    rw [mul_add, mul_one] at ht
    omega
  · rw [he] at h
    omega
  · have ht := mul_le_mul_of_nonneg_left (show (a + b) / d + 1 ≤ b / d by omega) hd.le
    rw [mul_add, mul_one] at ht
    omega

def cost (d : ℤ) (x : ι → ℤ) (S : Finset ι) := (∑ i ∈ S, x i) % d
def total (I : Finset ι) (d : ℤ) (x : ι → ℤ) := ∑ S ∈ I.powerset, cost d x S
def vertex (I : Finset ι) (d : ℤ) (x : ι → ℤ) := ∑ i ∈ I, (mult I * x i) % d

lemma total_center (I : Finset ι) (d : ℤ) (x : ι → ℤ) :
    total I d (center d ∘ x) = total I d x := by
  unfold total cost
  apply sum_congr rfl
  intro S _
  rw [sum_int_mod, sum_int_mod S d x]
  simp only [Function.comp_apply, center_mod]

lemma vertex_center (I : Finset ι) (d : ℤ) (x : ι → ℤ) :
    vertex I d (center d ∘ x) = vertex I d x := by
  apply sum_congr rfl
  intro i _
  rw [Int.mul_emod, Int.mul_emod (mult I) (x i)]
  simp only [Function.comp_apply, center_mod]

lemma vertex_lt (hI : I.Nonempty) (hd : 0 < d) (x : ι → ℤ) :
    vertex I d x < I.card * d := by
  have ht := sum_lt_sum_of_nonempty (s := I) (f := fun i => (mult I * x i) % d)
    (g := fun _ => d) hI (fun _ _ => Int.emod_lt_of_pos _ hd)
  simpa [vertex] using ht

variable [DecidableEq ι]

lemma cost_bound (hd : 0 < d) (hi : i ∈ I)
    (hx : -d ≤ 2 * x i ∧ 2 * x i < d) (b : ℤ) :
    mult I * |x i| ≤ ∑ S ∈ I.powerset, (b + ∑ j ∈ S, x j) % d := by
  apply pairs hi
  intro S hS
  rw [sum_insert (notMem_mono hS (notMem_erase i I)), add_left_comm b (x i)]
  exact pair_cost hd _ _ hx

lemma cost_bound_zero (hd : 0 < d) (hi : i ∈ I)
    (hx : -d ≤ 2 * x i ∧ 2 * x i < d) :
    mult I * |x i| ≤ total I d x := by
  simpa [total, cost] using cost_bound hd hi hx 0

lemma identity (hI : I.Nonempty) (d : ℤ) (x : ι → ℤ) :
    total I d x + d * (∑ S ∈ I.powerset, (∑ i ∈ S, x i) / d) =
      vertex I d x + d * ∑ i ∈ I, (mult I * x i) / d := by
  unfold total cost vertex
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  simp only [Int.emod_add_mul_ediv]
  exact balance hI x

end LeanProofs.OCP.ChenWangBoolean
