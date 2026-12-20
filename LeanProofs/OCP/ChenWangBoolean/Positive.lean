import LeanProofs.OCP.ChenWangBoolean.Residue

/-! Copied from open-conjectures-public problems/chen-wang-boolean/lean/Boolean/Positive.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! A lower bound from the singletons and pairs rules out any large positive sum. -/

namespace LeanProofs.OCP.ChenWangBoolean
open Finset

variable {ι : Type*} [DecidableEq ι] {I A B : Finset ι} {i : ι} {x : ι → ℤ} {d : ℤ}

private lemma small_sets (A : Finset ι) (hd : 0 < d)
    (hx : ∀ i ∈ A, 0 ≤ x i ∧ 2 * x i < d) :
    (A.card : ℤ) * (∑ i ∈ A, x i) ≤ total A d x := by
  induction A using Finset.induction_on with
  | empty => simp [total, cost]
  | @insert i A hi ih =>
    have hx' := fun j hj => hx j (mem_insert_of_mem hj)
    have hi' := hx i (mem_insert_self _ _)
    have ht := ih hx'
    have hsub : A.image (fun j => ({j} : Finset ι)) ⊆ A.powerset.erase ∅ := by
      intro S hS
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hS
      simp [hj]
    have h₁ : (∑ j ∈ A, (x i + x j)) ≤
        ∑ S ∈ A.powerset.erase ∅, cost d x (insert i S) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
        (f := fun S => cost d x (insert i S)) (fun _ _ _ => Int.emod_nonneg _ hd.ne'))
      rw [sum_image (by intro j _ k _ e; simpa using e)]
      apply sum_le_sum
      intro j hj
      have hne : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
      have hj' := hx' j hj
      unfold cost
      rw [sum_insert (by simpa using hne : i ∉ ({j} : Finset ι)), sum_singleton]
      exact (Int.emod_eq_of_lt (by omega) (by omega)).ge
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h₁
    unfold total at ht ⊢
    rw [sum_powerset_insert hi, card_insert_of_notMem hi, sum_insert hi,
        ← add_sum_erase _ (fun S => cost d x (insert i S)) (show ∅ ∈ A.powerset by simp)]
    have hi₀ : cost d x (insert i ∅) = x i := by
      simpa [cost] using Int.emod_eq_of_lt hi'.1 (by omega : x i < d)
    rw [hi₀, Nat.cast_add, Nat.cast_one]
    linarith

lemma positive_sum_lt (hd : 0 < d) (hx : ∀ i ∈ I, -d ≤ 2 * x i ∧ 2 * x i < d)
    (ht : total I d x < I.card * d) (hA : A ⊆ I) (hpos : ∀ j ∈ A, 0 ≤ x j) :
    ∑ j ∈ A, x j < d := by
  by_contra! H
  have hn : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at H
    omega
  obtain ⟨i, hi, hmax⟩ := exists_max_image A x hn
  have hm := sum_le_card_nsmul A x (x i) hmax
  rw [nsmul_eq_mul] at hm
  have hd' : d ≤ mult A * |x i| := by
    rw [abs_of_nonneg (hpos i hi)]
    exact H.trans (hm.trans (mul_le_mul_of_nonneg_right (card_le_mult A) (hpos i hi)))
  have hb : (A.card : ℤ) * d ≤ total A d x :=
    (mul_le_mul_of_nonneg_left H (by positivity : (0 : ℤ) ≤ A.card)).trans
      (small_sets A hd fun j hj => ⟨hpos j hj, (hx j (hA hj)).2⟩)
  have hj : ∀ j ∈ I \ A, d ≤ ∑ S ∈ A.powerset, cost d x (insert j S) := by
    intro j hj
    refine hd'.trans ((cost_bound hd hi (hx i (hA hi)) (x j)).trans ?_)
    apply sum_le_sum
    intro S hS
    unfold cost
    rw [sum_insert (notMem_mono (mem_powerset.mp hS) (mem_sdiff.mp hj).2)]
  have he := sum_le_sum hj
  rw [sum_const, nsmul_eq_mul] at he
  have hl := layers (A := A) (B := I \ A) disjoint_sdiff_self_right
    (cost d x) (fun _ _ => Int.emod_nonneg _ hd.ne')
  rw [union_sdiff_of_subset hA] at hl
  have hc : (↑(I \ A).card : ℤ) = I.card - (A.card : ℤ) := by
    rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA)]
  rw [hc] at he
  unfold total at hb ht
  linarith

lemma all_sums_lt (hd : 0 < d) (hx : ∀ i ∈ I, -d ≤ 2 * x i ∧ 2 * x i < d)
    (ht : total I d x < I.card * d) : ∀ S ⊆ I, ∑ i ∈ S, x i < d := by
  intro S hS
  let A := S.filter fun i => 0 ≤ x i
  have hA : A ⊆ S := filter_subset _ _
  have hk := positive_sum_lt hd hx ht (hA.trans hS) (fun _ h => (mem_filter.mp h).2)
  rw [← union_sdiff_of_subset hA, sum_union disjoint_sdiff_self_right]
  have hn : ∑ i ∈ S \ A, x i ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have ⟨h₁, h₂⟩ := mem_sdiff.mp hi
    exact le_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁, h⟩))
  omega

end LeanProofs.OCP.ChenWangBoolean
