import LeanProofs.E142.ReplicaPermutation.Objects3

/-!
# Sanity lemmas for `Objects3.lean`

* `isLaw_pushLaw`: the push-forward of a law is a law.
* `card_intBoxIndex`, `isLaw_liftLaw`, `liftLaw_neg`, `isSymmLaw_lift`: the lifted uniform law is a symmetric
  law (so "full symmetric interval lift" is a symmetric noise, as the paper uses it).

Further sanity lemmas (`rho`, `bInfo`, `Fw`, boxes) are in `Sanity3b.lean`.
-/

open Finset Filter
open scoped BigOperators Topology Pointwise

namespace LeanProofs.E142.ReplicaPermutation
open LeanProofs.Entropy

section
variable {E Γ : Type*} [Fintype E] [AddCommGroup Γ] [Fintype Γ]

omit [AddCommGroup Γ] in
lemma isLaw_pushLaw (γ : E → Γ) {p : E → ℝ} (hp : IsLaw p) : IsLaw (pushLaw γ p) := by
  classical
  refine ⟨fun a => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hp.1 x; exact le_rfl], ?_⟩
  unfold pushLaw
  rw [Finset.sum_comm]
  simp [hp.2]

lemma card_intBoxIndex {n : ℕ} (b : Fin n → ℕ) :
    ((Fintype.piFinset fun i => Finset.Icc (-(b i : ℤ)) (b i)).card : ℝ) = ∏ i, (2 * (b i : ℝ) + 1) := by
  rw [Fintype.card_piFinset]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.card_Icc]
  have h : ((b i : ℤ) + 1 - -(b i : ℤ)).toNat = 2 * b i + 1 := by omega
  rw [h]; push_cast; ring

lemma isLaw_liftLaw {n : ℕ} (axis : Fin n → Γ) (b : Fin n → ℕ) : IsLaw (liftLaw axis b) := by
  classical
  have hpos : (0 : ℝ) < ∏ i, (2 * (b i : ℝ) + 1) := Finset.prod_pos fun i _ => by positivity
  refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
  unfold liftLaw
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := fun k : Fin n → ℤ => ∑ i, k i • axis i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), card_intBoxIndex]
  exact div_self hpos.ne'

omit [Fintype Γ] in
lemma liftLaw_neg {n : ℕ} (axis : Fin n → Γ) (b : Fin n → ℕ) (a : Γ) :
    liftLaw axis b (-a) = liftLaw axis b a := by
  classical
  unfold liftLaw
  congr 2
  refine Finset.card_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hk ⊢
    refine ⟨fun i => ⟨by have := (hk.1 i).2; simp only [Pi.neg_apply]; omega,
      by have := (hk.1 i).1; simp only [Pi.neg_apply]; omega⟩, ?_⟩
    have : ∑ i, (-k) i • axis i = -∑ i, k i • axis i := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
    rw [this, hk.2, neg_neg]
  · intro k hk
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hk ⊢
    refine ⟨fun i => ⟨by have := (hk.1 i).2; simp only [Pi.neg_apply]; omega,
      by have := (hk.1 i).1; simp only [Pi.neg_apply]; omega⟩, ?_⟩
    have : ∑ i, (-k) i • axis i = -∑ i, k i • axis i := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
    rw [this, hk.2]
  · intro k _; simp
  · intro k _; simp

lemma isSymmLaw_lift (𝒜 : Axes Γ) (w : ℝ) : IsSymmLaw (𝒜.lift w) :=
  ⟨isLaw_liftLaw _ _, liftLaw_neg _ _⟩

end
end LeanProofs.E142.ReplicaPermutation
