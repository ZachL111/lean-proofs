import LeanProofs.OCP.ChenWangBoolean.Residue
import LeanProofs.OCP.ChenWangBoolean.Count

/-! Copied from open-conjectures-public problems/chen-wang-boolean/lean/Boolean/Negative.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Negative subsets, with and without one extra nonnegative coordinate. -/

namespace LeanProofs.OCP.ChenWangBoolean
open Finset

variable {ι : Type*} {I A B : Finset ι} {i : ι} {x : ι → ℤ} {d : ℤ}

def loss (d : ℤ) (x : ι → ℤ) (S : Finset ι) := -((∑ i ∈ S, x i) / d)

lemma loss_nonneg (hd : 0 < d) (h : ∑ i ∈ A, x i < d) : 0 ≤ loss d x A := by
  have h' : (∑ i ∈ A, x i) / d < 1 := (Int.ediv_lt_iff_lt_mul hd).mpr (by simpa using h)
  unfold loss
  omega

lemma loss_one (hd : 0 < d) (h : ∑ i ∈ A, x i < 0) : 1 ≤ loss d x A := by
  have h' : (∑ i ∈ A, x i) / d < 0 := (Int.ediv_lt_iff_lt_mul hd).mpr (by simpa using h)
  unfold loss
  omega

variable [DecidableEq ι]

lemma internal (hd : 0 < d) (ha : ∀ j ∈ A, x j < 0) (hn : A.Nonempty) :
    (A.card : ℤ) * (A.card - 1 : ℤ) + 1 ≤ ∑ S ∈ A.powerset, loss d x S := by
  have hem : ∅ ∈ A.powerset := by simp
  rw [← add_sum_erase A.powerset (loss d x) hem]
  have h₀ : loss d x ∅ = 0 := by simp [loss]
  rw [h₀, zero_add]
  have h₁ : ∑ _S ∈ A.powerset.erase ∅, (1 : ℤ) ≤ ∑ S ∈ A.powerset.erase ∅, loss d x S := by
    apply sum_le_sum
    intro S hS
    obtain ⟨hne, hmem⟩ := mem_erase.mp hS
    apply loss_one hd
    apply sum_neg (fun j hj => ha j (mem_powerset.mp hmem hj))
    exact nonempty_iff_ne_empty.mpr hne
  rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hem,
    Nat.cast_sub (card_pos.mpr ⟨∅, hem⟩), card_powerset] at h₁
  push_cast at h₁
  exact (subset_count _ (card_pos.mpr hn)).trans h₁

lemma external (hd : 0 < d) (hA : A ⊆ I) (ha : ∀ j ∈ A, x j < 0)
    (hl : ∀ S ⊆ I, 0 ≤ loss d x S) (hi : i ∈ A)
    {j : ι} (hj : j ∈ I \ A) (hxj : 0 ≤ x j) :
    min (-((mult I * x i) / d) - 1) (A.card : ℤ) ≤
      (mult I * x j) / d + ∑ S ∈ A.powerset, loss d x (insert j S) := by
  have hm := mult_pos I
  have h₀ : 0 ≤ (mult I * x j) / d := by
    exact Int.ediv_nonneg (mul_nonneg hm.le hxj) hd.le
  have hk : ∀ S ⊆ A, 0 ≤ loss d x (insert j S) :=
    fun S hS => hl _ (insert_subset (mem_sdiff.mp hj).1 (hS.trans hA))
  by_cases he : -((mult I * x i) / d) - 1 ≤ (mult I * x j) / d
  · have := sum_nonneg (s := A.powerset) (f := fun S => loss d x (insert j S))
      (fun S hS => hk S (mem_powerset.mp hS))
    omega
  have hneg : x j + x i < 0 := by
    have hi' := (Int.ediv_lt_iff_lt_mul hd).mp
      (show (mult I * x i) / d < -((mult I * x j) / d) - 1 by omega)
    have hj' := (Int.ediv_lt_iff_lt_mul hd).mp
      (show (mult I * x j) / d < (mult I * x j) / d + 1 by omega)
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [hi', hj']
  have hm' : mult A * 1 ≤ ∑ S ∈ A.powerset, loss d x (insert j S) := by
    apply pairs hi
    intro S hS
    have hs := hS.trans (erase_subset i A)
    have ht := hk S hs
    have hu : 1 ≤ loss d x (insert j (insert i S)) := by
      apply loss_one hd
      rw [sum_insert (notMem_mono (insert_subset hi hs) (mem_sdiff.mp hj).2),
        sum_insert (notMem_mono hS (notMem_erase i A))]
      have := sum_nonpos (s := S) (f := x) (fun k hk => (ha k (hs hk)).le)
      omega
    omega
  have := card_le_mult A
  omega

lemma signed_bound (hd : 0 < d) (hx : ∀ i ∈ I, -d ≤ 2 * x i ∧ 2 * x i < d)
    (ht : total I d x < (I.card - 1 : ℤ) * d) (hl : ∀ S ⊆ I, 0 ≤ loss d x S) :
    0 ≤ (∑ j ∈ I, (mult I * x j) / d) + ∑ S ∈ I.powerset, loss d x S := by
  let A := I.filter fun i => x i < 0
  let B := I \ A
  let v := fun j => mult I * x j / d
  have hA : A ⊆ I := filter_subset _ _
  have ha : ∀ i ∈ A, x i < 0 := fun _ h => (mem_filter.mp h).2
  have hb : ∀ j ∈ B, 0 ≤ x j := by
    intro j hj
    have ⟨hj₀, hj₁⟩ := mem_sdiff.mp hj
    exact le_of_not_gt (fun h => hj₁ (mem_filter.mpr ⟨hj₀, h⟩))
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hu : A ∪ B = I := union_sdiff_of_subset hA
  have hv : (∑ j ∈ I, v j) = (∑ i ∈ A, v i) + ∑ j ∈ B, v j := by
    rw [← sum_union hAB, hu]
  change 0 ≤ (∑ j ∈ I, v j) + _
  rw [hv]
  by_cases hn : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, zero_add]
    apply add_nonneg
    · exact sum_nonneg fun j hj => Int.ediv_nonneg
        (mul_nonneg (mult_pos I).le (hb j hj)) hd.le
    · exact sum_nonneg fun S hS => hl S (mem_powerset.mp hS)
  obtain ⟨i, hi, hmin⟩ := exists_min_image A v hn
  have hm := mult_pos I
  have hi₀ := ha i hi
  have hi₁ : 1 ≤ -(v i) := by
    have h : v i < 0 := (Int.ediv_lt_iff_lt_mul hd).mpr
      (by simpa using mul_neg_of_pos_of_neg hm hi₀)
    omega
  have hi₂ : -(v i) ≤ (A.card : ℤ) + B.card - 1 := by
    have h := (cost_bound_zero hd (hA hi) (hx i (hA hi))).trans_lt ht
    rw [abs_of_neg hi₀, mul_neg] at h
    have he : -(I.card - 1 : ℤ) ≤ v i := by
      apply (Int.le_ediv_iff_mul_le hd).mpr
      linarith
    have hc := card_union_of_disjoint hAB
    rw [hu] at hc
    omega
  have hnum := enough (m := (A.card : ℤ)) (p := (B.card : ℤ)) (H := -(v i))
    (by exact_mod_cast card_pos.mpr hn) hi₁ hi₂
  have hb₁ := internal hd ha hn
  have hb₂ := layers hAB (loss d x) (by rw [hu]; exact hl)
  rw [hu] at hb₂
  have hb₃ : ∀ j ∈ B, min (-(v i) - 1) (A.card : ℤ) ≤
      v j + ∑ S ∈ A.powerset, loss d x (insert j S) := by
    intro j hj
    exact external hd hA ha hl hi hj (hb j hj)
  have hb₄ := sum_le_sum hb₃
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at hb₄
  have hb₅ := sum_le_sum hmin
  rw [sum_const, nsmul_eq_mul] at hb₅
  linarith only [hnum, hb₁, hb₂, hb₄, hb₅]

end LeanProofs.OCP.ChenWangBoolean
