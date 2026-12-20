import LeanProofs.Standalone.NonuniformCrootSisask.PSDPos

/-!
# Facts about `r^unif` and `r_max^unif` (source lines 196-212, 402-416)

`⟨1_S, Q * 1_S⟩ = |S| r^unif(S)`, `Q(0) ≤ r^unif(S) ≤ 1`, and `r_max^unif(A, Q)` is attained.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma hunit_eq (S : Finset G) : hunit S = fun x => (Real.sqrt S.card)⁻¹ * ind S x := by
  classical
  ext x; unfold hunit ind; split_ifs <;> simp

lemma ind_nonneg (S : Finset G) (x : G) : 0 ≤ ind S x := by
  classical
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (S : Finset G) (x : G) : ind S x ≤ 1 := by
  classical
  unfold ind; split_ifs <;> norm_num

lemma bil_ind_self (Q : G → ℝ) (S : Finset G) :
    bil Q (ind S) (ind S) = (S.card : ℝ) * runif Q S := by
  classical
  unfold runif
  rw [corr_eq_bil, hunit_eq, bil_smul]
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have : ind (∅ : Finset G) = fun _ => 0 := by ext x; simp [ind]
    rw [this]; simp [bil]
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hs : Real.sqrt S.card * Real.sqrt S.card = S.card := Real.mul_self_sqrt hc.le
    have hs0 : Real.sqrt S.card ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    field_simp
    rw [Real.sq_sqrt hc.le]

lemma sum_hunit_sq {S : Finset G} (hS : S.Nonempty) : ∑ x, hunit S x ^ 2 = 1 := by
  classical
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold hunit
  have : ∀ x, (if x ∈ S then (Real.sqrt S.card)⁻¹ else 0) ^ 2 =
      if x ∈ S then (Real.sqrt S.card)⁻¹ ^ 2 else 0 := fun x => by split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne']

lemma runif_le_one {Q : G → ℝ} (hQ : IsProbDist Q) {S : Finset G} (hS : S.Nonempty) : runif Q S ≤ 1 := by
  unfold runif
  rw [corr_eq_bil]
  exact (bil_self_le hQ _).trans (sum_hunit_sq hS).le

lemma Q_zero_le_runif {Q : G → ℝ} (hQ : IsProbDist Q) {S : Finset G} (hS : S.Nonempty) :
    Q 0 ≤ runif Q S := by
  classical
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : (S.card : ℝ) * Q 0 ≤ bil Q (ind S) (ind S) := by
    rw [bil_eq]
    calc (S.card : ℝ) * Q 0 = ∑ x, ind S x * ind S x * Q (x - x) := by
          have : ∀ x, ind S x * ind S x * Q (x - x) = if x ∈ S then Q 0 else 0 := by
            intro x; unfold ind; split_ifs <;> simp
          simp_rw [this]
          rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ x, ∑ z, ind S x * ind S z * Q (x - z) := by
          refine sum_le_sum fun x _ => ?_
          exact single_le_sum (f := fun z => ind S x * ind S z * Q (x - z))
            (fun z _ => mul_nonneg (mul_nonneg (ind_nonneg S x) (ind_nonneg S z)) (hQ.1 _)) (mem_univ x)
  rw [bil_ind_self] at h1
  exact le_of_mul_le_mul_left h1 hc

lemma bil_ind_self_le {Q : G → ℝ} {A : Finset G} {r : ℝ}
    (hr : ∀ S, S ⊆ A → S.Nonempty → runif Q S ≤ r) {S : Finset G} (hSA : S ⊆ A) :
    bil Q (ind S) (ind S) ≤ (S.card : ℝ) * r := by
  rw [bil_ind_self]
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simp
  · exact mul_le_mul_of_nonneg_left (hr S hSA hS) (Nat.cast_nonneg _)

lemma rmax_set_finite (A : Finset G) (Q : G → ℝ) :
    ((fun S => runif Q S) '' {S : Finset G | S ⊆ A ∧ S.Nonempty}).Finite := by
  refine Set.Finite.image _ ((A.powerset.finite_toSet).subset ?_)
  intro S hS
  simpa using hS.1

lemma runif_le_rmax (A : Finset G) (Q : G → ℝ) {S : Finset G} (hSA : S ⊆ A) (hS : S.Nonempty) :
    runif Q S ≤ rmax A Q :=
  le_csSup (rmax_set_finite A Q).bddAbove ⟨S, ⟨hSA, hS⟩, rfl⟩

lemma rmax_mem {A : Finset G} (Q : G → ℝ) (hA : A.Nonempty) :
    ∃ S, S ⊆ A ∧ S.Nonempty ∧ runif Q S = rmax A Q := by
  have hne : ((fun S => runif Q S) '' {S : Finset G | S ⊆ A ∧ S.Nonempty}).Nonempty :=
    ⟨_, ⟨A, ⟨subset_refl _, hA⟩, rfl⟩⟩
  obtain ⟨S, ⟨hSA, hS⟩, hSr⟩ := hne.csSup_mem (rmax_set_finite A Q)
  exact ⟨S, hSA, hS, hSr⟩

lemma rmax_pos {Q : G → ℝ} (hQp : IsProbDist Q) (hQ : IsSymmPSD Q) {A : Finset G} (hA : A.Nonempty) :
    0 < rmax A Q := by
  obtain ⟨S, -, hS, hSr⟩ := rmax_mem Q hA
  rw [← hSr]
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (one_div_card_le_Q_zero hQp hQ))
    (Q_zero_le_runif hQp hS)

lemma rmax_le_one {Q : G → ℝ} (hQp : IsProbDist Q) {A : Finset G} (hA : A.Nonempty) : rmax A Q ≤ 1 := by
  obtain ⟨S, -, hS, hSr⟩ := rmax_mem Q hA
  rw [← hSr]
  exact runif_le_one hQp hS

end LeanProofs.Standalone.NonuniformCrootSisask
