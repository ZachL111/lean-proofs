import LeanProofs.Standalone.NonuniformCrootSisask.DyadicLevels
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Theorem 2 of nonuniform-croot-sisask: universal dyadic level-set transfer

Proof of `Theorem_2` along the paper (source lines 418-475): near-diagonal pairs of levels by Cauchy-Schwarz for
the PSD form, far pairs by `‖h_j‖₁ ‖Q * h_ℓ‖_∞`, bandwidth `K = ⌈log₂(1/r_max)⌉`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

section Pairs

variable {Q : G → ℝ} (h : G → ℝ) {M : ℝ}

/-- Near-diagonal pairs: `⟨h_j, Q * h_ℓ⟩ ≤ 4 r w_j w_ℓ ≤ 2 r (w_j² + w_ℓ²)`. -/
lemma pair_near (hQp : IsProbDist Q) (hQ : IsSymmPSD Q) (hM : 0 < M) (hh : ∀ x, 0 ≤ h x)
    (hhM : ∀ y, h y ≤ M) {A : Finset G} (hA : ∀ x, x ∉ A → h x = 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ S, S ⊆ A → S.Nonempty → runif Q S ≤ r) (j l : ℕ) :
    bil Q (piece h M hM j) (piece h M hM l) ≤ 2 * r * (w2 h M hM j + w2 h M hM l) := by
  set a := M / 2 ^ j
  set b := M / 2 ^ l
  set Sj := levelSet h M hM j
  set Sl := levelSet h M hM l
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have h1 : bil Q (piece h M hM j) (piece h M hM l) ≤ a * b * bil Q (ind Sj) (ind Sl) := by
    rw [← bil_smul]
    exact bil_mono hQp.1 (piece_nonneg h M hM hh j) (piece_nonneg h M hM hh l)
      (piece_le h M hM hhM j) (piece_le h M hM hhM l)
  have hX0 : 0 ≤ a * b * bil Q (ind Sj) (ind Sl) :=
    mul_nonneg (mul_nonneg ha hb) (bil_nonneg_of_nonneg hQp.1 (ind_nonneg _) (ind_nonneg _))
  have hcs := bil_sq_le hQ (ind Sj) (ind Sl)
  have hj := bil_ind_self_le hr (levelSet_subset h M hM hA j)
  have hl := bil_ind_self_le hr (levelSet_subset h M hM hA l)
  have hcj := card_levelSet_le h M hM j
  have hcl := card_levelSet_le h M hM l
  have hwj := w2_nonneg h M hM j
  have hwl := w2_nonneg h M hM l
  have hbj : 0 ≤ bil Q (ind Sj) (ind Sj) := bil_nonneg_of_nonneg hQp.1 (ind_nonneg _) (ind_nonneg _)
  have hbl : 0 ≤ bil Q (ind Sl) (ind Sl) := bil_nonneg_of_nonneg hQp.1 (ind_nonneg _) (ind_nonneg _)
  have hcard_j : (0 : ℝ) ≤ Sj.card := Nat.cast_nonneg _
  have hcard_l : (0 : ℝ) ≤ Sl.card := Nat.cast_nonneg _
  -- (a b ⟨1,1⟩)² ≤ a² b² |Sj| r |Sl| r ≤ (4 w_j)(4 w_l) r² ≤ (2 r (w_j + w_l))²
  have hsq : (a * b * bil Q (ind Sj) (ind Sl)) ^ 2 ≤ (2 * r * (w2 h M hM j + w2 h M hM l)) ^ 2 := by
    have s1 : (a * b * bil Q (ind Sj) (ind Sl)) ^ 2 ≤
        (a ^ 2 * Sj.card * r) * (b ^ 2 * Sl.card * r) := by
      have e : (a * b * bil Q (ind Sj) (ind Sl)) ^ 2 = a ^ 2 * b ^ 2 * bil Q (ind Sj) (ind Sl) ^ 2 := by ring
      rw [e]
      have t1 : bil Q (ind Sj) (ind Sl) ^ 2 ≤ (Sj.card * r) * (Sl.card * r) :=
        hcs.trans (mul_le_mul hj hl hbl (by positivity))
      have := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ a ^ 2 * b ^ 2)
      nlinarith
    have s2 : (a ^ 2 * Sj.card * r) * (b ^ 2 * Sl.card * r) ≤ (4 * w2 h M hM j * r) * (4 * w2 h M hM l * r) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hcj hr0
      · exact mul_le_mul_of_nonneg_right hcl hr0
      · positivity
      · positivity
    have s3 : (4 * w2 h M hM j * r) * (4 * w2 h M hM l * r) ≤ (2 * r * (w2 h M hM j + w2 h M hM l)) ^ 2 := by
      nlinarith [sq_nonneg (w2 h M hM j - w2 h M hM l), sq_nonneg r]
    linarith
  have hfin : a * b * bil Q (ind Sj) (ind Sl) ≤ 2 * r * (w2 h M hM j + w2 h M hM l) :=
    (sq_le_sq₀ hX0 (by positivity)).1 hsq
  linarith

/-- Far pairs: for `j ≤ ℓ`, `⟨h_j, Q * h_ℓ⟩ ≤ ‖h_j‖₁ 2^{-ℓ} M ≤ 2 · 2^{j-ℓ} w_j²`. -/
lemma pair_far (hQp : IsProbDist Q) (hM : 0 < M) (hh : ∀ x, 0 ≤ h x) (hhM : ∀ y, h y ≤ M) {j l : ℕ}
    (hjl : j ≤ l) :
    bil Q (piece h M hM j) (piece h M hM l) ≤ 2 * (1 / 2) ^ (l - j) * w2 h M hM j := by
  have hconv : ∀ x, conv Q (piece h M hM l) x ≤ M / 2 ^ l :=
    conv_le_of_le hQp (piece_le' h M hM hhM l)
  calc bil Q (piece h M hM j) (piece h M hM l) ≤ ∑ x, piece h M hM j x * (M / 2 ^ l) := by
        unfold bil
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hconv x) (piece_nonneg h M hM hh j x)
    _ = (M / 2 ^ l) * ∑ x, piece h M hM j x := by rw [← sum_mul, mul_comm]
    _ ≤ (M / 2 ^ l) * (2 ^ (j + 1) / M * w2 h M hM j) :=
        mul_le_mul_of_nonneg_left (sum_piece_le h M hM j) (by positivity)
    _ = 2 * (1 / 2) ^ (l - j) * w2 h M hM j := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjl
        rw [Nat.add_sub_cancel_left, pow_add, pow_succ, one_div_pow]
        field_simp

end Pairs

/-- The geometric tail `∑_{ℓ ∈ J, ℓ ≥ j + K + 1} 2^{j-ℓ} ≤ 2^{-K}`. -/
lemma geom_tail (J : Finset ℕ) (j K : ℕ) :
    ∑ l ∈ J, (if j + K + 1 ≤ l then (1 / 2 : ℝ) ^ (l - j) else 0) ≤ (1 / 2) ^ K := by
  classical
  set L := J.sup id + 1
  have hJ : J ⊆ range L := fun l hl => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hl))
  calc ∑ l ∈ J, (if j + K + 1 ≤ l then (1 / 2 : ℝ) ^ (l - j) else 0)
      ≤ ∑ l ∈ range L, (if j + K + 1 ≤ l then (1 / 2 : ℝ) ^ (l - j) else 0) :=
        sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => by split_ifs <;> positivity)
    _ = ∑ l ∈ Ico (j + K + 1) L, (1 / 2 : ℝ) ^ (l - j) := by
        rw [← sum_filter]
        congr 1
        ext l; simp only [mem_filter, mem_range, mem_Ico]; omega
    _ = ∑ i ∈ range (L - (j + K + 1)), (1 / 2 : ℝ) ^ (j + K + 1 + i - j) := sum_Ico_eq_sum_range _ _ _
    _ = (1 / 2) ^ (K + 1) * ∑ i ∈ range (L - (j + K + 1)), (1 / 2 : ℝ) ^ i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [show j + K + 1 + i - j = (K + 1) + i by omega, pow_add]
    _ ≤ (1 / 2) ^ (K + 1) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = (1 / 2) ^ K := by rw [pow_succ]; ring

/-- The near-band count: at most `2K + 1` levels `ℓ` have `|j - ℓ| ≤ K`. -/
lemma card_band_le (J : Finset ℕ) (j K : ℕ) :
    ((J.filter (fun l => l ≤ j + K ∧ j ≤ l + K)).card : ℝ) ≤ 2 * K + 1 := by
  have hsub : J.filter (fun l => l ≤ j + K ∧ j ≤ l + K) ⊆ Icc (j - K) (j + K) := by
    intro l hl
    simp only [mem_filter] at hl
    simp only [mem_Icc]; omega
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  have h2 : j + K + 1 - (j - K) ≤ 2 * K + 1 := by omega
  exact_mod_cast this.trans h2

/-- The main estimate `r_Q ≤ (8K + 8) r` for any bandwidth `K` with `2^{-K} ≤ r`. -/
theorem dyadic_main {Q : G → ℝ} (hQp : IsProbDist Q) (hQ : IsSymmPSD Q) {A : Finset G} {r : ℝ}
    (hr0 : 0 < r) (hr : ∀ S, S ⊆ A → S.Nonempty → runif Q S ≤ r) (K : ℕ) (hK : (1 / 2 : ℝ) ^ K ≤ r)
    (h : G → ℝ) (hh : ∀ x, 0 ≤ h x) (hA : ∀ x, x ∉ A → h x = 0) (hh1 : ∑ x, h x ^ 2 = 1) :
    corr Q h ≤ (8 * K + 8) * r := by
  classical
  -- the maximum `M`
  set M := univ.sup' univ_nonempty h with hMdef
  have hhM : ∀ y, h y ≤ M := fun y => le_sup' h (mem_univ y)
  have hM : 0 < M := by
    by_contra hneg
    rw [not_lt] at hneg
    have : ∀ x, h x = 0 := fun x => le_antisymm ((hhM x).trans hneg) (hh x)
    simp [this] at hh1
  set J := levels h M hM
  set P := piece h M hM
  set w := w2 h M hM
  have hdec : h = fun x => ∑ j ∈ J, P j x := funext fun x => (sum_piece h M hM hh x).symm
  have hsplit : corr Q h = ∑ j ∈ J, ∑ l ∈ J, bil Q (P j) (P l) := by
    rw [corr_eq_bil]
    conv_lhs => rw [hdec]
    rw [bil_sum_left]
    exact sum_congr rfl fun j _ => bil_sum_right Q J (P j) P
  have hw1 : ∑ j ∈ J, w j = 1 := sum_w2 h M hM hh hh1
  have hw0 : ∀ j, 0 ≤ w j := w2_nonneg h M hM
  -- pointwise three-way bound
  set Nb : ℕ → ℕ → ℝ := fun j l => if l ≤ j + K ∧ j ≤ l + K then 2 * r * (w j + w l) else 0
  set Rb : ℕ → ℕ → ℝ := fun j l => if j + K + 1 ≤ l then 2 * ((1 / 2) ^ (l - j) * w j) else 0
  have hpair : ∀ j l, bil Q (P j) (P l) ≤ Nb j l + Rb j l + Rb l j := by
    intro j l
    have hN0 : 0 ≤ Nb j l := by
      simp only [Nb]; split_ifs <;> [exact mul_nonneg (by positivity) (add_nonneg (hw0 _) (hw0 _)); rfl]
    have hR0 : ∀ a b, 0 ≤ Rb a b := fun a b => by
      simp only [Rb]; split_ifs <;> [exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hw0 _)); rfl]
    by_cases hn : l ≤ j + K ∧ j ≤ l + K
    · have := pair_near h hQp hQ hM hh hhM hA hr0.le hr j l
      have e : Nb j l = 2 * r * (w j + w l) := by simp only [Nb]; rw [if_pos hn]
      linarith [hR0 j l, hR0 l j]
    · by_cases hjl : j + K + 1 ≤ l
      · have := pair_far h hQp hM hh hhM (show j ≤ l by omega)
        have e : Rb j l = 2 * ((1 / 2) ^ (l - j) * w j) := by simp only [Rb]; rw [if_pos hjl]
        have e' : 2 * (1 / 2 : ℝ) ^ (l - j) * w j = 2 * ((1 / 2) ^ (l - j) * w j) := by ring
        linarith [hR0 l j]
      · have hlj : l + K + 1 ≤ j := by omega
        have := pair_far h hQp hM hh hhM (show l ≤ j by omega)
        rw [bil_comm hQ.1] at this
        have e : Rb l j = 2 * ((1 / 2) ^ (j - l) * w l) := by simp only [Rb]; rw [if_pos hlj]
        have e' : 2 * (1 / 2 : ℝ) ^ (j - l) * w l = 2 * ((1 / 2) ^ (j - l) * w l) := by ring
        linarith [hR0 j l]
  -- sums of the three parts
  have hsumN : ∑ j ∈ J, ∑ l ∈ J, Nb j l ≤ (8 * K + 4) * r := by
    have e : ∀ j l, Nb j l = (if l ≤ j + K ∧ j ≤ l + K then 2 * r * w j else 0) +
        (if l ≤ j + K ∧ j ≤ l + K then 2 * r * w l else 0) := by
      intro j l; simp only [Nb]; split_ifs <;> ring
    simp_rw [e, sum_add_distrib]
    have hsym : ∑ j ∈ J, ∑ l ∈ J, (if l ≤ j + K ∧ j ≤ l + K then 2 * r * w l else 0) =
        ∑ j ∈ J, ∑ l ∈ J, (if l ≤ j + K ∧ j ≤ l + K then 2 * r * w j else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by
        congr 1; exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hsym]
    have hone : ∑ j ∈ J, ∑ l ∈ J, (if l ≤ j + K ∧ j ≤ l + K then 2 * r * w j else 0) ≤
        (2 * K + 1) * (2 * r) := by
      calc ∑ j ∈ J, ∑ l ∈ J, (if l ≤ j + K ∧ j ≤ l + K then 2 * r * w j else 0)
          = ∑ j ∈ J, ((J.filter (fun l => l ≤ j + K ∧ j ≤ l + K)).card : ℝ) * (2 * r * w j) := by
            refine sum_congr rfl fun j _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ J, (2 * K + 1) * (2 * r * w j) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (card_band_le J j K)
              (mul_nonneg (by positivity) (hw0 j))
        _ = (2 * K + 1) * (2 * r) := by
            rw [← mul_sum, ← mul_sum, hw1]; ring
    linarith
  have hsumR : ∑ j ∈ J, ∑ l ∈ J, Rb j l ≤ 2 * r := by
    calc ∑ j ∈ J, ∑ l ∈ J, Rb j l
        = ∑ j ∈ J, 2 * w j * ∑ l ∈ J, (if j + K + 1 ≤ l then (1 / 2 : ℝ) ^ (l - j) else 0) := by
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun l _ => ?_
          simp only [Rb]; split_ifs <;> ring
      _ ≤ ∑ j ∈ J, 2 * w j * (1 / 2) ^ K :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (geom_tail J j K)
            (mul_nonneg (by norm_num) (hw0 j))
      _ = 2 * (1 / 2) ^ K := by rw [← sum_mul, ← mul_sum, hw1]; ring
      _ ≤ 2 * r := by linarith
  have hsumR' : ∑ j ∈ J, ∑ l ∈ J, Rb l j ≤ 2 * r := by rw [sum_comm]; exact hsumR
  calc corr Q h = ∑ j ∈ J, ∑ l ∈ J, bil Q (P j) (P l) := hsplit
    _ ≤ ∑ j ∈ J, ∑ l ∈ J, (Nb j l + Rb j l + Rb l j) :=
        sum_le_sum fun j _ => sum_le_sum fun l _ => hpair j l
    _ = ∑ j ∈ J, ∑ l ∈ J, Nb j l + ∑ j ∈ J, ∑ l ∈ J, Rb j l + ∑ j ∈ J, ∑ l ∈ J, Rb l j := by
        simp only [sum_add_distrib]
    _ ≤ (8 * K + 4) * r + 2 * r + 2 * r := by linarith
    _ = (8 * K + 8) * r := by ring

/-- **Theorem 2** of nonuniform-croot-sisask. -/
theorem theorem_2 : Theorem_2 := by
  intro G _ _ Q hQp hQ A hA
  set r := rmax A Q
  have hr0 : 0 < r := rmax_pos hQp hQ hA
  have hr1 : r ≤ 1 := rmax_le_one hQp hA
  refine ⟨⟨hr0, hr1⟩, ?_⟩
  intro h hh hhA hh1
  have hlog0 : 0 ≤ Real.logb 2 (1 / r) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hr0]; linarith)
  set K := ⌈Real.logb 2 (1 / r)⌉₊
  have hKcast : ((⌈Real.logb 2 (1 / r)⌉ : ℤ) : ℝ) = (K : ℝ) := (natCast_ceil_eq_intCast_ceil hlog0).symm
  rw [hKcast]
  have hK : (1 / 2 : ℝ) ^ K ≤ r := by
    have h1 : Real.logb 2 (1 / r) ≤ K := Nat.le_ceil _
    have h2 : (1 / r) ≤ (2 : ℝ) ^ K := by
      rw [← Real.rpow_natCast]
      calc 1 / r = (2 : ℝ) ^ Real.logb 2 (1 / r) := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hr0] at h2
    linarith
  refine ⟨dyadic_main hQp hQ hr0 (fun S hSA hS => runif_le_rmax A Q hSA hS) K hK h hh hhA hh1, ?_⟩
  -- (8K + 8) r ≤ 16 r log₂(2/r)
  have hKlt : (K : ℝ) < Real.logb 2 (1 / r) + 1 := Nat.ceil_lt_add_one hlog0
  have hlog2 : Real.logb 2 (2 / r) = 1 + Real.logb 2 (1 / r) := by
    rw [show (2 : ℝ) / r = 2 * (1 / r) by ring, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)]
  rw [hlog2]
  nlinarith

end LeanProofs.Standalone.NonuniformCrootSisask
