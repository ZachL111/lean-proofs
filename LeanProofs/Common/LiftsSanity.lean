import LeanProofs.Common.LiftsPoly

/-!
# Sanity checks for `LeanProofs/Common/Lifts.lean`

* `rkD_one_eq_r`: `r_{k,1}(H) = r_k(H)` for `k ≥ 2` (periodic-lifts line 156, "Thus r_{k,1} = r_k"), with
  `LeanProofs.r` the formal-conjectures `maxCard` on `{1, …, H}`.
* `rkD_zero`: degree-0 sequences are constant, so `r_{k,0}(H) = H`.
* `degLE_iff_exists_poly` (in `LiftsPoly.lean`): degree `≤ D` over `ℝ` = agreement with a polynomial.
* the constants `A_r`, `K(D,r)`, `M_r` at the values used in periodic-lifts (lines 377-380, 364, 374) and in
  tier-six-lifts (`K(1,10) = 65`).
-/

namespace LeanProofs

open Finset

theorem fwdDiff_iter_two_apply {G : Type*} [AddCommGroup G] (x : ℕ → G) (i : ℕ) :
    (fwdDiff 1)^[2] x i = x (i + 2) - 2 • x (i + 1) + x i := by
  rw [fwdDiff_iter_apply_eq_sum]
  simp [Finset.sum_range_succ]
  abel

/-- A length-`k` integer sequence of degree `≤ 1` is an arithmetic progression. -/
theorem degLE_one_int {k : ℕ} {a : ℕ → ℤ} (h : DegLE k 1 a) :
    ∀ i < k, a i = a 0 + i * (a 1 - a 0) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | i
    · simp
    · simp
    · have h2 := h i (by omega)
      rw [fwdDiff_iter_two_apply] at h2
      have e1 := ih (i + 1) (by omega) (by omega)
      have e0 := ih i (by omega) (by omega)
      push_cast at e1 e0 ⊢
      simp only [two_smul] at h2
      linear_combination h2 + 2 * e1 - e0

theorem degLE_one_of_ap {k : ℕ} (a d : ℤ) : DegLE k 1 (fun i => a + i * d) := by
  intro i _
  rw [fwdDiff_iter_two_apply]
  push_cast
  simp only [two_smul]
  ring

/-- For `k ≥ 2`, freeness from nonconstant degree-`≤ 1` sequences is freeness from `k`-term progressions. -/
theorem degFree_one_iff {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} :
    DegFree k 1 S ↔ S.IsAPOfLengthFree (k : ℕ) := by
  rw [isAPOfLengthFree_iff hk]
  constructor
  · intro hS a d hd hmem
    have := hS (fun i => a + i * d) hmem (by
      have := degLE_one_of_ap (k := k) (a : ℤ) (d : ℤ)
      simpa using this) 1 (by omega)
    simp at this
    exact hd (by omega)
  · intro hS b hb hdeg i hi
    have hap := degLE_one_int hdeg
    by_contra hne
    rcases lt_trichotomy (b 0) (b 1) with h01 | h01 | h01
    · apply hS (b 0) (b 1 - b 0) (by omega)
      intro j hj
      have := hap j hj
      have : b j = b 0 + j * (b 1 - b 0) := by
        have h' : (b j : ℤ) = b 0 + j * ((b 1 : ℤ) - b 0) := this
        have : ((b 1 - b 0 : ℕ) : ℤ) = (b 1 : ℤ) - b 0 := by omega
        rw [← this] at h'
        exact_mod_cast h'
      rw [← this]; exact hb j hj
    · apply hne
      have := hap i hi
      rw [h01, sub_self, mul_zero, add_zero] at this
      rw [h01]; exact_mod_cast this
    · apply hS (b (k - 1)) (b 0 - b 1) (by omega)
      intro j hj
      have e1 := hap (k - 1 - j) (by omega)
      have e2 := hap (k - 1) (by omega)
      have : b (k - 1 - j) = b (k - 1) + j * (b 0 - b 1) := by
        have hc : ((k - 1 - j : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - j := by omega
        have : ((b 0 - b 1 : ℕ) : ℤ) = (b 0 : ℤ) - b 1 := by omega
        have h' : ((b (k - 1 - j) : ℕ) : ℤ) = (b (k - 1) : ℤ) + (j : ℤ) * ((b 0 - b 1 : ℕ) : ℤ) := by
          rw [e1, e2, hc, this]; ring
        exact_mod_cast h'
      rw [← this]; exact hb _ (by omega)

/-- `r_{k,1} = r_k` (periodic-lifts, line 156), for `k ≥ 2`. -/
theorem rkD_one_eq_r {k : ℕ} (hk : 2 ≤ k) (H : ℕ) : rkD k 1 H = r k H := by
  apply le_antisymm
  · obtain ⟨S, hS, hf, hc⟩ := exists_card_eq_rkD k 1 H
    rw [← hc]
    exact card_le_r_of_subset_range hS ((degFree_one_iff hk).1 hf)
  · obtain ⟨S, hS, hf, hc⟩ := exists_card_eq_r_range k H
    rw [← hc]
    exact card_le_rkD hS ((degFree_one_iff hk).2 hf)

/-- Degree-`0` sequences are constant, so every set is free: `r_{k,0}(H) = H`. -/
theorem rkD_zero (k H : ℕ) : rkD k 0 H = H := by
  apply le_antisymm (rkD_le k 0 H)
  have : DegFree k 0 ((Finset.range H : Finset ℕ) : Set ℕ) := by
    intro a _ hdeg i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have h := hdeg i (by omega)
      rw [fwdDiff_iter_apply_eq_sum] at h
      simp [Finset.sum_range_succ] at h
      rw [← ih (by omega)]; omega
  simpa using card_le_rkD (subset_refl _) this

/-! ### The constants of Section 3 at the values used in the paper -/

theorem Ar_values : Ar 1 = 1 ∧ Ar 2 = 2 ∧ Ar 3 = 4 ∧ Ar 10 = 32 := by decide

theorem KDr_values : KDr 1 2 = 5 ∧ KDr 1 3 = 9 ∧ KDr 1 4 = 13 ∧ KDr 2 1 = 5 ∧ KDr 2 2 = 8 ∧
    KDr 2 3 = 14 ∧ KDr 4 1 = 9 ∧ KDr 4 2 = 14 ∧ KDr 1 10 = 65 := by decide

theorem Mr_values : Mr 1 2 = 2 ∧ Mr 1 3 = 6 ∧ Mr 2 2 = 4 ∧ Mr 2 3 = 36 ∧ Mr 4 2 = 16 := by decide

/-- `rankinCoeff` at `n = 3` with `ρ_1 = 2/3`, `ρ_2 = 1/4`, `γ = 1` (Table 1, rows 5 and 6) unfolds to
`3 (4 lg(3/2) lg 4)^{1/3}`. -/
theorem rankinCoeff_five :
    rankinCoeff 3 1 (fun j => if j = 0 then 2 / 3 else 1 / 4) =
      3 * (4 * (Real.logb 2 (3 / 2) * Real.logb 2 4)) ^ (1 / (3 : ℝ)) := by
  simp [rankinCoeff, Finset.prod_range_succ]
  norm_num
  rw [show -(4 * (Real.logb 2 (2 / 3) * Real.logb 2 4)) = 4 * (Real.logb 2 (3 / 2) * Real.logb 2 4) by
    rw [show (3 / 2 : ℝ) = (2 / 3)⁻¹ by norm_num, Real.logb_inv]; ring]

end LeanProofs
