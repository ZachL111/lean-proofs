import LeanProofs.E142.SignedTower.Defs

/-!
# signed-tower: basic facts about the geometry of Section 2

* numerical facts on the constants: `ell_eq` (`ℓ = 7/8130`), (1) `r w/3 + ℓ < t`, `2wℓ + gt = 0`;
* the cuts: `cutIdx 0 = 21311`, `cutIdx 1 = 21607` (the paper's grid indices), `q 0 = 9311/32000`,
  `q 1 = 9607/32000`;
* the represented angle: `rep x ∈ [-1/10, 9/10)`, `↑(rep x) = x`, `rep ↑Y = Y`, and three angles summing to `τ`;
* `p ≥ 0`, `p < 1/10` on `I`, the displacement identity (4), the range (6) of the direct child.
-/

namespace LeanProofs.E142.SignedTower

theorem w_pos : 0 < w := by norm_num [w]
theorem ell_eq : ell = 7 / 8130 := by norm_num [ell, g, t, w]
theorem ell_pos : 0 < ell := by rw [ell_eq]; norm_num
theorem ell_lt : ell < 1 / 100 := by rw [ell_eq]; norm_num
/-- (1): `r w/3 + ℓ < t`. -/
theorem eq_1 : rr * w / 3 + ell < t := by rw [ell_eq]; norm_num [rr, w, t]
theorem two_w_ell : 2 * w * ell + g * t = 0 := by rw [ell_eq]; norm_num [w, g, t]
theorem a_zero : a 0 = 1 := by simp [a]
theorem a_one : a 1 = 973 / 1000 := by simp [a, rr]; norm_num
theorem a_pos (i : Fin 2) : 0 < a i := by fin_cases i <;> simp [a, rr] <;> norm_num

theorem cutIdx_zero : cutIdx 0 = 21311 := by
  classical
  rw [cutIdx, Nat.find_eq_iff]
  refine ⟨by norm_num [gridPt, n, a, t, g, w], fun m hm => ?_⟩
  have : (m : ℝ) ≤ 21310 := by exact_mod_cast (by omega : m ≤ 21310)
  simp only [gridPt, n, a_zero, t, g, w, not_le]
  push_cast
  ring_nf
  linarith

theorem cutIdx_one : cutIdx 1 = 21607 := by
  classical
  rw [cutIdx, Nat.find_eq_iff]
  refine ⟨by norm_num [gridPt, n, a, t, g, w, rr], fun m hm => ?_⟩
  have : (m : ℝ) ≤ 21606 := by exact_mod_cast (by omega : m ≤ 21606)
  simp only [gridPt, n, a_one, t, g, w, not_le]
  push_cast
  ring_nf
  linarith

theorem q_zero : q 0 = 9311 / 32000 := by rw [q, cutIdx_zero]; norm_num [gridPt, n]
theorem q_one : q 1 = 9607 / 32000 := by rw [q, cutIdx_one]; norm_num [gridPt, n]
theorem q_pos (i : Fin 2) : 0 < q i := by fin_cases i <;> simp [q_zero, q_one] <;> norm_num
theorem q_lt (i : Fin 2) : q i < 3 / 8 := by fin_cases i <;> simp [q_zero, q_one] <;> norm_num

/-! ## The represented angle -/

theorem rep_mem (x : UnitAddCircle) : rep x ∈ Set.Ico (-1 / 10 : ℝ) (9 / 10) := by
  have h := (AddCircle.equivIco 1 (-1 / 10 : ℝ) x).2
  unfold rep
  norm_num at h ⊢
  exact h

theorem coe_rep (x : UnitAddCircle) : ((rep x : ℝ) : UnitAddCircle) = x := AddCircle.coe_equivIco

theorem rep_coe {Y : ℝ} (h : Y ∈ Set.Ico (-1 / 10 : ℝ) (9 / 10)) : rep (Y : UnitAddCircle) = Y := by
  unfold rep
  rw [AddCircle.equivIco_coe_of_mem]
  norm_num
  exact ⟨by linarith [h.1], h.2⟩

theorem coe_eq_coe_iff_int {a b : ℝ} :
    (a : UnitAddCircle) = (b : UnitAddCircle) ↔ ∃ k : ℤ, a - b = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; simp⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; simp⟩

/-- Three points of `𝕋` whose sum is `1/2`: the representatives sum to `1/2` modulo `1`. -/
theorem rep_sum_half {x₀ x₁ x₂ : UnitAddCircle} (h : x₀ + x₁ + x₂ = ((1 / 2 : ℝ) : UnitAddCircle)) :
    ∃ k : ℤ, rep x₀ + rep x₁ + rep x₂ - 1 / 2 = k := by
  rw [← coe_rep x₀, ← coe_rep x₁, ← coe_rep x₂, ← AddCircle.coe_add, ← AddCircle.coe_add] at h
  exact coe_eq_coe_iff_int.1 h

/-- An integer strictly between `-1` and `1` is `0`. -/
theorem int_eq_zero_of_abs {k : ℤ} (h1 : (-1 : ℝ) < k) (h2 : (k : ℝ) < 1) : k = 0 := by
  have : -1 < k := by exact_mod_cast h1
  have : k < 1 := by exact_mod_cast h2
  omega

/-! ## The state variables -/

theorem p_nonneg (z : ℝ) (σ : Flag) : 0 ≤ p z σ := by
  unfold p
  split_ifs with h
  · have := q_pos σ.idx
    unfold active at h
    rw [le_div_iff₀ (by norm_num [w])]
    norm_num [t, g]
    linarith
  · exact le_max_left _ _

/-- The displacement identity (4): `2wY + gU = 2wy + gz` for `y = Y - σℓ`. -/
theorem eq_4 (z : ℝ) (σ : Flag) (Y : ℝ) :
    2 * w * Y + g * Uv z σ = 2 * w * (Y - σ.val * ell) + g * z := by
  have := two_w_ell
  unfold Uv
  linear_combination σ.val * this

theorem fD_val_of_active {z : ℝ} {σ : Flag} (h : active z σ) : fD z σ = .one := by simp [fD, h]
theorem fD_val_of_not_active {z : ℝ} {σ : Flag} (h : ¬ active z σ) : fD z σ = .zero := by simp [fD, h]
theorem fR_val_of_active {z : ℝ} {σ : Flag} (h : active z σ) : fR z σ = .negTwo := by simp [fR, h]
theorem fR_val_of_not_active {z : ℝ} {σ : Flag} (h : ¬ active z σ) : fR z σ = .zero := by simp [fR, h]

/-- `U'` on the direct branch. -/
theorem Uv_zD (z : ℝ) (σ : Flag) (Y : ℝ) :
    Uv (zD z σ Y) (fD z σ) = 2 * w * (Y - 1 / 6) + g * Uv z σ := by
  simp only [Uv, zD]; ring

/-- `U'` on the reflected branch. -/
theorem Uv_zR (z : ℝ) (σ : Flag) (Y : ℝ) :
    Uv (zR z σ Y) (fR z σ) = -2 * (2 * w * (Y - 2 / 3) + g * Uv z σ) := by
  simp only [Uv, zR]; ring

/-- The direct child of an active state satisfies `z' > -w/3` (lower half of (6)). -/
theorem zD_gt_of_active {z : ℝ} {σ : Flag} (h : active z σ) {Y : ℝ} (hy : p z σ < Y - σ.val * ell) :
    -w / 3 < zD z σ Y := by
  have h4 := eq_4 z σ Y
  have hp : p z σ = (t - g * z) / (2 * w) := by simp [p, h]
  rw [hp, div_lt_iff₀ (by norm_num [w])] at hy
  have hz : zD z σ Y = 2 * w * Y + g * Uv z σ - w / 3 - t := by
    simp only [zD, fD_val_of_active h, Flag.val]; ring
  rw [hz, h4]
  nlinarith

/-- `s' + σ'ℓ ≤ U'` for the direct child (the step "Thus (7) holds for the children" of Lemma 2). -/
theorem sv_add_le_Uv_zD {z : ℝ} {σ : Flag} {Y : ℝ} (hy : p z σ < Y - σ.val * ell) :
    sv (zD z σ Y) (fD z σ) + (fD z σ).val * ell ≤ Uv (zD z σ Y) (fD z σ) := by
  by_cases h : active z σ
  · have h6 := zD_gt_of_active h hy
    have h1 := eq_1
    rw [fD_val_of_active h] at *
    simp only [sv, Uv, Flag.idx, Flag.val, a_one]
    norm_num [rr] at h1 ⊢
    nlinarith [w_pos]
  · rw [fD_val_of_not_active h]
    simp [sv, Uv, Flag.idx, Flag.val, a_zero]

end LeanProofs.E142.SignedTower
