import LeanProofs.Common.R3Bound

/-!
# From a density-scale bound to a bound for `r_3(N)`

`densityScaleBound_imp_r3UpperBound`: if `log N ≤ C (3 + log(N/|E|))^e` for all nonempty progression-free
`E ⊆ {1, ..., N}`, then for every `0 < β < 1/e` one has `r_3(N) ≤ N exp(-(log N)^β)` for all large `N`.

This is the last step of the proof of the main theorem in each of the twelve upper-bound papers of the
erdos-142 collection ("Rearranging the bound for all large `N` gives the theorem"), and it is the whole
proof of the second sentence of Theorem 1.1 of the papers that state both shapes.
-/

namespace LeanProofs

open Real

theorem densityScaleBound_imp_r3UpperBound {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβe : β * e < 1)
    (h : DensityScaleBound e) : R3UpperBound β := by
  obtain ⟨C, hC, hCE⟩ := h
  -- threshold for `y = log N`
  set s : ℝ := 1 - β * e with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  set A : ℝ := C * (4 : ℝ) ^ e with hA
  have hA0 : 0 < A := mul_pos hC (rpow_pos_of_pos (by norm_num) e)
  set T : ℝ := A ^ (1 / s) with hT
  have hT0 : 0 ≤ T := rpow_nonneg hA0.le _
  refine ⟨1, one_pos, ⌈exp (max 1 (T + 1))⌉₊, fun N hN => ?_⟩
  have hNreal : exp (max 1 (T + 1)) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := (exp_pos _).trans_le hNreal
  have hy : max 1 (T + 1) ≤ log (N : ℝ) := (le_log_iff_exp_le hNpos).2 hNreal
  set y : ℝ := log (N : ℝ) with hydef
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hyT : T < y := by have := (le_max_right 1 (T + 1)).trans hy; linarith
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy1
  -- an extremal set
  obtain ⟨E, hE, hfree, hcard⟩ := exists_card_eq_r 3 N
  rcases Finset.eq_empty_or_nonempty E with hemp | hne
  · have h0 : r 3 N = 0 := by rw [← hcard, hemp, Finset.card_empty]
    rw [h0]
    simpa using mul_nonneg hNpos.le (exp_pos (-1 * y ^ β)).le
  have h3 : ThreeAPFree (E : Set ℕ) := isAPOfLengthFree_three_iff_threeAPFree.1 hfree
  have hkey := hCE N E hE hne h3
  have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hne.card_pos
  have hEle : (E.card : ℝ) ≤ (N : ℝ) := by
    have := Finset.card_le_card hE
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : E.card ≤ N)
  set x : ℝ := log ((N : ℝ) / (E.card : ℝ)) with hx
  have hx0 : 0 ≤ x := log_nonneg ((one_le_div hEpos).2 hEle)
  -- the main inequality `y ^ β ≤ x`
  have hmain : y ^ β ≤ x := by
    by_contra hcon
    have hlt : x < y ^ β := not_le.1 hcon
    have hyβ1 : 1 ≤ y ^ β := one_le_rpow hy1 hβ.le
    have h4 : 3 + x ≤ 4 * y ^ β := by linarith
    have h5 : (3 + x) ^ e ≤ (4 * y ^ β) ^ e := rpow_le_rpow (by linarith) h4 he.le
    have h6 : (4 * y ^ β) ^ e = (4 : ℝ) ^ e * y ^ (β * e) := by
      rw [mul_rpow (by norm_num) (rpow_nonneg hy0.le _), ← rpow_mul hy0.le]
    have h7 : y ≤ A * y ^ (β * e) := by
      calc y ≤ C * (3 + x) ^ e := hkey
        _ ≤ C * ((4 : ℝ) ^ e * y ^ (β * e)) := by
            rw [← h6]; exact mul_le_mul_of_nonneg_left h5 hC.le
        _ = A * y ^ (β * e) := by rw [hA]; ring
    have h8 : y = y ^ (β * e) * y ^ s := by
      rw [← rpow_add hy0, hs]
      have : β * e + (1 - β * e) = 1 := by ring
      rw [this, rpow_one]
    have hpos : 0 < y ^ (β * e) := rpow_pos_of_pos hy0 _
    have h9 : y ^ s ≤ A := by
      have : y ^ (β * e) * y ^ s ≤ y ^ (β * e) * A := by rw [← h8, mul_comm]; exact h7
      exact le_of_mul_le_mul_left this hpos
    have h10 : A < y ^ s := by
      have : T ^ s < y ^ s := rpow_lt_rpow hT0 hyT hs0
      have hTs : T ^ s = A := by
        rw [hT, ← rpow_mul hA0.le, one_div, inv_mul_cancel₀ hs0.ne', rpow_one]
      rw [hTs] at this
      exact this
    exact absurd h9 (not_le.2 h10)
  -- conclude
  have hexp : (E.card : ℝ) = (N : ℝ) * exp (-x) := by
    have h1 : exp x = (N : ℝ) / (E.card : ℝ) := exp_log (div_pos hNpos hEpos)
    rw [exp_neg, h1]
    field_simp
  rw [← hcard, hexp]
  have : exp (-x) ≤ exp (-1 * y ^ β) := exp_le_exp.2 (by linarith)
  exact mul_le_mul_of_nonneg_left this hNpos.le

/-- Version with the hypothesis in the papers' form `β < 1/e`. -/
theorem densityScaleBound_imp_r3UpperBound' {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβe : β < 1 / e)
    (h : DensityScaleBound e) : R3UpperBound β := by
  refine densityScaleBound_imp_r3UpperBound he hβ ?_ h
  have := mul_lt_mul_of_pos_right hβe he
  rwa [one_div, inv_mul_cancel₀ he.ne'] at this

/-- If `DensityScaleBound (e₀ + ω)` holds for all small `ω > 0`, then `R3UpperBound β` for every
`0 < β < 1/e₀` (in the form `β * e₀ < 1`). -/
theorem r3UpperBound_of_scale_family {e₀ W : ℝ} (he₀ : 0 < e₀) (hW : 0 < W)
    (h : ∀ ω : ℝ, 0 < ω → ω < W → DensityScaleBound (e₀ + ω)) {β : ℝ} (hβ : 0 < β)
    (hβe : β * e₀ < 1) : R3UpperBound β := by
  set ω : ℝ := min (W / 2) ((1 - β * e₀) / (2 * β)) with hω
  have h1 : 0 < (1 - β * e₀) / (2 * β) := div_pos (by linarith) (by linarith)
  have hω0 : 0 < ω := lt_min (by linarith) h1
  have hωW : ω < W := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hω2 : ω ≤ (1 - β * e₀) / (2 * β) := min_le_right _ _
  refine densityScaleBound_imp_r3UpperBound (by linarith) hβ ?_ (h ω hω0 hωW)
  have h2 : β * ω ≤ (1 - β * e₀) / 2 := by
    have := mul_le_mul_of_nonneg_left hω2 hβ.le
    have h3 : β * ((1 - β * e₀) / (2 * β)) = (1 - β * e₀) / 2 := by field_simp
    linarith
  nlinarith

end LeanProofs
