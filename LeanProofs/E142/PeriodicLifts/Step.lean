import LeanProofs.E142.PeriodicLifts.Statements
import LeanProofs.Common.LiftsStep

/-!
# periodic-lifts, Lemma 2 (lem:step)

The size estimate is `LeanProofs.step_of_admissible` (`Common/LiftsStep.lean`); here the paper's choice of `q`
(largest integer `≤ H^{1/d}` congruent to `1 mod M`) gives `H^{1/d} < q + M`, and the scale relation
`|lg H' - 2 lg H/d - lg d| ≤ (2M/ln 2)/q`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs LeanProofs.E142.Table

theorem IsStepBase.lt_add {M d H q : ℕ} (hM : 0 < M) (h : IsStepBase M d H q) :
    (H : ℝ) ^ (1 / (d : ℝ)) < q + M := by
  by_contra hc
  push_neg at hc
  have h1 : q + M ≡ 1 [MOD M] := by
    have : q + M ≡ q [MOD M] := by simp [Nat.ModEq, Nat.add_mod_right]
    exact this.trans h.1
  have := h.2.2 (q + M) h1 (by push_cast; exact hc)
  omega

theorem scale_relation {M d H q : ℕ} (hM : 0 < M) (hd : 1 ≤ d) (h : IsStepBase M d H q) (hq : d ^ 2 ≤ q) :
    |lg ((d * q ^ 2 : ℕ) : ℝ) - (2 * lg H / d + lg d)| ≤ (2 * M / Real.log 2) / q := by
  have hq1 : 1 ≤ q := le_trans (Nat.one_le_pow _ _ hd) hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hy1 := h.2.1
  have hy2 := h.lt_add hM
  set y := (H : ℝ) ^ (1 / (d : ℝ))
  have hH : (0 : ℝ) < H := by
    by_contra hH; push_neg at hH
    have : (H : ℝ) = 0 := le_antisymm hH (Nat.cast_nonneg _)
    have : y = 0 := by simp only [y, this]; exact Real.zero_rpow (by positivity)
    linarith
  have hy0 : 0 < y := lt_of_lt_of_le hq' hy1
  have hlgH : lg H / d = lg y := by
    simp only [lg, y]
    rw [Real.logb_rpow_eq_mul_logb_of_pos hH]; field_simp
  have hlgH' : lg ((d * q ^ 2 : ℕ) : ℝ) = lg d + 2 * lg q := by
    simp only [lg]; push_cast
    rw [Real.logb_mul hd'.ne' (by positivity), Real.logb_pow]; ring
  have hdiff : lg ((d * q ^ 2 : ℕ) : ℝ) - (2 * lg H / d + lg d) = 2 * (lg q - lg y) := by
    rw [hlgH', mul_div_assoc, hlgH]; ring
  rw [hdiff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : lg q - lg y ≤ 0 := by
    simp only [lg]; linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) hq' hy1]
  have h2 : lg y - lg q ≤ (M / q) / Real.log 2 := by
    simp only [lg]
    rw [← Real.logb_div hy0.ne' hq'.ne', Real.logb, div_le_div_iff_of_pos_right hlog2]
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hq')
    have h3 : y / q - 1 ≤ M / q := by
      rw [div_sub_one hq'.ne', div_le_div_iff_of_pos_right hq']; linarith
    linarith
  rw [abs_of_nonpos (by linarith)]
  have : (2 * M / Real.log 2) / q = 2 * ((M / q) / Real.log 2) := by ring
  rw [this]; linarith

/-- **Lemma 2** (lem:step). -/
theorem lemma_2 : Lemma_2 := by
  refine ⟨fun k D M ρ h => ?_, fun M hM => ⟨2 * M / Real.log 2, fun d H q hd h hq =>
    scale_relation hM hd h hq⟩⟩
  have hM : 0 < M := h.2.2.1
  obtain ⟨C, hC, e, d₀, hstep⟩ := step_of_admissible h
  exact ⟨C, hC, e, d₀, fun d H q hd hb hq =>
    hstep d H q hd hb.1 hb.2.1 (hb.lt_add hM) hq⟩

end LeanProofs.E142.PeriodicLifts
