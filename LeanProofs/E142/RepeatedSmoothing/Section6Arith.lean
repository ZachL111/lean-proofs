import LeanProofs.E142.RepeatedSmoothing.Section6IterMain

/-!
# repeated-smoothing, Section 6: the final arithmetic (lines 984-993)

"`log M ≤ log 4 + 2 log(1/α_0) + 2d log(8(4d/c_loc)²/r) ≪_τ L^{4+4τ}(log L)²`. ... eventually
`(log L)² ≤ L^τ`." Lean bounds the right side of `iteration_bound` by `C L^{4+5τ}` for all `L ≥ 3`, with `C`
depending on `τ, K, K'` only, using `(log L)² ≤ (2/τ)² L^τ` (from `log x ≤ x^ε/ε`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

/-- `log L ≥ 1` for `L ≥ 3`. -/
theorem one_le_log_of_three_le {L : ℝ} (hL : 3 ≤ L) : 1 ≤ Real.log L :=
  le_trans one_le_log_three (Real.log_le_log (by norm_num) hL)

/-- `(log L)² ≤ (2/τ)² L^τ`. -/
theorem log_sq_le_rpow {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) :
    Real.log L ^ 2 ≤ (2 / τ) ^ 2 * L ^ τ := by
  have h := Real.log_le_rpow_div (x := L) (by linarith) (ε := τ / 2) (by positivity)
  have h0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h1 : Real.log L ^ 2 ≤ (L ^ (τ / 2) / (τ / 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (L ^ (τ / 2) / (τ / 2)) ^ 2 = (2 / τ) ^ 2 * L ^ τ := by
    rw [div_pow, ← Real.rpow_natCast (L ^ (τ / 2)), ← Real.rpow_mul (by linarith)]
    field_simp
    norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- The bound of `iteration_bound` is at most `C L^{4+5τ}` (line 984 and the end of the proof). -/
theorem iteration_bound_le {K K' τ : ℝ} (hK : 0 < K) (hK' : 0 < K') (hτ : 0 < τ) (hτ' : τ < 1 / 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ L α₀ : ℝ, 3 ≤ L → 0 < α₀ → Real.log (1 / α₀) ≤ L →
      Real.log 4 + 2 * Real.log (1 / α₀) +
        2 * rankBound K τ L * (Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
          2 ^ 13 * stepRad K K' τ L * L) ≤ C * L ^ (4 + 5 * τ) := by
  have hc := cloc_pos
  set k1 : ℝ := Real.log (2 * (1 + K)) + 5 with hk1
  have hl2K : 0 ≤ Real.log (2 * (1 + K)) := Real.log_nonneg (by linarith)
  have hlK : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have hl128 : 0 ≤ Real.log (128 / cloc ^ 2) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; have := cloc_le; nlinarith)
  set k2 : ℝ := Real.log (128 / cloc ^ 2) + 2 * Real.log (1 + K) + 8 + 2 ^ 13 * K' * k1 with hk2
  have hk1p : 0 < k1 := by rw [hk1]; linarith
  have hk2p : 0 < k2 := by rw [hk2]; positivity
  refine ⟨(4 + 2 * (1 + K) * k2) * (2 / τ) ^ 2, by positivity, ?_⟩
  intro L α₀ hL hα₀ hαL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  set l := Real.log L with hl
  have hl1 : 1 ≤ l := one_le_log_of_three_le hL
  -- powers of `L`
  have hP : 1 ≤ L ^ (3 + 4 * τ) := Real.one_le_rpow hL1 (by linarith)
  have hP4 : L ^ (3 + 4 * τ) ≤ L ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hL4 : L ^ (4 : ℝ) = L ^ 4 := by norm_num
  -- `D ≤ (1+K) L^{3+4τ} ≤ (1+K) L^4`
  have hD1 : rankBound K τ L ≤ (1 + K) * L ^ (3 + 4 * τ) := by unfold rankBound; nlinarith
  have hDpos : 0 < rankBound K τ L := by unfold rankBound; positivity
  have hD4 : rankBound K τ L ≤ (1 + K) * L ^ 4 := by
    rw [← hL4]; exact hD1.trans (mul_le_mul_of_nonneg_left hP4 (by linarith))
  -- `log D ≤ log(1+K) + 4 log L`
  have hlogD : Real.log (rankBound K τ L) ≤ Real.log (1 + K) + 4 * l := by
    have := Real.log_le_log hDpos hD4
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
  -- `log(2DL) ≤ k1 log L`
  have hlog2DL : Real.log (2 * rankBound K τ L * L) ≤ k1 * l := by
    have h1 : 2 * rankBound K τ L * L ≤ 2 * (1 + K) * L ^ 5 := by
      have : 2 * rankBound K τ L * L ≤ 2 * ((1 + K) * L ^ 4) * L := by
        apply mul_le_mul_of_nonneg_right _ hL0.le; linarith
      calc 2 * rankBound K τ L * L ≤ 2 * ((1 + K) * L ^ 4) * L := this
        _ = 2 * (1 + K) * L ^ 5 := by ring
    have h2 := Real.log_le_log (by positivity) h1
    have e : Real.log (2 * (1 + K) * L ^ 5) = Real.log (2 * (1 + K)) + 5 * l := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [e] at h2
    have h3 : Real.log (2 * (1 + K)) ≤ Real.log (2 * (1 + K)) * l := le_mul_of_one_le_right hl2K hl1
    rw [hk1]; linarith
  -- `W ≤ K' k1 (log L)²`
  have hW : stepRad K K' τ L ≤ K' * k1 * l ^ 2 := by
    unfold stepRad
    rw [← hl]
    have : l * Real.log (2 * rankBound K τ L * L) ≤ l * (k1 * l) :=
      mul_le_mul_of_nonneg_left hlog2DL (by linarith)
    nlinarith
  -- the bracket `Y ≤ k2 (log L)² L`
  have hl2L : 1 ≤ l ^ 2 * L := by nlinarith
  have hlL : l ≤ l ^ 2 * L := by nlinarith
  have hY : Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) + 2 ^ 13 * stepRad K K' τ L * L ≤
      k2 * (l ^ 2 * L) := by
    have h1 : 2 ^ 13 * stepRad K K' τ L * L ≤ 2 ^ 13 * K' * k1 * (l ^ 2 * L) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num : (0:ℝ) ≤ 2 ^ 13))
        hL0.le
      linarith
    have h2 : Real.log (128 / cloc ^ 2) ≤ Real.log (128 / cloc ^ 2) * (l ^ 2 * L) :=
      le_mul_of_one_le_right hl128 hl2L
    have h3 : Real.log (1 + K) ≤ Real.log (1 + K) * (l ^ 2 * L) := le_mul_of_one_le_right hlK hl2L
    have h4 : 2 * Real.log (rankBound K τ L) ≤ 2 * Real.log (1 + K) + 8 * (l ^ 2 * L) := by linarith
    have e : k2 * (l ^ 2 * L) = Real.log (128 / cloc ^ 2) * (l ^ 2 * L) +
        2 * (Real.log (1 + K) * (l ^ 2 * L)) + 8 * (l ^ 2 * L) + 2 ^ 13 * K' * k1 * (l ^ 2 * L) := by
      rw [hk2]; ring
    rw [e]; linarith
  have hY0 : 0 ≤ Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
      2 ^ 13 * stepRad K K' τ L * L := by
    have h1 : 0 ≤ Real.log (rankBound K τ L) := Real.log_nonneg (by unfold rankBound; nlinarith)
    have h2 : 0 ≤ stepRad K K' τ L := by
      unfold stepRad
      have : 0 ≤ Real.log (2 * rankBound K τ L * L) := Real.log_nonneg (by
        have : 1 ≤ rankBound K τ L := by unfold rankBound; nlinarith
        nlinarith)
      positivity
    positivity
  -- assemble: `≤ (4 + 2(1+K)k2) L^{4+4τ} (log L)²`
  have hP44 : L ^ (4 + 4 * τ) = L ^ (3 + 4 * τ) * L := by
    rw [show (4 : ℝ) + 4 * τ = (3 + 4 * τ) + 1 by ring, Real.rpow_add_one hL0.ne']
  have hQ : 1 ≤ L ^ (4 + 4 * τ) := Real.one_le_rpow hL1 (by linarith)
  have hQL : L ≤ L ^ (4 + 4 * τ) := by rw [hP44]; nlinarith
  have hmain : 2 * rankBound K τ L * (Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
      2 ^ 13 * stepRad K K' τ L * L) ≤ 2 * (1 + K) * k2 * (L ^ (4 + 4 * τ) * l ^ 2) := by
    calc 2 * rankBound K τ L * (Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
          2 ^ 13 * stepRad K K' τ L * L) ≤ 2 * ((1 + K) * L ^ (3 + 4 * τ)) * (k2 * (l ^ 2 * L)) := by
          apply mul_le_mul (by linarith) hY hY0 (by positivity)
      _ = 2 * (1 + K) * k2 * ((L ^ (3 + 4 * τ) * L) * l ^ 2) := by ring
      _ = _ := by rw [← hP44]
  have hlog4 : Real.log 4 ≤ 2 := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_two_lt_d9
    linarith
  have hfirst : Real.log 4 + 2 * Real.log (1 / α₀) ≤ 4 * (L ^ (4 + 4 * τ) * l ^ 2) := by
    have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
    have h1 : 1 ≤ L ^ (4 + 4 * τ) * l ^ 2 := one_le_mul_of_one_le_of_one_le hQ hl2
    have h2 : L ≤ L ^ (4 + 4 * τ) * l ^ 2 :=
      hQL.trans (le_mul_of_one_le_right (by linarith) hl2)
    linarith
  have hsq := log_sq_le_rpow hL1 hτ
  have hfin : L ^ (4 + 4 * τ) * l ^ 2 ≤ (2 / τ) ^ 2 * L ^ (4 + 5 * τ) := by
    have e : L ^ (4 + 5 * τ) = L ^ (4 + 4 * τ) * L ^ τ := by
      rw [← Real.rpow_add hL0]; ring_nf
    rw [e]
    calc L ^ (4 + 4 * τ) * l ^ 2 ≤ L ^ (4 + 4 * τ) * ((2 / τ) ^ 2 * L ^ τ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  calc Real.log 4 + 2 * Real.log (1 / α₀) +
        2 * rankBound K τ L * (Real.log (128 / cloc ^ 2) + 2 * Real.log (rankBound K τ L) +
          2 ^ 13 * stepRad K K' τ L * L)
      ≤ (4 + 2 * (1 + K) * k2) * (L ^ (4 + 4 * τ) * l ^ 2) := by nlinarith
    _ ≤ (4 + 2 * (1 + K) * k2) * ((2 / τ) ^ 2 * L ^ (4 + 5 * τ)) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

end LeanProofs.E142.RepeatedSmoothing
