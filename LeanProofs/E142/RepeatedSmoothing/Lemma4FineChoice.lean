import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarAccount

/-!
# repeated-smoothing, Lemma 4: claim (14) for a given outcome of the sift

`fine_progress` (`Lemma4ScalarAccount.lean`) shows that every `SiftData` admits a step of Part 2, but its
conclusion `∃ s', Fine P s s'` does not say that the step uses the `SiftData` it was given. The analytic half
needs exactly that: the real objects attached to the next state are the outputs of Lemma 3 for the moment
and the side that were chosen. `fine_choice` is the same statement with the moment and the side exposed; its
proof is the proof of `fine_progress` (the smallness hypotheses of `moment_choice_real` discharged from
`L4Cond`), with the last line changed.
-/

namespace LeanProofs.E142.RepeatedSmoothing

/-- Claim (14) (lines 474-476) at a state with `t > T`, `λ < G`, `m > ηa/100`, for the given shell and sift
data `d`: a moment `1 ≤ p ≤ p_max` and a side with `λ' < G`, `Ψ' ≤ (1-c)Ψ`, with the actual budgets (7). -/
theorem fine_choice {P : L4Par} (hC : L4Cond P) {s : L4State} (ha : 0 < s.a) (hT : P.T < s.t)
    (hG : s.t < P.G * s.a) (hE : P.η * s.a / 100 < s.m) (d : SiftData P.C9 P.Cw s) :
    ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ) * (s.t / (2 * s.m)) ≤ Xi P.ϑ - 1 - Lam P.ϑ / 3 ∧
      (Good14 P.ϑ P.G (cStar P.ϑ) s (d.stX p (d.mX p)) ∨
        Good14 P.ϑ P.G (cStar P.ϑ) s (d.stY p (d.mY p))) := by
  have hϑ := hC.ϑ_gt
  have hL := Lam_pos hϑ
  have hX := Xi_gt hϑ
  have hX0 : 0 < Xi P.ϑ := by linarith
  have hP := Xi_sub_pos hϑ
  have hη := hC.η_pos
  have hG1 : P.G < 1 / 48 := lt_of_le_of_lt hC.G_le (GStar_lt hϑ)
  have ht1 : 1 ≤ s.t := by linarith [hC.T_ge]
  have ht0 : 0 < s.t := by linarith
  have hat : s.t < s.a := by nlinarith
  have hm0 : 0 < s.m := by
    have : 0 < P.η * s.a / 100 := by positivity
    linarith
  -- `w ≤ (Λ/(24Ξ)) t`
  have hw1 : d.w ≤ Lam P.ϑ / (24 * Xi P.ϑ) * s.t := by
    have h1 := d.w_le_mul hC.Cw_nonneg (by linarith [hC.T_ge]) hC.hw hT
    exact h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le)
  have hwt : d.w ≤ s.t := by
    have h1 := d.w_le_mul hC.Cw_nonneg (by linarith [hC.T_ge]) hC.hw hT
    have h2 : min P.ξ (Lam P.ϑ / (24 * Xi P.ϑ)) * s.t ≤ P.ξ * s.t :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
    nlinarith [hC.ξ_le]
  have hB0 : 0 < Xi P.ϑ - 1 - Lam P.ϑ / 3 := by linarith
  have hH : Real.log 8 / s.m + 2 * d.w / s.t * (Xi P.ϑ - 1 - Lam P.ϑ / 3) < Lam P.ϑ / 3 := by
    have e1 : 2 * d.w / s.t ≤ Lam P.ϑ / (12 * Xi P.ϑ) := by
      rw [div_le_iff₀ ht0]
      have : Lam P.ϑ / (12 * Xi P.ϑ) * s.t = 2 * (Lam P.ϑ / (24 * Xi P.ϑ) * s.t) := by
        field_simp; ring
      linarith
    have e2 : 2 * d.w / s.t * (Xi P.ϑ - 1 - Lam P.ϑ / 3) ≤ Lam P.ϑ / (12 * Xi P.ϑ) * Xi P.ϑ := by
      apply mul_le_mul e1 (by linarith) hB0.le (by positivity)
    have e3 : Lam P.ϑ / (12 * Xi P.ϑ) * Xi P.ϑ = Lam P.ϑ / 12 := by field_simp
    have e4 : Real.log 8 / s.m < Lam P.ϑ / 4 := by
      rw [div_lt_iff₀ hm0]
      have h1 : 36 < s.m * Lam P.ϑ := by
        have h2 : P.η * P.T * Lam P.ϑ < 100 * s.m * Lam P.ϑ := by
          have : P.η * P.T < 100 * s.m := by nlinarith
          exact mul_lt_mul_of_pos_right this hL
        linarith [hC.hT8]
      linarith [l4_log_eight_le]
    linarith
  have hh : s.t / (2 * s.m) + Real.sqrt (s.t / (2 * s.m)) * (2 + Xi P.ϑ) ≤ Lam P.ϑ / 2 := by
    have e1 : s.t / (2 * s.m) ≤ 50 * P.G / P.η := by
      rw [div_le_div_iff₀ (by positivity) hη]
      nlinarith [mul_pos hη ha, mul_pos hη ht0]
    have e2 := Real.sqrt_le_sqrt e1
    have e3 : Real.sqrt (s.t / (2 * s.m)) * (2 + Xi P.ϑ)
        ≤ Real.sqrt (50 * P.G / P.η) * (2 + Xi P.ϑ) :=
      mul_le_mul_of_nonneg_right e2 (by linarith)
    linarith [hC.hGh]
  exact moment_choice_real d hϑ hC.G_pos hC.G_le ha ht0 hG hm0 hwt hH hh

/-- What a step of Part 2 says about its source (read off any `Fine` step, whatever `SiftData` it used). -/
theorem Fine.source {P : L4Par} {s s' : L4State} (h : Fine P s s') :
    P.T < s.t ∧ s.t < P.G * s.a ∧ P.η * s.a / 100 < s.m := by
  cases h with
  | X d p hT hG hE hp hpm h14 => exact ⟨hT, hG, hE⟩
  | Y d p hT hG hE hp hpm h14 => exact ⟨hT, hG, hE⟩

end LeanProofs.E142.RepeatedSmoothing
