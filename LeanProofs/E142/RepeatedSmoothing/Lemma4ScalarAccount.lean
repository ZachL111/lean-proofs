import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarRun

/-!
# repeated-smoothing, Lemma 4: one step of Part 2, progress, and the accounting along runs

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 447-564.
* `Fine.facts`: what one step of Part 2 does (l.478, l.555-558).
* `fine_progress`: at a state of Part 2 that is not an exit, a step exists for every `SiftData` (claim (14)).
* `coarse_run`, `fine_run`: the invariants along runs of each part.
* `l4_account`: the accounting of l.547-564 along any run "Part 1, then Part 2".
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.IterScalar

theorem SiftData.fine_cost {P : L4Par} {s : L4State} (d : SiftData P.C9 P.Cw s) (hC : L4Cond P)
    (hT : P.T < s.t) (hm : 1 ≤ s.m) {p : ℕ} (hp : 1 ≤ p)
    (hpm : (p : ℝ) * (s.t / (2 * s.m)) ≤ Xi P.ϑ - 1 - Lam P.ϑ / 3) :
    d.w ≤ s.t ∧ d.mX p ≤ K2c P * s.m ∧ d.mY p ≤ K2c P * s.m := by
  have ht1 : 1 ≤ s.t := by linarith [hC.T_ge]
  have ht0 : 0 < s.t := by linarith
  have hm0 : 0 < s.m := by linarith
  have hL := Lam_pos hC.ϑ_gt
  have hX := Xi_gt hC.ϑ_gt
  have hX0 : 0 < Xi P.ϑ := by linarith [hC.ϑ_gt]
  have hC9 := hC.C9_nonneg
  have hw : d.w ≤ s.t := by
    have h1 := d.w_le_mul hC.Cw_nonneg (by linarith [hC.T_ge]) hC.hw hT
    have h2 : min P.ξ (Lam P.ϑ / (24 * Xi P.ϑ)) * s.t ≤ P.ξ * s.t :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
    nlinarith [hC.ξ_le]
  have hpt : (p : ℝ) * s.t ≤ 2 * s.m * Xi P.ϑ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hpm
    nlinarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hple : (p : ℝ) ≤ p * s.t := le_mul_of_one_le_right hp0 ht1
  have hA := d.A_le p hp
  have h7 := l4_log_eight_le
  have h8 := l4_log_eight
  have h2 := l4_log_two_le_one
  have e0 : 0 ≤ s.m * Xi P.ϑ := by positivity
  have expand : K2c P * s.m = 8 * s.m + 4 * (s.m * Xi P.ϑ) + 2 * (s.m * Xi P.ϑ) * P.C9 := by
    unfold K2c; ring
  refine ⟨hw, ?_, ?_⟩
  · have hab : s.a - d.b ≤ s.t + P.C9 := by have := d.v_le_b; unfold L4State.t; linarith
    have e1 : (p : ℝ) * (s.a - d.b) ≤ p * (s.t + P.C9) := mul_le_mul_of_nonneg_left hab hp0
    have e2 : (p : ℝ) * P.C9 ≤ 2 * (s.m * Xi P.ϑ) * P.C9 := by
      have : (p : ℝ) ≤ 2 * (s.m * Xi P.ϑ) := by linarith
      exact mul_le_mul_of_nonneg_right this hC9
    have e3 : 0 ≤ 2 * (s.m * Xi P.ϑ) * P.C9 := by positivity
    unfold SiftData.mX; rw [expand]; linarith
  · have hUb : d.U - d.b ≤ 2 * s.t := by
      have h1 := d.shell_lo; have h2 := d.b_le_a
      unfold L4State.t at *; linarith
    have e1 : (p : ℝ) * (d.U - d.b) ≤ p * (2 * s.t) := mul_le_mul_of_nonneg_left hUb hp0
    have e3 : 0 ≤ 2 * (s.m * Xi P.ϑ) * P.C9 := by positivity
    unfold SiftData.mY; rw [expand]; linarith

theorem K2c_ge {P : L4Par} (hC : L4Cond P) : 1 ≤ K2c P := by
  have h1 := Xi_gt hC.ϑ_gt; have h2 := hC.C9_nonneg; have h3 := hC.ϑ_gt
  have : 0 ≤ 2 * Xi P.ϑ * (2 + P.C9) := mul_nonneg (by linarith) (by linarith)
  unfold K2c; linarith

/-- **One step of Part 2** (l.478, l.555-558): `(1-2G)a ≤ a' ≤ a`, `0 ≤ λ' < G`, `Ψ' ≤ (1-c)Ψ`, the new
budget is at least 1 and at most `K2c` times the old one. -/
theorem Fine.facts {P : L4Par} (hC : L4Cond P) {s s' : L4State} (h : Fine P s s') (ha : 0 < s.a)
    (hm : 1 ≤ s.m) :
    s'.a ≤ s.a ∧ (1 - 2 * P.G) * s.a ≤ s'.a ∧ 0 ≤ s'.t ∧ s'.t < P.G * s'.a ∧
    psiPot P.ϑ P.G s'.m s'.a s'.t ≤ (1 - cStar P.ϑ) * psiPot P.ϑ P.G s.m s.a s.t ∧
    1 ≤ s'.m ∧ s'.m ≤ K2c P * s.m ∧ s'.idx ≤ s.idx + 1 ∧ s'.host ≤ s.host + 1 ∧
    P.T < s.t ∧ s.t < P.G * s.a ∧ P.η * s.a / 100 < s.m := by
  have hG := hC.G_pos
  have h4 := l4_one_le_log_four
  cases h with
  | X d p hT hGa hE hp hpm h14 =>
    obtain ⟨hw, hmX, hmY⟩ := d.fine_cost hC hT hm hp hpm
    have ht0 : 0 < s.t := by linarith [hC.T_ge]
    have h1 := d.shell_lo; have h2 := d.shell_hi; have h3 := d.vX_le p hp
    have h5 := d.log4_le_mX p
    refine ⟨?_, ?_, ?_, h14.1, h14.2, by simp only [SiftData.stX]; linarith, hmX,
      by simp [SiftData.stX], le_rfl, hT, hGa, hE⟩
    · simp only [SiftData.stX, SiftData.aX, L4State.t] at *; linarith
    · simp only [SiftData.stX, SiftData.aX, L4State.t] at *; linarith
    · simp only [SiftData.stX, SiftData.aX, L4State.t] at *; linarith
  | Y d p hT hGa hE hp hpm h14 =>
    obtain ⟨hw, hmX, hmY⟩ := d.fine_cost hC hT hm hp hpm
    have h3 := d.vY_le p hp
    have h5 := d.log4_le_mY p
    refine ⟨le_rfl, ?_, ?_, h14.1, h14.2, by simp only [SiftData.stY]; linarith, hmY, le_rfl,
      by simp [SiftData.stY], hT, hGa, hE⟩
    · simp only [SiftData.stY]; nlinarith
    · simp only [SiftData.stY, L4State.t] at *; linarith

/-- **Progress in Part 2**: at a state with `t > T`, `λ < G`, where the second exit does not apply, every
`SiftData` admits a step. This is claim (14) with the smallness hypotheses discharged from `L4Cond`. -/
theorem fine_progress {P : L4Par} (hC : L4Cond P) {s : L4State} (ha : 0 < s.a) (hT : P.T < s.t)
    (hG : s.t < P.G * s.a) (hE : P.η * s.a / 100 < s.m) (d : SiftData P.C9 P.Cw s) :
    ∃ s', Fine P s s' := by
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
  obtain ⟨p, hp, hpm, h14 | h14⟩ :=
    moment_choice_real d hϑ hC.G_pos hC.G_le ha ht0 hG hm0 hwt hH hh
  · exact ⟨_, Fine.X s d p hT hG hE hp hpm h14⟩
  · exact ⟨_, Fine.Y s d p hT hG hE hp hpm h14⟩

/-- **Progress in Part 1**: the rule always selects one of the two alternatives. -/
theorem coarse_progress {P : L4Par} {s : L4State} (hT : P.T < s.t) (hG : P.G / 2 * s.a < s.t)
    (d : SiftData P.C9 P.Cw s) : ∃ s', Coarse P s s' := by
  by_cases hY : s.a - d.vY (pCoarse P s) ≤ (1 - P.ξ) * s.t
  · exact ⟨_, Coarse.Y s d hT hG hY⟩
  · exact ⟨_, Coarse.X s d hT hG hY⟩

end LeanProofs.E142.RepeatedSmoothing
