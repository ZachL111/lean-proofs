import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarMain


namespace LeanProofs.E142.RepeatedSmoothing

/-- "take `T` so large that `w ≤ ξt` for `t > T`" (l.449): `w ≪ log(2+t)` is eventually below any `εt`. -/
theorem exists_T_log (Cw ε : ℝ) (hCw : 0 ≤ Cw) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x, T < x → Cw * Real.log (2 + x) ≤ ε * x := by
  set S0 := 2 * Cw / ε + 2 with hS0
  have hS0pos : 2 ≤ S0 := by have : 0 ≤ 2 * Cw / ε := by positivity
                             linarith
  refine ⟨S0 ^ 2, by nlinarith, ?_⟩
  intro x hx
  have hx0 : 0 < 2 + x := by nlinarith
  set s := Real.sqrt (2 + x) with hs
  have hs2 : s ^ 2 = 2 + x := Real.sq_sqrt hx0.le
  have hsS : S0 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; linarith
  have hspos : 0 < s := by linarith
  have hlog : Real.log (2 + x) ≤ 2 * s := by
    rw [← hs2, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hspos
    push_cast; linarith
  have h1 : Cw * Real.log (2 + x) ≤ Cw * (2 * s) := mul_le_mul_of_nonneg_left hlog hCw
  have hεs : 2 * Cw + 2 * ε ≤ ε * s := by
    have e : ε * S0 = 2 * Cw + 2 * ε := by rw [hS0]; field_simp
    have := mul_le_mul_of_nonneg_left hsS hε.le
    linarith
  have h2 := mul_le_mul_of_nonneg_right hεs hspos.le
  have hxs : ε * x = ε * s * s - 2 * ε := by
    have : x = s ^ 2 - 2 := by linarith
    rw [this]; ring
  have h3 : ε * 1 ≤ ε * s := mul_le_mul_of_nonneg_left (by linarith) hε.le
  have h4 : (2 * Cw + 2 * ε) * s = Cw * (2 * s) + 2 * (ε * s) := by ring
  linarith

/-- **The constants of the proof of Lemma 4 exist in the stated order** (no circular choice). -/
theorem l4cond_exists (C9 Cw : ℝ) (hC9 : 0 ≤ C9) (hCw : 0 ≤ Cw) (κ η τ : ℝ) (hκ0 : 0 < κ)
    (hκ1 : κ < 1 / 4) (hη0 : 0 < η) (hη1 : η < 1 / 4) (hτ0 : 0 < τ) :
    ∃ ξ : ℝ, 0 < ξ ∧ muC ξ ≤ η * κ / 10 ∧ ∃ T : ℝ, ∃ Gm : ℝ, 0 < Gm ∧
      ∀ G : ℝ, 0 < G → G ≤ Gm → L4Cond ⟨C9, Cw, η, ξ, T, 1 + τ, G⟩ := by
  have hϑ : 1 < 1 + τ := by linarith
  have hL := Lam_pos hϑ
  have hX := Xi_gt hϑ
  have hX0 : 0 < Xi (1 + τ) := by linarith
  have hξ0 : 0 < η * κ / 100000 := by positivity
  have hξ1 : η * κ / 100000 ≤ 1 / 20 := by nlinarith
  refine ⟨η * κ / 100000, hξ0, ?_, ?_⟩
  · unfold muC
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hη0 hκ0]
  · have hε : 0 < min (η * κ / 100000) (Lam (1 + τ) / (24 * Xi (1 + τ))) := lt_min hξ0 (by positivity)
    obtain ⟨Tw, hTw1, hTw⟩ := exists_T_log Cw _ hCw hε
    set q := Lam (1 + τ) / (2 * (3 + Xi (1 + τ))) with hq
    have hqpos : 0 < q := by positivity
    set y0 := min 1 (q ^ 2) with hy0
    have hy0pos : 0 < y0 := lt_min one_pos (by positivity)
    refine ⟨max Tw (3600 / (η * Lam (1 + τ))), min (GStar (1 + τ)) (η * y0 / 50),
      lt_min (GStar_pos hϑ) (by positivity), ?_⟩
    intro G hG0 hG
    have hGy : 50 * G / η ≤ y0 := by
      rw [div_le_iff₀ hη0]; have := hG.trans (min_le_right _ _); linarith
    refine ⟨hC9, hCw, hη0, by linarith, hξ0, hξ1, le_trans hTw1 (le_max_left _ _),
      fun x hx => hTw x (lt_of_le_of_lt (le_max_left _ _) hx), hϑ, hG0, hG.trans (min_le_left _ _),
      ?_, ?_⟩
    · show 3600 ≤ η * max Tw (3600 / (η * Lam (1 + τ))) * Lam (1 + τ)
      have h1 : 3600 / (η * Lam (1 + τ)) ≤ max Tw (3600 / (η * Lam (1 + τ))) := le_max_right _ _
      have h2 : η * (3600 / (η * Lam (1 + τ))) * Lam (1 + τ) = 3600 := by field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 hη0.le
      have h4 := mul_le_mul_of_nonneg_right h3 hL.le
      linarith
    · show 50 * G / η + Real.sqrt (50 * G / η) * (2 + Xi (1 + τ)) ≤ Lam (1 + τ) / 2
      have hy : 0 ≤ 50 * G / η := by positivity
      have hy1 : 50 * G / η ≤ 1 := hGy.trans (min_le_left _ _)
      have hsq1 : Real.sqrt (50 * G / η) ≤ 1 := by
        calc Real.sqrt (50 * G / η) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hy1
          _ = 1 := Real.sqrt_one
      have hsq0 : 0 ≤ Real.sqrt (50 * G / η) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (50 * G / η) ≤ q := by
        have h1 : 50 * G / η ≤ q ^ 2 := hGy.trans (min_le_right _ _)
        calc Real.sqrt (50 * G / η) ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt h1
          _ = q := Real.sqrt_sq hqpos.le
      have hyy : 50 * G / η ≤ Real.sqrt (50 * G / η) := by
        have := Real.mul_self_sqrt hy
        nlinarith
      have hq3 : q * (3 + Xi (1 + τ)) = Lam (1 + τ) / 2 := by rw [hq]; field_simp
      have := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ 3 + Xi (1 + τ))
      nlinarith

/-- The hypotheses packed in `SiftData` can be met: at every state with `1 ≤ v ≤ a` there is sift data
(when the constants of (9) satisfy `C9 ≥ 0`, `Cw ≥ 4`). -/
theorem siftData_nonempty {C9 Cw : ℝ} (hC9 : 0 ≤ C9) (hCw : 4 ≤ Cw) (s : L4State) (hv : 1 ≤ s.v)
    (hva : s.v ≤ s.a) (hm : 0 ≤ s.m) : Nonempty (SiftData C9 Cw s) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  refine ⟨{ b := s.v, U := s.v, w := Real.log 16, A := fun _ => 0, vX := fun _ => s.v,
            vY := fun _ => s.a, one_le_b := hv, b_le_a := hva, b_le_U := le_rfl,
            shell_lo := ?_, shell_hi := ?_, v_le_b := by linarith, log16_le_w := le_rfl,
            w_le := ?_, A_zero := rfl, A_concave := by intro p; simp,
            A_le := by intro p _; linarith, cost_ge := ?_, vX_le := ?_, vY_le := ?_, pair := ?_ }⟩
  · have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    linarith
  · linarith
  · have h1 : 0 ≤ min s.v (s.a - s.v) := le_min (by linarith) (by linarith)
    have h2 : Real.log 2 ≤ Real.log (2 + min s.v (s.a - s.v)) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [h16]
    nlinarith
  · intro p
    have : min s.a s.v = s.v := min_eq_right hva
    simp [this]
  · intro p _; linarith
  · intro p _; exact le_rfl
  · intro p _
    have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    simp only [sub_self, mul_zero, sub_zero]
    linarith

end LeanProofs.E142.RepeatedSmoothing
