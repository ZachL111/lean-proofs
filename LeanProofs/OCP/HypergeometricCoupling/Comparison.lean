import LeanProofs.OCP.HypergeometricCoupling.Calculus

/-!
# The two comparison functions of Lemma 3

`B_+(t) = w²/2` where `t = σ w + κ w²/6`, and `B_-(t) = w²/2` where `t = σ w - w²/4` (`0 ≤ w ≤ 2σ`).
We prove `B_+ ≤ D` on `[0, T]` and `D ≤ B_-` on `[0, σ²]`, in the form needed:
`z²/2 ≤ D(σ z + κ z²/6)` and `D(σ w - w²/4) ≤ w²/2`.
For `κ > 0`, `B_+(t) = 9(v - σ)²/(2κ²)` with `v = √(σ² + 2κt/3)`; for `κ = 0`, `B_+(t) = t²/(2σ²)`;
`B_-(t) = 2(σ - v)²` with `v = √(σ² - t)`. In all cases `B'' = σ/v³`.
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set

variable {m s : Fin 4 → ℝ}

lemma s_cases (hs : ∀ i, s i ^ 2 = 1) (i : Fin 4) : s i = 1 ∨ s i = -1 := by
  have := hs i
  have : (s i - 1) * (s i + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

lemma cell_pos (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) {T t : ℝ} (hT : ∀ i, 0 ≤ m i + s i * T)
    (ht0 : 0 ≤ t) (ht : t < T) : ∀ i, 0 < m i + s i * t := by
  intro i
  rcases s_cases hs i with h | h
  · rw [h]; linarith [hm i]
  · have := hT i; rw [h] at this ⊢; linarith

/-- The upper comparison: `z²/2 ≤ D(σ z + κ z²/6)` whenever `σ z + κ z²/6 ≤ T`. -/
theorem sq_half_le_cellD (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) (hs0 : ∑ i, s i = 0) {σ κ T : ℝ}
    (hσ : 0 < σ) (hκ : 0 ≤ κ) (h1 : σ ^ 2 * ∑ i, 1 / m i = 1) (h2 : σ ^ 4 * ∑ i, s i / m i ^ 2 ≤ κ)
    (hT : ∀ i, 0 ≤ m i + s i * T) {z : ℝ} (hz : 0 ≤ z) (hzT : σ * z + κ * z ^ 2 / 6 ≤ T) :
    z ^ 2 / 2 ≤ cellD m s (σ * z + κ * z ^ 2 / 6) := by
  have hT0 : 0 ≤ σ * z + κ * z ^ 2 / 6 := by positivity
  have hpos := fun t (ht : t ∈ Ioo (0:ℝ) T) => cell_pos hm hs hT ht.1.le ht.2
  have hpos' := fun t (ht : t ∈ Ico (0:ℝ) T) => cell_pos hm hs hT ht.1 ht.2
  rcases eq_or_lt_of_le hκ with hk | hk
  · -- κ = 0: B(t) = t²/(2σ²)
    subst hk
    have key := nonneg_of_second_deriv (φ := fun t => cellD m s t - t ^ 2 / (2 * σ ^ 2))
      (φ' := fun t => cellD1 m s t - t / σ ^ 2) (φ'' := fun t => cellD2 m s t - 1 / σ ^ 2) (T := T)
      ((continuous_cellD m s).sub (by fun_prop)).continuousOn
      ((continuousOn_cellD1 hm hpos').sub (by fun_prop))
      (fun t ht => by
        refine ((hasDerivAt_cellD hm hs hs0 (hpos t ht)).sub
          ((hasDerivAt_pow 2 t).div_const (2 * σ ^ 2))).congr_deriv ?_
        push_cast; field_simp; try ring)
      (fun t ht => by
        refine ((hasDerivAt_cellD1 hm hs (hpos t ht)).sub ((hasDerivAt_id t).div_const (σ ^ 2))).congr_deriv ?_
        simp)
      (by simp [cellD_zero hm]) (by simp [cellD1_zero hm])
      (fun t ht => by
        have := cellD2_ge hm hs hσ h1 h2 ht.1.le (hpos t ht)
        simp only [zero_mul, add_zero] at this
        linarith)
    have h := key (σ * z + 0 * z ^ 2 / 6) ⟨hT0, hzT⟩
    have e : (σ * z + 0 * z ^ 2 / 6) ^ 2 / (2 * σ ^ 2) = z ^ 2 / 2 := by field_simp; ring
    linarith
  · -- κ > 0
    obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, ∀ t, v t = √(σ ^ 2 + 2 * κ * t / 3) := ⟨_, fun _ => rfl⟩
    have hvpos : ∀ t, 0 ≤ t → σ ≤ v t := by
      intro t ht
      rw [hv]
      calc σ = √(σ ^ 2) := (sqrt_sq hσ.le).symm
        _ ≤ _ := sqrt_le_sqrt (by nlinarith)
    have hvd : ∀ t, 0 ≤ t → HasDerivAt v (κ / (3 * v t)) t := by
      intro t ht
      have h0 : HasDerivAt (fun t => σ ^ 2 + 2 * κ * t / 3) (2 * κ / 3) t := by
        have := (((hasDerivAt_id t).const_mul (2 * κ)).div_const 3).const_add (σ ^ 2)
        refine this.congr_deriv ?_; simp
      have h := h0.sqrt (by positivity)
      have hfun : v = fun t => √(σ ^ 2 + 2 * κ * t / 3) := funext hv
      have hvt := hvpos t ht
      have e : κ / (3 * v t) = 2 * κ / 3 / (2 * √(σ ^ 2 + 2 * κ * t / 3)) := by
        rw [← hv t]; have : v t ≠ 0 := by linarith
        field_simp; try ring
      rw [e, hfun]; exact h
    have hvc : Continuous v := by rw [funext hv]; fun_prop
    have key := nonneg_of_second_deriv
      (φ := fun t => cellD m s t - 9 * (v t - σ) ^ 2 / (2 * κ ^ 2))
      (φ' := fun t => cellD1 m s t - 3 / κ * (1 - σ / v t))
      (φ'' := fun t => cellD2 m s t - σ / v t ^ 3) (T := T)
      ((continuous_cellD m s).sub (by fun_prop)).continuousOn
      ((continuousOn_cellD1 hm hpos').sub (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_const.div hvc.continuousOn (fun t ht => by
          have := hvpos t ht.1; linarith)))))
      (fun t ht => by
        have hvt := hvpos t ht.1.le
        have h0 := (hasDerivAt_cellD hm hs hs0 (hpos t ht)).sub
          (((((hvd t ht.1.le).sub_const σ).pow 2).const_mul 9).div_const (2 * κ ^ 2))
        have h' : HasDerivAt (fun t => cellD m s t - 9 * (v t - σ) ^ 2 / (2 * κ ^ 2)) _ t := h0
        refine h'.congr_deriv ?_
        have : v t ≠ 0 := by linarith
        push_cast
        field_simp; try ring)
      (fun t ht => by
        have hvt := hvpos t ht.1.le
        have h0 := (hasDerivAt_cellD1 hm hs (hpos t ht)).sub
          ((((hasDerivAt_const t σ).div (hvd t ht.1.le) (by linarith)).const_sub 1).const_mul (3 / κ))
        have h' : HasDerivAt (fun t => cellD1 m s t - 3 / κ * (1 - σ / v t)) _ t := h0
        refine h'.congr_deriv ?_
        have : v t ≠ 0 := by linarith
        field_simp; try ring)
      (by
        have : v 0 = σ := by rw [hv]; simp [sqrt_sq hσ.le]
        simp [cellD_zero hm, this])
      (by
        have : v 0 = σ := by rw [hv]; simp [sqrt_sq hσ.le]
        simp [cellD1_zero hm, this, div_self hσ.ne'])
      (fun t ht => by
        have hvt := hvpos t ht.1.le
        have hge := cellD2_ge hm hs hσ h1 h2 ht.1.le (hpos t ht)
        have hv2 : v t ^ 2 = σ ^ 2 + 2 * κ * t / 3 := by
          rw [hv]; rw [sq_sqrt (by nlinarith [ht.1])]
        have hvp : 0 < v t := by linarith
        have : σ / v t ^ 3 ≤ 1 / (σ ^ 2 + κ * t) := by
          rw [div_le_div_iff₀ (by positivity) (by nlinarith [ht.1])]
          nlinarith [mul_nonneg (sq_nonneg (v t - σ)) (show 0 ≤ v t + σ / 2 by linarith)]
        linarith)
    have h := key (σ * z + κ * z ^ 2 / 6) ⟨hT0, hzT⟩
    have hvz : v (σ * z + κ * z ^ 2 / 6) = σ + κ * z / 3 := by
      rw [hv]
      rw [show σ ^ 2 + 2 * κ * (σ * z + κ * z ^ 2 / 6) / 3 = (σ + κ * z / 3) ^ 2 by ring]
      exact sqrt_sq (by positivity)
    simp only [hvz] at h
    have e : 9 * (σ + κ * z / 3 - σ) ^ 2 / (2 * κ ^ 2) = z ^ 2 / 2 := by field_simp; ring
    linarith

/-- The lower comparison: `D(σ w - w²/4) ≤ w²/2` for `0 ≤ w ≤ 2σ`. -/
theorem cellD_le_sq_half (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) (hs0 : ∑ i, s i = 0) {σ : ℝ}
    (hσ : 0 < σ) (h1 : σ ^ 2 * ∑ i, 1 / m i = 1) {w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 2 * σ) :
    cellD m s (σ * w - w ^ 2 / 4) ≤ w ^ 2 / 2 := by
  have hmσ : ∀ i, σ ^ 2 ≤ m i := by
    intro i
    have hle : σ ^ 2 * (1 / m i) ≤ σ ^ 2 * ∑ j, 1 / m j :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => 1 / m j)
        (fun j _ => (one_div_pos.2 (hm j)).le) (Finset.mem_univ i)) (by positivity)
    rw [h1, mul_one_div, div_le_one (hm i)] at hle
    exact hle
  have hT : ∀ i, 0 ≤ m i + s i * σ ^ 2 := by
    intro i; rcases s_cases hs i with h | h <;> rw [h] <;> nlinarith [hmσ i, hm i]
  have hpos := fun t (ht : t ∈ Ioo (0:ℝ) (σ ^ 2)) => cell_pos hm hs hT ht.1.le ht.2
  have hpos' := fun t (ht : t ∈ Ico (0:ℝ) (σ ^ 2)) => cell_pos hm hs hT ht.1 ht.2
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, ∀ t, v t = √(σ ^ 2 - t) := ⟨_, fun _ => rfl⟩
  have hvp : ∀ t, t < σ ^ 2 → 0 < v t := fun t ht => by rw [hv]; exact sqrt_pos.2 (by linarith)
  have hvd : ∀ t, t < σ ^ 2 → HasDerivAt v (-1 / (2 * v t)) t := by
    intro t ht
    have h0 : HasDerivAt (fun t => σ ^ 2 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (σ ^ 2)
    have h := h0.sqrt (by linarith)
    have e : -1 / (2 * v t) = -1 / (2 * √(σ ^ 2 - t)) := by rw [hv]
    rw [e, funext hv]; exact h
  have hvc : Continuous v := by rw [funext hv]; fun_prop
  have hvle : ∀ t, 0 ≤ t → v t ≤ σ := by
    intro t ht; rw [hv]
    calc √(σ ^ 2 - t) ≤ √(σ ^ 2) := sqrt_le_sqrt (by linarith)
      _ = σ := sqrt_sq hσ.le
  have key := nonneg_of_second_deriv
    (φ := fun t => 2 * (σ - v t) ^ 2 - cellD m s t)
    (φ' := fun t => 2 * (σ - v t) / v t - cellD1 m s t)
    (φ'' := fun t => σ / v t ^ 3 - cellD2 m s t) (T := σ ^ 2)
    ((by fun_prop : Continuous fun t => 2 * (σ - v t) ^ 2).sub (continuous_cellD m s)).continuousOn
    (((continuousOn_const.mul (continuousOn_const.sub hvc.continuousOn)).div hvc.continuousOn
      (fun t ht => (hvp t ht.2).ne')).sub (continuousOn_cellD1 hm hpos'))
    (fun t ht => by
      have hvt := hvp t ht.2
      have h0 := ((((hvd t ht.2).const_sub σ).pow 2).const_mul 2).sub
        (hasDerivAt_cellD hm hs hs0 (hpos t ht))
      have h' : HasDerivAt (fun t => 2 * (σ - v t) ^ 2 - cellD m s t) _ t := h0
      refine h'.congr_deriv ?_
      push_cast
      field_simp; try ring)
    (fun t ht => by
      have hvt := hvp t ht.2
      have h0 := ((((hvd t ht.2).const_sub σ).const_mul 2).div (hvd t ht.2) hvt.ne').sub
        (hasDerivAt_cellD1 hm hs (hpos t ht))
      have h' : HasDerivAt (fun t => 2 * (σ - v t) / v t - cellD1 m s t) _ t := h0
      refine h'.congr_deriv ?_
      field_simp; try ring)
    (by
      have : v 0 = σ := by rw [hv]; simp [sqrt_sq hσ.le]
      simp [cellD_zero hm, this])
    (by
      have : v 0 = σ := by rw [hv]; simp [sqrt_sq hσ.le]
      simp [cellD1_zero hm, this])
    (fun t ht => by
      have hvt := hvp t ht.2
      have hle := cellD2_le hm hs hσ h1 ht.1.le ht.2
      have hv2 : v t ^ 2 = σ ^ 2 - t := by rw [hv]; rw [sq_sqrt (by linarith [ht.2])]
      have : 1 / (σ ^ 2 - t) ≤ σ / v t ^ 3 := by
        rw [← hv2, div_le_div_iff₀ (by positivity) (by positivity)]
        have := hvle t ht.1.le
        nlinarith [pow_pos hvt 2]
      linarith)
  have ht' : σ * w - w ^ 2 / 4 ∈ Icc 0 (σ ^ 2) := ⟨by nlinarith, by nlinarith [sq_nonneg (w - 2 * σ)]⟩
  have h := key _ ht'
  have hvw : v (σ * w - w ^ 2 / 4) = σ - w / 2 := by
    rw [hv]
    rw [show σ ^ 2 - (σ * w - w ^ 2 / 4) = (σ - w / 2) ^ 2 by ring]
    exact sqrt_sq (by linarith)
  simp only [hvw] at h
  have e : 2 * (σ - (σ - w / 2)) ^ 2 = w ^ 2 / 2 := by ring
  linarith

end LeanProofs.OCP.HypergeometricCoupling
