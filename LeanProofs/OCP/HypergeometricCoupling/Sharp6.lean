import LeanProofs.OCP.HypergeometricCoupling.Bounds

/-!
# Sharpness of the coefficient `1/6` (paper, Section 4, first part)

The paper takes `N` through multiples of 16, `n = r = N/4` (so `μ = N/16`, `κ = 1/4`, `σ² = 9N/256`),
`j = μ + t` and `y = G(j)` (so `X(y) = j` by (hyp)), and a Taylor expansion of `D` with `t = ⌊σ^{3/2}⌋`.
We use the same tables (`N = 16K`) and the same `y = G(j)`, but replace the Taylor expansion by the comparison
`D ≤ B_{κ'}` for any fixed `κ' < κ` on `t ≤ εK` (second-derivative comparison, as in Lemma 3), with
`t = ⌊εK⌋`. This gives `t - σ y ≥ κ' y²/6`, which is what the limit statement needs.
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set LeanProofs

variable {m s : Fin 4 → ℝ}

/-- `1/(m + s t) = 1/m - s t/m² + t²/(m² (m + s t))` for `s = ±1`. -/
lemma inv_expand {m s t : ℝ} (hm : 0 < m) (hs : s = 1 ∨ s = -1) (hpos : 0 < m + s * t) :
    1 / (m + s * t) = 1 / m - s * t / m ^ 2 + t ^ 2 / (m ^ 2 * (m + s * t)) := by
  rcases hs with rfl | rfl
  · have h0 : m + t ≠ 0 := by linarith
    simp only [one_mul]
    field_simp
    ring
  · have h0 : m - t ≠ 0 := by linarith
    simp only [neg_one_mul, ← sub_eq_add_neg, neg_mul, one_mul, sub_neg_eq_add]
    field_simp
    ring

/-- Upper comparison `D ≤ B_{κ'}` near the mean. -/
theorem cellD_le_Bplus (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) (hs0 : ∑ i, s i = 0)
    {σ κ κ' M T1 : ℝ} (hσ : 0 < σ) (hκ' : 0 < κ') (h1 : σ ^ 2 * ∑ i, 1 / m i = 1)
    (h2 : σ ^ 4 * ∑ i, s i / m i ^ 2 = κ) (hmM : ∀ i, M ≤ m i) (hT1 : 0 ≤ T1) (hT1M : T1 < M)
    (hgap : 4 * T1 / (M ^ 2 * (M - T1)) ≤ (κ - κ') / σ ^ 4) {t : ℝ} (ht : t ∈ Icc 0 T1) :
    cellD m s t ≤ 9 * (√(σ ^ 2 + 2 * κ' * t / 3) - σ) ^ 2 / (2 * κ' ^ 2) := by
  have hM : 0 < M := lt_of_le_of_lt hT1 hT1M
  have hTc : ∀ i, 0 ≤ m i + s i * T1 := by
    intro i; rcases s_cases hs i with h | h <;> rw [h] <;> nlinarith [hmM i]
  have hpos := fun t (ht : t ∈ Ioo (0:ℝ) T1) => cell_pos hm hs hTc ht.1.le ht.2
  have hpos' := fun t (ht : t ∈ Ico (0:ℝ) T1) => cell_pos hm hs hTc ht.1 ht.2
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, ∀ t, v t = √(σ ^ 2 + 2 * κ' * t / 3) := ⟨_, fun _ => rfl⟩
  have hvpos : ∀ t, 0 ≤ t → σ ≤ v t := by
    intro t ht; rw [hv]
    calc σ = √(σ ^ 2) := (sqrt_sq hσ.le).symm
      _ ≤ _ := sqrt_le_sqrt (by nlinarith)
  have hvd : ∀ t, 0 ≤ t → HasDerivAt v (κ' / (3 * v t)) t := by
    intro t ht
    have h0 : HasDerivAt (fun t => σ ^ 2 + 2 * κ' * t / 3) (2 * κ' / 3) t := by
      have := (((hasDerivAt_id t).const_mul (2 * κ')).div_const 3).const_add (σ ^ 2)
      refine this.congr_deriv ?_; simp
    have h := h0.sqrt (by positivity)
    have hfun : v = fun t => √(σ ^ 2 + 2 * κ' * t / 3) := funext hv
    have hvt := hvpos t ht
    have e : κ' / (3 * v t) = 2 * κ' / 3 / (2 * √(σ ^ 2 + 2 * κ' * t / 3)) := by
      rw [← hv t]; have : v t ≠ 0 := by linarith
      field_simp; try ring
    rw [e, hfun]; exact h
  have hvc : Continuous v := by rw [funext hv]; fun_prop
  have key := nonneg_of_second_deriv
    (φ := fun t => 9 * (v t - σ) ^ 2 / (2 * κ' ^ 2) - cellD m s t)
    (φ' := fun t => 3 / κ' * (1 - σ / v t) - cellD1 m s t)
    (φ'' := fun t => σ / v t ^ 3 - cellD2 m s t) (T := T1)
    ((by fun_prop : Continuous fun t => 9 * (v t - σ) ^ 2 / (2 * κ' ^ 2)).sub (continuous_cellD m s)).continuousOn
    ((continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_const.div hvc.continuousOn (fun t ht => by
          have := hvpos t ht.1; linarith)))).sub (continuousOn_cellD1 hm hpos'))
    (fun t ht => by
      have hvt := hvpos t ht.1.le
      have h0 := ((((((hvd t ht.1.le).sub_const σ).pow 2).const_mul 9).div_const (2 * κ' ^ 2))).sub
        (hasDerivAt_cellD hm hs hs0 (hpos t ht))
      have h' : HasDerivAt (fun t => 9 * (v t - σ) ^ 2 / (2 * κ' ^ 2) - cellD m s t) _ t := h0
      refine h'.congr_deriv ?_
      have : v t ≠ 0 := by linarith
      push_cast
      field_simp; try ring)
    (fun t ht => by
      have hvt := hvpos t ht.1.le
      have h0 := ((((hasDerivAt_const t σ).div (hvd t ht.1.le) (by linarith)).const_sub 1).const_mul
        (3 / κ')).sub (hasDerivAt_cellD1 hm hs (hpos t ht))
      have h' : HasDerivAt (fun t => 3 / κ' * (1 - σ / v t) - cellD1 m s t) _ t := h0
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
      have hvp : 0 < v t := by linarith
      have hv2 : v t ^ 2 = σ ^ 2 + 2 * κ' * t / 3 := by rw [hv, sq_sqrt (by nlinarith [ht.1])]
      -- cellD2 ≤ 1/σ² - κ' t/σ⁴
      have hexp : cellD2 m s t = ∑ i, 1 / m i - t * ∑ i, s i / m i ^ 2 +
          ∑ i, t ^ 2 / (m i ^ 2 * (m i + s i * t)) := by
        unfold cellD2
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [inv_expand (hm i) (s_cases hs i) (hpos t ht i)]; ring
      have hrem : ∑ i, t ^ 2 / (m i ^ 2 * (m i + s i * t)) ≤ 4 * (t ^ 2 / (M ^ 2 * (M - t))) := by
        have hb : ∀ i, t ^ 2 / (m i ^ 2 * (m i + s i * t)) ≤ t ^ 2 / (M ^ 2 * (M - t)) := by
          intro i
          have hMt : 0 < M - t := by linarith [ht.2]
          have hge : M - t ≤ m i + s i * t := by
            rcases s_cases hs i with h | h <;> rw [h] <;> nlinarith [hmM i, ht.1]
          apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ hM.le (hmM i) 2) hge hMt.le (by positivity)
        calc _ ≤ ∑ _i : Fin 4, t ^ 2 / (M ^ 2 * (M - t)) := Finset.sum_le_sum (fun i _ => hb i)
          _ = _ := by simp; try ring
      have hS1 : ∑ i, 1 / m i = 1 / σ ^ 2 := by
        rw [eq_div_iff (by positivity), mul_comm]; exact h1
      have hS2 : ∑ i, s i / m i ^ 2 = κ / σ ^ 4 := by
        rw [eq_div_iff (by positivity), mul_comm]; exact h2
      have hgap' : 4 * (t ^ 2 / (M ^ 2 * (M - t))) ≤ t * ((κ - κ') / σ ^ 4) := by
        have hMt : 0 < M - t := by linarith [ht.2]
        have h4 : 4 * t / (M ^ 2 * (M - t)) ≤ 4 * T1 / (M ^ 2 * (M - T1)) := by
          have hMT : 0 < M - T1 := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : t * (M - T1) ≤ T1 * (M - t) := by nlinarith [ht.2, ht.1]
          nlinarith [sq_nonneg M]
        have := mul_le_mul_of_nonneg_left (h4.trans hgap) ht.1.le
        calc 4 * (t ^ 2 / (M ^ 2 * (M - t))) = t * (4 * t / (M ^ 2 * (M - t))) := by ring
          _ ≤ _ := this
      have hD2 : cellD2 m s t ≤ 1 / σ ^ 2 - κ' * t / σ ^ 4 := by
        rw [hexp, hS1, hS2]
        have : 1 / σ ^ 2 - t * (κ / σ ^ 4) + t * ((κ - κ') / σ ^ 4) = 1 / σ ^ 2 - κ' * t / σ ^ 4 := by ring
        linarith
      -- σ/v³ ≥ 1/σ² - κ' t/σ⁴, i.e. 3v⁵ - 5σ²v³ + 2σ⁵ ≥ 0
      have hB : 1 / σ ^ 2 - κ' * t / σ ^ 4 ≤ σ / v t ^ 3 := by
        have e : 1 / σ ^ 2 - κ' * t / σ ^ 4 = (5 * σ ^ 2 - 3 * v t ^ 2) / (2 * σ ^ 4) := by
          rw [hv2]; field_simp; ring
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : 0 ≤ (v t - σ) ^ 2 * (3 * v t ^ 3 + 6 * σ * v t ^ 2 + 4 * σ ^ 2 * v t + 2 * σ ^ 3) := by
          positivity
        nlinarith [hfac]
      linarith)
  have h := key t ht
  have hvt := hv t
  rw [hvt] at h
  linarith

end LeanProofs.OCP.HypergeometricCoupling
