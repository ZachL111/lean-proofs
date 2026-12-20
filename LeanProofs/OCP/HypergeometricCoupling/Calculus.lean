import LeanProofs.OCP.HypergeometricCoupling.Statements

/-!
# Second-order comparison and the curvature bounds of Section 3

`cellD m s t = Σ_i (m_i + s_i t) log((m_i + s_i t)/m_i)` is the table divergence along a ray from the mean
(`m` the expected cells, `s = η(1,-1,-1,1)`). Here we prove the comparison lemma used twice in Lemma 3
(`f(0) = f'(0) = 0`, `f'' ≥ 0` gives `f ≥ 0`), the derivatives of `cellD`, and the curvature bounds
(Jensen) `1/(σ² + κ t) ≤ D'' ≤ 1/(σ² - t)`.
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set

/-- Comparison: `φ(0) = φ'(0) = 0` and `φ'' ≥ 0` on `(0,T)` give `φ ≥ 0` on `[0,T]`. -/
lemma nonneg_of_second_deriv {φ φ' φ'' : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn φ (Icc 0 T)) (hc' : ContinuousOn φ' (Ico 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt φ (φ' t) t) (hd' : ∀ t ∈ Ioo 0 T, HasDerivAt φ' (φ'' t) t)
    (h0 : φ 0 = 0) (h0' : φ' 0 = 0) (h2 : ∀ t ∈ Ioo 0 T, 0 ≤ φ'' t) :
    ∀ t ∈ Icc 0 T, 0 ≤ φ t := by
  have hm' : MonotoneOn φ' (Ico 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 T) hc'
    · rw [interior_Ico]; exact fun t ht => (hd' t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]; intro t ht; rw [(hd' t ht).deriv]; exact h2 t ht
  have hpos : ∀ t ∈ Ioo 0 T, 0 ≤ φ' t := by
    intro t ht
    rw [← h0']
    exact hm' ⟨le_rfl, ht.1.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
  have hm : MonotoneOn φ (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc
    · rw [interior_Icc]; exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hd t ht).deriv]; exact hpos t ht
  intro t ht
  rw [← h0]
  exact hm ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-- One cell `x ↦ x log(x/m)` is continuous (with `0 log 0 = 0`). -/
lemma continuous_mul_log_div (m : ℝ) : Continuous fun x : ℝ => x * log (x / m) := by
  rcases eq_or_ne m 0 with hm | hm
  · simp only [hm, div_zero, log_zero, mul_zero]; exact continuous_const
  have e : (fun x : ℝ => x * log (x / m)) = fun x => x * log x - x * log m := by
    funext x
    rcases eq_or_ne x 0 with h | h
    · simp [h]
    rw [log_div h hm]; ring
  rw [e]
  exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)

/-- The divergence along a ray: `Σ_i (m_i + s_i t) log((m_i + s_i t)/m_i)`. -/
noncomputable def cellD (m s : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (m i + s i * t) * log ((m i + s i * t) / m i)

/-- Its derivative `Σ_i s_i log((m_i + s_i t)/m_i)` (using `Σ s_i = 0`). -/
noncomputable def cellD1 (m s : Fin 4 → ℝ) (t : ℝ) : ℝ := ∑ i, s i * log ((m i + s i * t) / m i)

/-- Its second derivative `Σ_i 1/(m_i + s_i t)`. -/
noncomputable def cellD2 (m s : Fin 4 → ℝ) (t : ℝ) : ℝ := ∑ i, 1 / (m i + s i * t)

lemma continuous_cellD (m s : Fin 4 → ℝ) : Continuous (cellD m s) := by
  unfold cellD
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact (continuous_mul_log_div (m i)).comp (continuous_const.add (continuous_const.mul continuous_id))

variable {m s : Fin 4 → ℝ}

lemma cellD_zero (hm : ∀ i, 0 < m i) : cellD m s 0 = 0 := by
  unfold cellD; simp [div_self (hm _).ne']

lemma cellD1_zero (hm : ∀ i, 0 < m i) : cellD1 m s 0 = 0 := by
  unfold cellD1; simp [div_self (hm _).ne']

lemma hasDerivAt_cellD (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) (hs0 : ∑ i, s i = 0) {t : ℝ}
    (ht : ∀ i, 0 < m i + s i * t) : HasDerivAt (cellD m s) (cellD1 m s t) t := by
  have hi : ∀ i, HasDerivAt (fun t => (m i + s i * t) * log ((m i + s i * t) / m i))
      (s i * log ((m i + s i * t) / m i) + s i) t := by
    intro i
    have h1 : HasDerivAt (fun t => m i + s i * t) (s i) t := by
      simpa using ((hasDerivAt_id t).const_mul (s i)).const_add (m i)
    have h2 : HasDerivAt (fun t => (m i + s i * t) / m i) (s i / m i) t := h1.div_const _
    have h3 := h2.log (div_pos (ht i) (hm i)).ne'
    have h4 := h1.mul h3
    have e : s i * log ((m i + s i * t) / m i) + (m i + s i * t) * (s i / m i / ((m i + s i * t) / m i)) =
        s i * log ((m i + s i * t) / m i) + s i := by
      field_simp [(ht i).ne', (hm i).ne']
    rw [e] at h4; exact h4
  unfold cellD cellD1
  refine (HasDerivAt.sum (u := Finset.univ) (fun i _ => hi i)).congr_deriv ?_
  rw [Finset.sum_add_distrib, hs0, add_zero]

lemma hasDerivAt_cellD1 (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) {t : ℝ}
    (ht : ∀ i, 0 < m i + s i * t) : HasDerivAt (cellD1 m s) (cellD2 m s t) t := by
  have hi : ∀ i, HasDerivAt (fun t => s i * log ((m i + s i * t) / m i)) (1 / (m i + s i * t)) t := by
    intro i
    have h1 : HasDerivAt (fun t => m i + s i * t) (s i) t := by
      simpa using ((hasDerivAt_id t).const_mul (s i)).const_add (m i)
    have h2 : HasDerivAt (fun t => (m i + s i * t) / m i) (s i / m i) t := h1.div_const _
    have h3 := (h2.log (div_pos (ht i) (hm i)).ne').const_mul (s i)
    have e : s i * (s i / m i / ((m i + s i * t) / m i)) = 1 / (m i + s i * t) := by
      field_simp [(ht i).ne', (hm i).ne']
      nlinarith [hs i]
    rw [e] at h3; exact h3
  unfold cellD1 cellD2
  exact HasDerivAt.sum (u := Finset.univ) (fun i _ => hi i)

lemma continuousOn_cellD1 (hm : ∀ i, 0 < m i) {S : Set ℝ} (hS : ∀ t ∈ S, ∀ i, 0 < m i + s i * t) :
    ContinuousOn (cellD1 m s) S := by
  unfold cellD1
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_const.mul ?_
  refine ContinuousOn.log ?_ (fun t ht => (div_pos (hS t ht i) (hm i)).ne')
  exact ((continuous_const.add (continuous_const.mul continuous_id)).div_const _).continuousOn

/-! ## Curvature bounds -/

lemma weighted_pos (w a : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (ha : ∀ i, 0 < a i) :
    0 < ∑ i, w i * a i := by
  have : ∃ i, 0 < w i := by
    by_contra h; push_neg at h
    have : ∑ i, w i = 0 := Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (hw i))
    linarith
  obtain ⟨j, hj⟩ := this
  calc 0 < w j * a j := mul_pos hj (ha j)
    _ ≤ _ := Finset.single_le_sum (f := fun i => w i * a i) (fun i _ => mul_nonneg (hw i) (ha i).le)
        (Finset.mem_univ j)

/-- Jensen (tangent-line form): for weights `w_i ≥ 0` summing to one and `a_i > 0`,
`Σ w_i / a_i ≥ 1 / Σ w_i a_i`. -/
lemma jensen_inv (w a : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (ha : ∀ i, 0 < a i) :
    1 / ∑ i, w i * a i ≤ ∑ i, w i / a i := by
  set A := ∑ i, w i * a i with hA
  have hApos : 0 < A := weighted_pos w a hw hw1 ha
  have key : ∀ i, w i * (2 / A - a i / A ^ 2) ≤ w i / a i := by
    intro i
    have h : 2 / A - a i / A ^ 2 ≤ 1 / a i := by
      rw [div_sub_div _ _ hApos.ne' (by positivity), div_le_div_iff₀ (by positivity) (ha i)]
      nlinarith [sq_nonneg (A - a i), ha i, hApos]
    calc w i * (2 / A - a i / A ^ 2) ≤ w i * (1 / a i) := mul_le_mul_of_nonneg_left h (hw i)
      _ = w i / a i := by ring
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  have e : ∑ i, w i * (2 / A - a i / A ^ 2) = 1 / A := by
    have : ∑ i, w i * (2 / A - a i / A ^ 2) = (∑ i, w i) * (2 / A) - (∑ i, w i * a i) / A ^ 2 := by
      rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this, hw1, ← hA]; field_simp; ring
  linarith

/-- Lower curvature bound (Jensen, inequality "jensen" of the paper). Assumes `σ² Σ 1/m_i = 1` and
`σ⁴ Σ s_i/m_i² ≤ κ`. -/
lemma cellD2_ge (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) {σ κ t : ℝ} (hσ : 0 < σ)
    (h1 : σ ^ 2 * ∑ i, 1 / m i = 1) (h2 : σ ^ 4 * ∑ i, s i / m i ^ 2 ≤ κ) (ht0 : 0 ≤ t)
    (ht : ∀ i, 0 < m i + s i * t) : 1 / (σ ^ 2 + κ * t) ≤ cellD2 m s t := by
  set w : Fin 4 → ℝ := fun i => σ ^ 2 / m i
  set a : Fin 4 → ℝ := fun i => 1 + s i * t / m i
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (by positivity) (hm i).le
  have hw1 : ∑ i, w i = 1 := by
    rw [← h1, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp only [w]; ring
  have ha : ∀ i, 0 < a i := by
    intro i; have := ht i
    simp only [a]
    have e : 1 + s i * t / m i = (m i + s i * t) / m i := by field_simp [(hm i).ne']
    rw [e]; exact div_pos this (hm i)
  have hj := jensen_inv w a hw hw1 ha
  have eA : ∑ i, w i * a i = 1 + t * (σ ^ 2 * ∑ i, s i / m i ^ 2) := by
    simp only [w, a]
    rw [Finset.mul_sum, Finset.mul_sum]
    have : ∑ i, σ ^ 2 / m i * (1 + s i * t / m i) = ∑ i, σ ^ 2 / m i + ∑ i, t * (σ ^ 2 * (s i / m i ^ 2)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
      field_simp [(hm i).ne']
    rw [this, hw1]
  have eS : ∑ i, w i / a i = σ ^ 2 * cellD2 m s t := by
    unfold cellD2; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    simp only [w, a]
    have := ht i
    field_simp [(hm i).ne', this.ne']
  rw [eA, eS] at hj
  have hApos : 0 < 1 + t * (σ ^ 2 * ∑ i, s i / m i ^ 2) := by
    rw [← eA]; exact weighted_pos w a hw hw1 ha
  -- 1/(σ² + κ t) ≤ 1/(σ² (1 + t σ² S)) ≤ cellD2
  have hle : σ ^ 2 * (1 + t * (σ ^ 2 * ∑ i, s i / m i ^ 2)) ≤ σ ^ 2 + κ * t := by
    have := mul_le_mul_of_nonneg_left h2 ht0
    nlinarith
  have hσ2 : 0 < σ ^ 2 := by positivity
  calc 1 / (σ ^ 2 + κ * t) ≤ 1 / (σ ^ 2 * (1 + t * (σ ^ 2 * ∑ i, s i / m i ^ 2))) :=
        one_div_le_one_div_of_le (mul_pos hσ2 hApos) hle
    _ = (1 / (1 + t * (σ ^ 2 * ∑ i, s i / m i ^ 2))) / σ ^ 2 := by field_simp
    _ ≤ (σ ^ 2 * cellD2 m s t) / σ ^ 2 := div_le_div_of_nonneg_right hj hσ2.le
    _ = cellD2 m s t := by field_simp

/-- Upper curvature bound (inequality "uppercurv"): for `0 ≤ t < σ²`, `D'' ≤ 1/(σ² - t)`. -/
lemma cellD2_le (hm : ∀ i, 0 < m i) (hs : ∀ i, s i ^ 2 = 1) {σ t : ℝ} (hσ : 0 < σ)
    (h1 : σ ^ 2 * ∑ i, 1 / m i = 1) (ht0 : 0 ≤ t) (ht : t < σ ^ 2) :
    cellD2 m s t ≤ 1 / (σ ^ 2 - t) := by
  have hmσ : ∀ i, σ ^ 2 ≤ m i := by
    intro i
    have hle : σ ^ 2 * (1 / m i) ≤ σ ^ 2 * ∑ j, 1 / m j :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => 1 / m j)
        (fun j _ => (one_div_pos.2 (hm j)).le) (Finset.mem_univ i)) (by positivity)
    rw [h1, mul_one_div, div_le_one (hm i)] at hle
    exact hle
  have hsi : ∀ i, -1 ≤ s i := by intro i; nlinarith [hs i, sq_nonneg (s i + 1)]
  have key : ∀ i, 1 / (m i + s i * t) ≤ (1 / m i) * (σ ^ 2 / (σ ^ 2 - t)) := by
    intro i
    have hpos : 0 < m i - t := by linarith [hmσ i]
    have hge : m i - t ≤ m i + s i * t := by nlinarith [hsi i]
    have h' : 1 / (m i + s i * t) ≤ 1 / (m i - t) := one_div_le_one_div_of_le hpos hge
    refine h'.trans ?_
    rw [div_le_iff₀ hpos]
    have hm' := hm i
    have hd : 0 < σ ^ 2 - t := by linarith
    rw [show 1 / m i * (σ ^ 2 / (σ ^ 2 - t)) * (m i - t) = (σ ^ 2 * (m i - t)) / (m i * (σ ^ 2 - t)) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hmσ i]
  unfold cellD2
  calc ∑ i, 1 / (m i + s i * t) ≤ ∑ i, (1 / m i) * (σ ^ 2 / (σ ^ 2 - t)) := Finset.sum_le_sum (fun i _ => key i)
    _ = (σ ^ 2 * ∑ i, 1 / m i) / (σ ^ 2 - t) := by rw [← Finset.sum_mul]; ring
    _ = 1 / (σ ^ 2 - t) := by rw [h1]

end LeanProofs.OCP.HypergeometricCoupling
