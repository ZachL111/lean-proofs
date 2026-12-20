import LeanProofs.OCP.HypergeometricCoupling.Comparison

/-!
# The table along the two rays from the mean (Section 3 of the paper)

Expected cells `m = (nr, ns, qr, qs)/N`, directions `s₊ = (1,-1,-1,1)`, `s₋ = -s₊`.
`D(μ + t) = cellD m s₊ t`, `D(μ - t) = cellD m s₋ t`, `σ² Σ 1/m_i = 1`,
`σ⁴ Σ s_i/m_i² = ±(N-2n)(N-2r)/N² ≤ κ`.
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set LeanProofs

/-- Expected cells. -/
noncomputable def mcell (N n r : ℕ) : Fin 4 → ℝ :=
  ![(n : ℝ) * r / N, (n : ℝ) * (N - r) / N, ((N : ℝ) - n) * r / N, ((N : ℝ) - n) * (N - r) / N]

/-- Direction `s₊ = (1, -1, -1, 1)`. -/
def splus : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- Direction `s₋ = (-1, 1, 1, -1)`. -/
def sminus : Fin 4 → ℝ := ![-1, 1, 1, -1]

lemma splus_sq : ∀ i, splus i ^ 2 = 1 := by
  intro i; fin_cases i <;> simp [splus]
lemma sminus_sq : ∀ i, sminus i ^ 2 = 1 := by
  intro i; fin_cases i <;> simp [sminus]
lemma splus_sum : ∑ i, splus i = 0 := by simp [splus, Fin.sum_univ_four]
lemma sminus_sum : ∑ i, sminus i = 0 := by simp [sminus, Fin.sum_univ_four]

variable {N n r : ℕ}

structure Pos (N n r : ℕ) : Prop where
  hn : (0:ℝ) < n
  hq : (0:ℝ) < (N:ℝ) - n
  hr : (0:ℝ) < r
  hs : (0:ℝ) < (N:ℝ) - r
  hN : (0:ℝ) < N

lemma Pos.of_valid (h : ValidTable N n r) : Pos N n r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by exact_mod_cast h1, ?_, by exact_mod_cast h3, ?_, by exact_mod_cast (h1.trans h2)⟩
  · have : (n:ℝ) < N := by exact_mod_cast h2
    linarith
  · have : (r:ℝ) < N := by exact_mod_cast h4
    linarith

lemma mcell_pos (h : Pos N n r) : ∀ i, 0 < mcell N n r i := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  intro i; fin_cases i <;> simp [mcell] <;> positivity

lemma sigma_sq (h : Pos N n r) :
    sigma N n r ^ 2 = (n : ℝ) * (N - n) * r * (N - r) / (N : ℝ) ^ 3 := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  unfold sigma; rw [sq_sqrt (by positivity)]

lemma sigma_pos (h : Pos N n r) : 0 < sigma N n r := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  unfold sigma; apply sqrt_pos.2; positivity

lemma sigma_sum_inv (h : Pos N n r) : sigma N n r ^ 2 * ∑ i, 1 / mcell N n r i = 1 := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  rw [sigma_sq h]
  have := h.hq.ne'; have := h.hs.ne'
  simp [mcell, Fin.sum_univ_four]
  field_simp
  ring

lemma sigma_sum_sq (h : Pos N n r) (s : Fin 4 → ℝ) (hs : s = splus ∨ s = sminus) :
    sigma N n r ^ 4 * ∑ i, s i / mcell N n r i ^ 2 ≤ kappa N n r := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  have e4 : sigma N n r ^ 4 = (sigma N n r ^ 2) ^ 2 := by ring
  have key : sigma N n r ^ 4 * ∑ i, splus i / mcell N n r i ^ 2 =
      ((N : ℝ) - 2 * n) * ((N : ℝ) - 2 * r) / (N : ℝ) ^ 2 := by
    rw [e4, sigma_sq h]
    have := h.hq.ne'; have := h.hs.ne'
    simp [mcell, splus, Fin.sum_univ_four]
    field_simp
    ring
  have hk : ((N : ℝ) - 2 * n) * ((N : ℝ) - 2 * r) / (N : ℝ) ^ 2 ≤ kappa N n r ∧
      -(((N : ℝ) - 2 * n) * ((N : ℝ) - 2 * r) / (N : ℝ) ^ 2) ≤ kappa N n r := by
    unfold kappa
    constructor
    · exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) (by positivity)
  rcases hs with rfl | rfl
  · rw [key]; exact hk.1
  · have : ∑ i, sminus i / mcell N n r i ^ 2 = -∑ i, splus i / mcell N n r i ^ 2 := by
      simp [sminus, splus, Fin.sum_univ_four]; ring
    rw [this, mul_neg, key]; exact hk.2

lemma kappa_nonneg : 0 ≤ kappa N n r := by unfold kappa; positivity

lemma tableD_plus (h : Pos N n r) (t : ℝ) :
    tableD N n r (tableMean N n r + t) = cellD (mcell N n r) splus t := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  unfold tableD cellD tableMean
  simp only [mcell, splus, Fin.sum_univ_four]
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have e2 : (n : ℝ) - (n * r / N + t) = n * (N - r) / N + -1 * t := by field_simp; try ring
  have e3 : (r : ℝ) - (n * r / N + t) = (N - n) * r / N + -1 * t := by field_simp; try ring
  have e4 : (N : ℝ) - n - r + (n * r / N + t) = (N - n) * (N - r) / N + 1 * t := by field_simp; try ring
  rw [e2, e3, e4, one_mul]

lemma tableD_minus (h : Pos N n r) (t : ℝ) :
    tableD N n r (tableMean N n r - t) = cellD (mcell N n r) sminus t := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  unfold tableD cellD tableMean
  simp only [mcell, sminus, Fin.sum_univ_four]
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have e1 : (n : ℝ) * r / N - t = n * r / N + -1 * t := by ring
  have e2 : (n : ℝ) - (n * r / N + -1 * t) = n * (N - r) / N + 1 * t := by field_simp; try ring
  have e3 : (r : ℝ) - (n * r / N + -1 * t) = (N - n) * r / N + 1 * t := by field_simp; try ring
  have e4 : (N : ℝ) - n - r + (n * r / N + -1 * t) = (N - n) * (N - r) / N + -1 * t := by field_simp; try ring
  rw [e1, e2, e3, e4]

/-- The upper end of the support is `μ + T₊` with all cells nonnegative there. -/
lemma hi_cells (h : Pos N n r) : ∀ i, 0 ≤ mcell N n r i + splus i * (tableHi n r - tableMean N n r) := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  have h1 : tableHi n r ≤ n := min_le_left _ _
  have h2 : tableHi n r ≤ r := min_le_right _ _
  have h3 : (0:ℝ) ≤ tableHi n r := le_min h.hn.le h.hr.le
  intro i; fin_cases i <;> simp [mcell, splus, tableMean]
  · have : (0:ℝ) ≤ n * r / N := by positivity
    linarith
  · have e : (n : ℝ) * (N - r) / N - (tableHi n r - n * r / N) = n - tableHi n r := by field_simp; try ring
    linarith
  · have e : ((N : ℝ) - n) * r / N - (tableHi n r - n * r / N) = r - tableHi n r := by field_simp; try ring
    linarith
  · have e : ((N : ℝ) - n) * (N - r) / N + (tableHi n r - n * r / N) = N - n - r + tableHi n r := by
      field_simp; ring
    have : (0:ℝ) ≤ N - n - r + tableHi n r := by
      rcases min_choice (n : ℝ) r with h' | h' <;> rw [tableHi, h'] <;> linarith
    linarith

lemma lo_cells (h : Pos N n r) : ∀ i, 0 ≤ mcell N n r i + sminus i * (tableMean N n r - tableLo N n r) := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  have h1 : 0 ≤ tableLo N n r := le_max_left _ _
  have h2 : (n:ℝ) + r - N ≤ tableLo N n r := le_max_right _ _
  have h3 : tableLo N n r ≤ n ∧ tableLo N n r ≤ r := by
    constructor <;> (apply max_le <;> linarith)
  intro i; fin_cases i <;> simp [mcell, sminus, tableMean]
  · linarith
  · have e : (n : ℝ) * (N - r) / N + (n * r / N - tableLo N n r) = n - tableLo N n r := by field_simp; try ring
    linarith [h3.1]
  · have e : ((N : ℝ) - n) * r / N + (n * r / N - tableLo N n r) = r - tableLo N n r := by field_simp; try ring
    linarith [h3.2]
  · have e : ((N : ℝ) - n) * (N - r) / N - (n * r / N - tableLo N n r) = N - n - r + tableLo N n r := by
      field_simp; ring
    linarith

lemma lo_lt_mean (h : Pos N n r) : tableLo N n r < tableMean N n r := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  unfold tableLo tableMean
  apply max_lt (by positivity)
  rw [lt_div_iff₀ h.hN]; nlinarith

lemma mean_lt_hi (h : Pos N n r) : tableMean N n r < tableHi n r := by
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  unfold tableHi tableMean
  apply lt_min
  · rw [div_lt_iff₀ h.hN]; nlinarith
  · rw [div_lt_iff₀ h.hN]; nlinarith

/-- `σ² ≤ m_i`, so both rays reach at least `σ²`. -/
lemma sigma_sq_le_mcell (h : Pos N n r) : ∀ i, sigma N n r ^ 2 ≤ mcell N n r i := by
  intro i
  have hm := mcell_pos h
  have h1 := sigma_sum_inv h
  have hle : sigma N n r ^ 2 * (1 / mcell N n r i) ≤ sigma N n r ^ 2 * ∑ j, 1 / mcell N n r j :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => 1 / mcell N n r j)
      (fun j _ => (one_div_pos.2 (hm j)).le) (Finset.mem_univ i)) (by positivity)
  rw [h1, mul_one_div, div_le_one (hm i)] at hle
  exact hle

lemma sigma_sq_le_hi (h : Pos N n r) : sigma N n r ^ 2 ≤ tableHi n r - tableMean N n r := by
  have := sigma_sq_le_mcell h 1; have := sigma_sq_le_mcell h 2
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  simp [mcell] at *
  unfold tableHi tableMean
  rcases min_choice (n : ℝ) r with h' | h' <;> rw [h']
  · have e : (n : ℝ) - n * r / N = n * (N - r) / N := by field_simp; try ring
    linarith
  · have e : (r : ℝ) - n * r / N = (N - n) * r / N := by field_simp; try ring
    linarith

lemma sigma_sq_le_lo (h : Pos N n r) : sigma N n r ^ 2 ≤ tableMean N n r - tableLo N n r := by
  have := sigma_sq_le_mcell h 0; have := sigma_sq_le_mcell h 3
  have := h.hn; have := h.hq; have := h.hr; have := h.hs; have := h.hN
  simp [mcell] at *
  unfold tableLo tableMean
  rcases max_choice 0 ((n : ℝ) + r - N) with h' | h' <;> rw [h']
  · linarith
  · have e : (n : ℝ) * r / N - (n + r - N) = (N - n) * (N - r) / N := by field_simp; try ring
    linarith

end LeanProofs.OCP.HypergeometricCoupling
