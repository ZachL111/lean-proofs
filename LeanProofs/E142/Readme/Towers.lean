import LeanProofs.E142.Readme.TowerStatements
import LeanProofs.Common.TowerLogs

/-!
# Front-matter records from the torus towers: numerical parts of `e142/_readme/R2`, `R3`, `R4`

Kernel-checked: `log 2` and `log(216/125)` from `LeanProofs.Common.TowerLogs` (width `< 4·10⁻²¹`), and
`log(216 μ/125) = -log(1 - x)`, `x = 1 - 125/(216 μ) ≈ 0.00313`, from the Taylor sum with 8 terms and the
geometric remainder. Then `log(1/μ) = log(216/125) - log(216 μ/125)`, and the square roots are compared
through their squares.
-/

namespace LeanProofs.E142.Readme

theorem sqrt_mem_of_sq {lo hi y : ℝ} (hlo : 0 ≤ lo) (hhi : 0 < hi) (h1 : lo ^ 2 < y) (h2 : y < hi ^ 2) :
    lo < Real.sqrt y ∧ Real.sqrt y < hi :=
  ⟨(Real.lt_sqrt hlo).2 h1, (Real.sqrt_lt' hhi).2 h2⟩

/-- `log(1/0.580518528100)` to 20 digits. -/
theorem log_inv_mu_bounds :
    (0.543833560868616160454979 : ℝ) < Real.log (1 / 0.580518528100) ∧
      Real.log (1 / 0.580518528100) < 0.543833560868616160458107 := by
  obtain ⟨b1, b2⟩ := log_216_125_bounds
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 - 125 / (216 * 0.580518528100))
    (by norm_num [abs_of_pos]) 8
  rw [log_inv_eq_of_rate (by norm_num)]
  norm_num [Finset.sum_range_succ, abs_of_pos] at h ⊢
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- `log(1/0.58051852769)` to 20 digits. -/
theorem log_inv_lambda_bounds :
    (0.543833561574881301529267 : ℝ) < Real.log (1 / 0.58051852769) ∧
      Real.log (1 / 0.58051852769) < 0.543833561574881301532394 := by
  obtain ⟨b1, b2⟩ := log_216_125_bounds
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 - 125 / (216 * 0.58051852769))
    (by norm_num [abs_of_pos]) 8
  rw [log_inv_eq_of_rate (by norm_num)]
  norm_num [Finset.sum_range_succ, abs_of_pos] at h ⊢
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Record `e142/_readme/R2`. -/
theorem record_R2 : Record_R2 := by
  obtain ⟨l1, l2⟩ := log_inv_mu_bounds
  obtain ⟨t1, t2⟩ := log_two_bounds
  have ht : 0 < Real.log 2 := by linarith
  unfold Record_R2
  apply sqrt_mem_of_sq (by norm_num) (by norm_num)
  · rw [Real.logb, mul_div_assoc', lt_div_iff₀ ht]; nlinarith
  · rw [Real.logb, mul_div_assoc', div_lt_iff₀ ht]; nlinarith

/-- Record `e142/_readme/R3`. -/
theorem record_R3 : Record_R3 := by
  obtain ⟨l1, l2⟩ := log_inv_mu_bounds
  unfold Record_R3
  apply sqrt_mem_of_sq (by norm_num) (by norm_num)
  · nlinarith
  · nlinarith

/-- The numerical half of record `e142/_readme/R4` (the threshold of the two-regime tower). The other half,
the bound on `r_3`, is Theorem 1.1 of two-regime-tower. -/
theorem record_R4_numerics :
    Real.sqrt (8 * Real.logb 2 (1 / 0.58051852769)) < 2.505331885964 ∧
      (2.505331885964 : ℝ) < 2.505331886 ∧
      Real.sqrt (8 * Real.log (1 / 0.58051852769)) < 2.085825615 := by
  obtain ⟨l1, l2⟩ := log_inv_lambda_bounds
  obtain ⟨t1, t2⟩ := log_two_bounds
  have ht : 0 < Real.log 2 := by linarith
  refine ⟨?_, by norm_num, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num), Real.logb, mul_div_assoc', div_lt_iff₀ ht]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

end LeanProofs.E142.Readme
