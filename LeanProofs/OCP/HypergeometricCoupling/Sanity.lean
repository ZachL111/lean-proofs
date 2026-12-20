import LeanProofs.OCP.HypergeometricCoupling.Bounds

/-! # Sanity checks and non-vacuity for hypergeometric-coupling -/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set LeanProofs

lemma valid_2_1_1 : ValidTable 2 1 1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

example : hyperPMF 2 1 1 0 = 1 / 2 := by norm_num [hyperPMF, Nat.choose]
example : hyperPMF 2 1 1 1 = 1 / 2 := by norm_num [hyperPMF, Nat.choose]
example : hyperPMF 2 1 1 2 = 0 := by norm_num [hyperPMF]

lemma hyperCDF_2_1_1_zero : hyperCDF 2 1 1 0 = 1 / 2 := by
  norm_num [hyperCDF, hyperPMF, Nat.choose]

example : hyperCDF 2 1 1 1 = 1 := hyperCDF_n valid_2_1_1
example : tableMean 16 4 4 = 1 := by norm_num [tableMean]
example : kappa 16 4 4 = 1 / 4 := by norm_num [kappa, abs_of_pos]
example : sigma 16 4 4 = 3 / 4 := by
  unfold sigma; rw [show ((4:ℕ):ℝ) * ((16:ℕ) - (4:ℕ)) * (4:ℕ) * ((16:ℕ) - (4:ℕ)) / ((16:ℕ):ℝ) ^ 3 =
    (3 / 4) ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
example : tableLo 2 1 1 = 0 := by norm_num [tableLo]
example : tableHi 1 1 = 1 := by norm_num [tableHi]
example : tableD 2 1 1 (1 / 2) = 0 := by norm_num [tableD]

/-- The table `N = 2`, `n = r = 1` satisfies the intersection inequality (hyp). -/
theorem intersection_2_1_1 : IntersectionInequality 2 1 1 := by
  have P := Pos.of_valid valid_2_1_1
  have hm := tableG_strictMonoOn P
  have hG0 := tableG_mean P
  have hμ : tableMean 2 1 1 = 1 / 2 := by norm_num [tableMean]
  have hlo : tableLo 2 1 1 = 0 := by norm_num [tableLo]
  have hhi : tableHi 1 1 = 1 := by norm_num [tableHi]
  rw [hμ] at hG0
  have g0 : tableG 2 1 1 0 < 0 := by
    calc tableG 2 1 1 0 < tableG 2 1 1 (1 / 2) :=
          hm ⟨by rw [hlo], by rw [hhi]; norm_num⟩ ⟨by rw [hlo]; norm_num, by rw [hhi]; norm_num⟩ (by norm_num)
      _ = 0 := hG0
  have g1 : 0 < tableG 2 1 1 1 := by
    calc (0:ℝ) = tableG 2 1 1 (1 / 2) := hG0.symm
      _ < tableG 2 1 1 1 :=
          hm ⟨by rw [hlo]; norm_num, by rw [hhi]; norm_num⟩ ⟨by rw [hlo]; norm_num, by rw [hhi]⟩ (by norm_num)
  have hF1 : hyperCDF 2 1 1 1 = 1 := by have := hyperCDF_n valid_2_1_1; simpa using this
  intro j h1 h2
  rw [hlo] at h1; rw [hhi] at h2
  have hj : j = 0 ∨ j = 1 := by
    have : (0:ℤ) ≤ j := by exact_mod_cast h1
    have : j ≤ (1:ℤ) := by exact_mod_cast h2
    omega
  rcases hj with rfl | rfl
  · simp only [Int.cast_zero, zero_sub]
    rw [hyperCDF_neg 2 1 1 (by norm_num), hyperCDF_2_1_1_zero]
    refine ⟨stdNormalCDF_pos _, ?_⟩
    rw [← stdNormalCDF_zero]; exact stdNormalCDF_strictMono g0
  · simp only [Int.cast_one, sub_self]
    rw [hyperCDF_2_1_1_zero, hF1]
    refine ⟨?_, stdNormalCDF_lt_one _⟩
    rw [← stdNormalCDF_zero]; exact stdNormalCDF_strictMono g1

theorem nonvacuity_theorem_1 : ValidTable 2 1 1 ∧ IntersectionInequality 2 1 1 :=
  ⟨valid_2_1_1, intersection_2_1_1⟩

theorem nonvacuity_lemma_2 : ValidTable 2 1 1 ∧ IntersectionInequality 2 1 1 :=
  ⟨valid_2_1_1, intersection_2_1_1⟩

theorem nonvacuity_lemma_3 : ValidTable 2 1 1 := valid_2_1_1

end LeanProofs.OCP.HypergeometricCoupling
