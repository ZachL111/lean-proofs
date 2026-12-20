import LeanProofs.E142.RankSaving.Statements
import LeanProofs.E142.RepeatedSmoothing.Statements


namespace LeanProofs.E142.RankSaving

/-- `r_3(n) ≤ n - 1` for `n ≥ 3`: `{1, ..., n}` contains the progression `1, 2, 3`. -/
theorem r_three_le_pred {n : ℕ} (hn : 3 ≤ n) : LeanProofs.r 3 n ≤ n - 1 := by
  obtain ⟨S, hS, hfree, hcard⟩ := LeanProofs.exists_card_eq_r 3 n
  by_contra hcon
  have hle := LeanProofs.r_le 3 n
  have heq : LeanProofs.r 3 n = n := by omega
  have hSeq : S = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le hS
    rw [Nat.card_Icc, hcard, heq]; omega
  apply (LeanProofs.not_isAPOfLengthFree_iff (s := (S : Set ℕ)) (k := 3) (by norm_num)).2 _ hfree
  refine ⟨1, 1, one_ne_zero, fun i hi => ?_⟩
  rw [hSeq, Finset.coe_Icc, Set.mem_Icc]
  constructor <;> omega

theorem theorem_A_of_rs (h : LeanProofs.E142.RepeatedSmoothing.Theorem_1) : Theorem_A := by
  obtain ⟨c, hc, N₀, hN⟩ := h (1 / 12) (by norm_num) (by norm_num)
  have he : (1 : ℝ) / 4 - 1 / 12 = 1 / 6 := by norm_num
  rw [he] at hN
  set N₁ : ℕ := max N₀ 3
  have hN₁ : (3 : ℝ) ≤ N₁ := by exact_mod_cast le_max_right N₀ 3
  have hlogN₁ : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by linarith)
  set L₀ : ℝ := Real.log (N₁ : ℝ) ^ ((1 : ℝ) / 6)
  have hL₀ : 0 < L₀ := Real.rpow_pos_of_pos hlogN₁ _
  have hq0 : 0 < 1 - 1 / (N₁ : ℝ) := by
    have : 1 / (N₁ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hq1 : 1 - 1 / (N₁ : ℝ) < 1 := by
    have : 0 < 1 / (N₁ : ℝ) := by positivity
    linarith
  set c₀ : ℝ := -Real.log (1 - 1 / (N₁ : ℝ)) / L₀
  have hc₀ : 0 < c₀ := div_pos (neg_pos.2 (Real.log_neg hq0 hq1)) hL₀
  refine ⟨min c c₀, lt_min hc hc₀, fun n hn => ?_⟩
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hpow0 : 0 ≤ Real.log (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hlogn _
  by_cases hbig : N₀ ≤ n
  · refine (hN n hbig).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    have : min c c₀ * Real.log (n : ℝ) ^ ((1 : ℝ) / 6) ≤ c * Real.log (n : ℝ) ^ ((1 : ℝ) / 6) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hpow0
    linarith
  · have hnN₁ : (n : ℝ) ≤ N₁ := by exact_mod_cast (show n ≤ N₁ by omega)
    have hr : (LeanProofs.r 3 n : ℝ) ≤ (n : ℝ) - 1 := by
      have := r_three_le_pred hn
      have h1 : (LeanProofs.r 3 n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
      exact h1
    refine hr.trans ?_
    -- `exp(-c' (log n)^{1/6}) ≥ exp(-c₀ L₀) = 1 - 1/N₁ ≥ 1 - 1/n`
    have hpowle : Real.log (n : ℝ) ^ ((1 : ℝ) / 6) ≤ L₀ :=
      Real.rpow_le_rpow hlogn (Real.log_le_log (by linarith) hnN₁) (by norm_num)
    have h1 : min c c₀ * Real.log (n : ℝ) ^ ((1 : ℝ) / 6) ≤ c₀ * L₀ :=
      mul_le_mul (min_le_right _ _) hpowle hpow0 hc₀.le
    have h2 : c₀ * L₀ = -Real.log (1 - 1 / (N₁ : ℝ)) := by
      simp only [c₀]; field_simp
    have h3 : 1 - 1 / (N₁ : ℝ) ≤ Real.exp (-min c c₀ * Real.log (n : ℝ) ^ ((1 : ℝ) / 6)) := by
      calc 1 - 1 / (N₁ : ℝ) = Real.exp (Real.log (1 - 1 / (N₁ : ℝ))) := (Real.exp_log hq0).symm
        _ ≤ _ := Real.exp_le_exp.2 (by rw [neg_mul]; linarith)
    have h4 : 1 - 1 / (n : ℝ) ≤ 1 - 1 / (N₁ : ℝ) := by
      have : 1 / (N₁ : ℝ) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by linarith) hnN₁
      linarith
    have hnpos : (0 : ℝ) < n := by linarith
    calc (n : ℝ) - 1 = n * (1 - 1 / (n : ℝ)) := by field_simp
      _ ≤ n * Real.exp (-min c c₀ * Real.log (n : ℝ) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left (h4.trans h3) hnpos.le

end LeanProofs.E142.RankSaving
