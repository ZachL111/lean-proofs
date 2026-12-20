import LeanProofs.E142.Readme.Statements
import LeanProofs.E142.FiveTerms.Main
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# Front-matter records from the paper five-terms: `e142/_readme/R10` and `e142/_readme/R6`

- `record_R10`: Theorem 1 of five-terms (`FiveTerms.theorem_1`) with `(aL)^{1/3} = a^{1/3} L^{1/3}`, and the
  six-term bound by inclusion.
- `coeff_bounds`: `5.0179607 < 6 (lg(3/2))^{1/3} < 5.0179608` (kernel-checked: `ln(9/8)` from the Taylor
  remainder `Real.abs_log_sub_add_sum_range_le` with 8 terms, `ln 2` from `Real.log_two_gt_d9`/`lt_d9`,
  `ln(3/2) = (ln 2 + ln(9/8))/2`, then cubes). This also confirms the value 5.0179607... of the abstract.
- `coeffDonahue_bounds`: `5.4195965 ≤ 6 (lg(5/3))^{1/3} < 5.4195975` (kernel-checked the same way:
  `ln(6/5)` from the Taylor remainder with 12 terms, `ln(5/3) = ln 2 - ln(6/5)`, then cubes). This is only the
  arithmetic of the number COMPARISON.md quotes for Donahue's construction (ruling R4), not his bound.
- `volume_alphabet`, `tendsto_alphabet`: the alphabet `X_η` has measure `2/3 - 2η → 2/3`.
-/

namespace LeanProofs.E142.Readme

open MeasureTheory LeanProofs.E142.FiveTerms

theorem log_nine_eighths_bounds :
    (0.1177830324 : ℝ) < Real.log (9 / 8) ∧ Real.log (9 / 8) < 0.1177830383 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 9) (by norm_num [abs_of_pos]) 8
  have e : Real.log (1 - 1 / 9) = - Real.log (9 / 8) := by
    rw [show (1 : ℝ) - 1 / 9 = (9 / 8)⁻¹ by norm_num, Real.log_inv]
  rw [e] at h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem lg_three_halves_bounds :
    (0.584962497 : ℝ) < Real.logb 2 (3 / 2) ∧ Real.logb 2 (3 / 2) < 0.584962504 := by
  obtain ⟨l1, l2⟩ := log_nine_eighths_bounds
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  have e : Real.log (3 / 2) = (Real.log 2 + Real.log (9 / 8)) / 2 := by
    have h1 : Real.log (9 / 4) = 2 * Real.log (3 / 2) := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2 : Real.log (9 / 4) = Real.log 2 + Real.log (9 / 8) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hl2 : 0 < Real.log 2 := by linarith
  rw [Real.logb, e, div_div]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem coeff_bounds :
    (5.0179607 : ℝ) < 6 * Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) ∧
      6 * Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) < 5.0179608 := by
  obtain ⟨a1, a2⟩ := lg_three_halves_bounds
  have ha0 : (0 : ℝ) ≤ Real.logb 2 (3 / 2) := by linarith
  have key : ∀ y : ℝ, 0 ≤ y → (y ^ 3) ^ (1 / 3 : ℝ) = y := fun y hy => by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast hy (by norm_num)
  constructor
  · have : ((5.0179607 / 6 : ℝ) ^ 3) ^ (1 / 3 : ℝ) < Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    rw [key _ (by norm_num)] at this; linarith
  · have : Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) < ((5.0179608 / 6 : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow ha0 (by norm_num; linarith) (by norm_num)
    rw [key _ (by norm_num)] at this; linarith

theorem log_six_fifths_bounds :
    (0.18232155 : ℝ) < Real.log (6 / 5) ∧ Real.log (6 / 5) < 0.18232156 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 6) (by norm_num [abs_of_pos]) 12
  have e : Real.log (1 - 1 / 6) = - Real.log (6 / 5) := by
    rw [show (1 : ℝ) - 1 / 6 = (6 / 5)⁻¹ by norm_num, Real.log_inv]
  rw [e] at h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem lg_five_thirds_bounds :
    (0.7369655 : ℝ) < Real.logb 2 (5 / 3) ∧ Real.logb 2 (5 / 3) < 0.7369657 := by
  obtain ⟨l1, l2⟩ := log_six_fifths_bounds
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  have e : Real.log (5 / 3) = Real.log 2 - Real.log (6 / 5) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hl2 : 0 < Real.log 2 := by linarith
  rw [Real.logb, e]
  constructor
  · rw [lt_div_iff₀ hl2]; nlinarith
  · rw [div_lt_iff₀ hl2]; nlinarith

theorem coeffDonahue_bounds :
    (5.4195965 : ℝ) ≤ coeffDonahue ∧ coeffDonahue < 5.4195975 := by
  obtain ⟨a1, a2⟩ := lg_five_thirds_bounds
  have ha0 : (0 : ℝ) ≤ Real.logb 2 (5 / 3) := by linarith
  have key : ∀ y : ℝ, 0 ≤ y → (y ^ 3) ^ (1 / 3 : ℝ) = y := fun y hy => by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]; exact Real.pow_rpow_inv_natCast hy (by norm_num)
  unfold coeffDonahue
  constructor
  · have : ((5.4195965 / 6 : ℝ) ^ 3) ^ (1 / 3 : ℝ) < Real.logb 2 (5 / 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    rw [key _ (by norm_num)] at this; linarith
  · have : Real.logb 2 (5 / 3) ^ (1 / 3 : ℝ) < ((5.4195975 / 6 : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow ha0 (by norm_num; linarith) (by norm_num)
    rw [key _ (by norm_num)] at this; linarith

theorem sRep_of_mem {x : ℝ} (h1 : -1 / 2 ≤ x) (h2 : x < 1 / 2) : sRep x = x := by
  unfold sRep
  have : ⌊x + 1 / 2⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  rw [this]; simp

theorem alphabet_set_eq {η : ℝ} (hη : 0 < η) (hη3 : η < 1 / 3) :
    {x : ℝ | x ∈ Set.Ico (-1 / 2) (1 / 2) ∧ InX η x} = Set.Icc (-1 / 3) (-η) ∪ Set.Ico η (1 / 3) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union, Set.mem_Icc, InX]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    rwa [sRep_of_mem h1 h2] at h
  · intro h
    have h1 : -1 / 2 ≤ x := by rcases h with h | h <;> linarith [h.1]
    have h2 : x < 1 / 2 := by rcases h with h | h <;> linarith [h.2]
    exact ⟨⟨h1, h2⟩, by rwa [sRep_of_mem h1 h2]⟩

theorem volume_alphabet {η : ℝ} (hη : 0 < η) (hη3 : η < 1 / 3) :
    volume {x : ℝ | x ∈ Set.Ico (-1 / 2) (1 / 2) ∧ InX η x} = ENNReal.ofReal (2 / 3 - 2 * η) := by
  rw [alphabet_set_eq hη hη3, measure_union _ measurableSet_Ico, Real.volume_Icc, Real.volume_Ico,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · congr 1; ring
  · rw [Set.disjoint_left]
    intro x hx hx'
    have := hx.2; have := hx'.1
    linarith

theorem tendsto_alphabet :
    Filter.Tendsto (fun η : ℝ => (volume {x : ℝ | x ∈ Set.Ico (-1 / 2) (1 / 2) ∧ InX η x}).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) := by
  have hc : Filter.Tendsto (fun η : ℝ => 2 / 3 - 2 * η) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Filter.Tendsto (fun η : ℝ => 2 / 3 - 2 * η) (nhds 0) (nhds (2 / 3 - 2 * 0)) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0)
    simpa using this
  refine hc.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) (1 / 3) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmem] with η hη
  rw [volume_alphabet hη.1 hη.2, ENNReal.toReal_ofReal (by linarith [hη.2])]

/-- Record `e142/_readme/R10`. -/
theorem record_R10 : Record_R10 := by
  obtain ⟨c, hc, N₀, h⟩ := theorem_1
  refine ⟨c, hc, max N₀ 1, fun N hN => ?_⟩
  intro L
  obtain ⟨h65, h5⟩ := h N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) hN1
  have ha0 : (0 : ℝ) ≤ Real.logb 2 (3 / 2) := Real.logb_nonneg (by norm_num) (by norm_num)
  have e : -6 * (Real.logb 2 (3 / 2) * L) ^ (1 / 3 : ℝ) =
      -6 * Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow ha0 hL0]; ring
  have h5' : c * N * L ^ (-(1 / 3 : ℝ)) *
      (2 : ℝ) ^ (-6 * Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) ≤ (r 5 N : ℝ) := by
    rw [← e]; exact h5
  have h65' : (r 5 N : ℝ) ≤ r 6 N := by exact_mod_cast h65
  exact ⟨h5', le_trans h5' h65'⟩

/-- Record `e142/_readme/R6`: the five-terms bound for `k = 5, 6`, the two decimal enclosures of the comparison
"from approximately 5.419597 to 5.017961", and the alphabet measure. -/
theorem record_R6 : Record_R6 := by
  refine ⟨?_, coeffDonahue_bounds, ⟨by have := coeff_bounds.1; unfold coeffFiveTerms; linarith,
    by have := coeff_bounds.2; unfold coeffFiveTerms; linarith⟩,
    fun η h1 h2 => volume_alphabet h1 h2, tendsto_alphabet⟩
  obtain ⟨c, hc, N₀, h⟩ := record_R10
  refine ⟨c, hc, N₀, fun N hN => ?_⟩
  intro L
  have e : -(coeffFiveTerms * L ^ (1 / 3 : ℝ)) =
      -6 * Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
    unfold coeffFiveTerms; ring
  rw [e]
  exact h N hN

end LeanProofs.E142.Readme
