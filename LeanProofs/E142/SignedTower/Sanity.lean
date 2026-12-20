import LeanProofs.E142.SignedTower.Main
import LeanProofs.E142.SignedTower.TripleSum
import LeanProofs.E142.SignedTower.CertDefs

/-! Sanity checks for the definitions of `LeanProofs.E142.SignedTower.Statements`, `Defs`, `Witness`, `Data`,
and non-vacuity witnesses for Lemma 2 and Corollary 3. -/

namespace LeanProofs.E142.SignedTower

theorem lam_bounds : (0.58051 : ℝ) < lam ∧ lam < 0.5806 := by unfold lam; norm_num

/-- The threshold `√(8 log(1/λ))` is a positive real (so the hypothesis `√(8 log(1/λ)) < C` can be met). -/
theorem threshold_hypothesis_satisfiable : ∃ C : ℝ, Real.sqrt (8 * Real.log (1 / lam)) < C :=
  ⟨Real.sqrt (8 * Real.log (1 / lam)) + 1, by linarith⟩

/-! ## The witness data agree with `witness.txt` at sample entries (first and last of each row, the middle
entry of row 0) and the cut indices are the paper's. -/

theorem wit_samples : wit 0 0 = 1167892998095 ∧ wit 0 32000 = 10000000000000 ∧
    wit 1 0 = 1287708410419 ∧ wit 1 32000 = 10000000000000 ∧ wit 0 12000 = 6666235659885 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem cutIdx_values : cutIdx 0 = 21311 ∧ cutIdx 1 = 21607 := ⟨cutIdx_zero, cutIdx_one⟩

theorem ell_value : ell = 7 / 8130 := ell_eq

theorem rep_samples : rep ((1 / 3 : ℝ) : UnitAddCircle) = 1 / 3 ∧ rep ((19 / 20 : ℝ) : UnitAddCircle) = -1 / 20 := by
  constructor
  · exact rep_coe ⟨by norm_num, by norm_num⟩
  · have : ((19 / 20 : ℝ) : UnitAddCircle) = ((-1 / 20 : ℝ) : UnitAddCircle) := by
      rw [coe_eq_coe_iff_int]; exact ⟨1, by norm_num⟩
    rw [this]; exact rep_coe ⟨by norm_num, by norm_num⟩

/-- A point of `S_1`. -/
theorem mem_S_one_third (z : ℝ) (σ : Flag) : (fun _ => ((1 / 3 : ℝ) : UnitAddCircle)) ∈ S 1 z σ := by
  rw [mem_S_one, rep_coe ⟨by norm_num, by norm_num⟩]; norm_num

/-- A point of `S_2(0, 0)`: first angle `1/4` (direct branch), then `1/3`. -/
theorem mem_S_two : (![((1 / 4 : ℝ) : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)] : Torus 2) ∈ S 2 0 .zero := by
  have h0 : rep (((1 / 4 : ℝ) : UnitAddCircle)) = 1 / 4 := rep_coe ⟨by norm_num, by norm_num⟩
  have hp : p 0 .zero = 0 := by
    have : ¬ active 0 .zero := by unfold active; simp [Flag.idx]; exact (q_pos 0).le
    simp [p, this, sv]
  have hs : sv 0 .zero = 0 := by simp [sv]
  have hY : rep ((![((1 / 4 : ℝ) : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)] : Torus 2) 0) -
      Flag.zero.val * ell = 1 / 4 := by
    simp only [Matrix.cons_val_zero, h0, Flag.val, zero_mul, sub_zero]
  rw [mem_S_succ_succ]
  refine ⟨?_, ?_⟩
  · rw [hY]; exact ⟨by rw [hp]; norm_num, by rw [hp, hs]; norm_num, by rw [hp]; norm_num⟩
  · have hd : direct 0 .zero (1 / 4) := by unfold direct; rw [hp]; norm_num
    rw [if_pos (by rw [hY]; exact hd)]
    have : Fin.tail (![((1 / 4 : ℝ) : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)] : Torus 2) =
        fun _ => ((1 / 3 : ℝ) : UnitAddCircle) := by
      funext j; fin_cases j; rfl
    rw [this]; exact mem_S_one_third _ _

/-- Non-vacuity of Lemma 2: states satisfying (7) (all `(0, 0)`) and points in the sets exist. -/
theorem lemma_2_hypotheses_satisfiable : ∃ z : Fin 3 → ℝ, ∃ σ : Fin 3 → Flag, (∀ j, z j ∈ I) ∧
    ∑ j, Uv (z j) (σ j) = 0 ∧ 0 ≤ ∑ j, (σ j).val * ell ∧ ∑ j, (sv (z j) (σ j) + (σ j).val * ell) ≤ 0 ∧
    ∃ X : Fin 3 → Torus 1, ∀ j, X j ∈ S 1 (z j) (σ j) := by
  refine ⟨fun _ => 0, fun _ => .zero, fun _ => ⟨by norm_num, by norm_num⟩, by simp [Uv, Flag.val],
    by simp [Flag.val], by simp [sv, Flag.val], fun _ _ => ((1 / 3 : ℝ) : UnitAddCircle),
    fun j => mem_S_one_third _ _⟩

/-- Non-vacuity of Corollary 3: a constant progression in `S_2(0, 0)` meets every hypothesis. -/
theorem corollary_3_hypotheses_satisfiable : ∃ z : Fin 3 → ℝ, ∃ σ : Fin 3 → Flag, (∀ j, z j ∈ I) ∧
    ∃ X : Fin 3 → Torus 2, (∀ j, X j ∈ S 2 (z j) (σ j)) ∧ X 0 + X 2 = X 1 + X 1 ∧
    ((active (z 0) (σ 0) ↔ active (z 1) (σ 1)) ∧ (active (z 1) (σ 1) ↔ active (z 2) (σ 2))) ∧
    Uv (z 0) (σ 0) + Uv (z 2) (σ 2) = 2 * Uv (z 1) (σ 1) :=
  ⟨fun _ => 0, fun _ => .zero, fun _ => ⟨by norm_num, by norm_num⟩,
    fun _ => ![((1 / 4 : ℝ) : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)], fun _ => mem_S_two, rfl,
    ⟨Iff.rfl, Iff.rfl⟩, by simp [Uv, Flag.val]⟩

end LeanProofs.E142.SignedTower
