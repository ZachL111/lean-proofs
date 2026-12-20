import LeanProofs.E142.PeriodicLifts.Decomp
import LeanProofs.E142.PeriodicLifts.Seven
import LeanProofs.E142.PeriodicLifts.Thin

/-!
# periodic-lifts, Theorem 6 in the case `r = 1`, and non-degenerate witnesses for Lemma 2 and Proposition 3

For `r = 1` (`K(D,1) = 2D+1`, `M_1 = 1`, `ρ = 2^{-D}`) Lemma 4 alone gives the lift: on `[0, 2^{-D})` a circle
sequence of degree `≤ D` is `P(i) + u_i` with `u` mean-zero of period `1`, i.e. `u = 0`, so the row is already a
real polynomial; one class suffices and no trimming is needed (`theorem_6_one`). This is the paper's remark "At any
degree `D`, `r = 1` gives `2^{-D}` as soon as `k > 2D`", for `k ≥ K(D,1) = 2D+1`.

The general case of Theorem 6 (`r ≥ 2`) needs Lemma 5 and is not proved here.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs MeasureTheory

/-- **Theorem 6, case `r = 1`**: `2^{-D}` (written `1/((1+1) 2^{D-1})`) is admissible at `(k, D)` for
`k ≥ K(D,1)`, with `M = 1`. -/
theorem theorem_6_one {D k : ℕ} (hD : 1 ≤ D) (hk : KDr D 1 ≤ k) :
    AdmissibleWith k D 1 ((1 : ℕ) / (((1 : ℕ) + 1) * 2 ^ (D - 1)) : ℝ) := by
  have hK : KDr D 1 = 2 * D + 1 := by simp [KDr, Ar]
  rw [hK] at hk
  set ρ : ℝ := ((1 : ℕ) / (((1 : ℕ) + 1) * 2 ^ (D - 1)) : ℝ) with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ (D - 1) := one_le_pow₀ (by norm_num)
    push_cast; nlinarith
  refine ⟨by omega, hρ0, one_pos, 1, 1, 0, 0, fun d _ => ?_⟩
  refine ⟨Set.Ico 0 ρ, Set.Ico_subset_Ico le_rfl hρ1,
    ⟨fun _ => Set.Ico 0 ρ, fun _ => Set.ordConnected_Ico, (Set.iUnion_const _).symm⟩, ?_,
    fun _ => 0, fun _ _ => by simp, fun l x hx hcirc j => ?_⟩
  · rw [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hρ0.le]
    have : (0 : ℝ) ≤ 1 / d := by positivity
    linarith
  · -- the row `i ↦ x i j` is a real polynomial of degree `≤ D`
    have hb : ∀ i < k, 0 ≤ x i j ∧ x i j < ((1 : ℕ) : ℝ) / ((((1 : ℕ) : ℝ) + 1) * 2 ^ (D - 1)) := by
      intro i hi
      have := ((hx i hi).1 j)
      simpa [hρ] using this
    obtain ⟨P, hP, p, u, ⟨hp1, hp2, huper, hu0⟩, hxu⟩ := lemma_4a hD le_rfl (by omega) (hcirc j) hb
    have hp : p = 1 := by omega
    subst hp
    have hu : ∀ i, u i = 0 := by
      intro i
      induction i with
      | zero => simpa using hu0
      | succ i ih => rw [huper i, ih]
    have hfr : ∀ i < k, Int.fract (((1 : ℕ) : ℝ) * x i j) = x i j := by
      intro i hi
      rw [Nat.cast_one, one_mul, Int.fract_eq_self]
      exact ⟨(hb i hi).1, (hb i hi).2.trans_le (by simpa [hρ] using hρ1)⟩
    refine (degLE_congr (y := fun i => P.eval (i : ℝ)) fun i hi => ?_).2 (degLE_of_poly hP fun _ _ => rfl)
    rw [hfr i hi]
    have := hxu i hi
    simp only [hu i, add_zero] at this
    exact this

/-- A non-degenerate witness for the hypotheses of Lemma 2 (positive degree): Section 5.1. -/
theorem lemma_2_hypotheses_nondeg : ∃ (k D M : ℕ) (ρ : ℝ), 0 < D ∧ AdmissibleWith k D M ρ :=
  ⟨7, 2, 4, 23 / 90, by norm_num, admissible_seven⟩

/-- A non-degenerate witness for the hypotheses of Proposition 3: `k = 5`, `ρ_1 = 1/2`, `ρ_2 = 1/4` (Theorem 6
with `r = 1`), `γ = 1` (a singleton). -/
theorem proposition_3_hypotheses_nondeg : ∃ (k : ℕ) (ρ : ℕ → ℝ) (γ : ℝ), 3 ≤ Nat.clog 2 k ∧
    (∀ j : ℕ, j + 2 ≤ Nat.clog 2 k → 0 < ρ j ∧ ρ j < 1 ∧ Admissible k (2 ^ j) (ρ j)) ∧
    0 < γ ∧ γ ≤ 1 ∧ TerminalBound k (2 ^ (Nat.clog 2 k - 1)) γ := by
  have h5 : Nat.clog 2 5 = 3 := by decide
  refine ⟨5, fun j => if j = 0 then 1 / 2 else 1 / 4, 1, by rw [h5], fun j hj => ?_, one_pos, le_rfl, ?_⟩
  · rw [h5] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨by norm_num, by norm_num, 1, ?_⟩
      have := theorem_6_one (D := 1) (k := 5) le_rfl (by decide)
      norm_num at this ⊢; exact this
    · refine ⟨by norm_num, by norm_num, 1, ?_⟩
      have := theorem_6_one (D := 2) (k := 5) (by norm_num) (by decide)
      norm_num at this ⊢; exact this
  · rw [h5]
    intro ε hε
    refine ⟨1, fun H hH => ?_⟩
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have h2 : (H : ℝ) ^ (1 - 1 - ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH' (by linarith)
    have h3 : (1 : ℝ) ≤ rkD 5 (2 ^ (3 - 1)) H := by exact_mod_cast one_le_rkD hH
    linarith

end LeanProofs.E142.PeriodicLifts
