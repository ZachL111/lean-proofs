import LeanProofs.E142.PeriodicLifts.Compose
import LeanProofs.E142.PeriodicLifts.Decomp

/-!
# periodic-lifts: sanity checks and non-vacuity witnesses

* `admissibleWith_deg_zero`: the hypotheses of Lemma 2 can be met (degree `0`, `k = 1`, `X = [0,1)`, one class).
  Degree `0` is allowed by the definition (`k > 2D`). A witness at positive degree is Theorem 6, not yet proved.
* `proposition_3_hypotheses`: the hypotheses of Proposition 3 can be met (`k = 2`, `γ = 1`, no stage density).
* `lemma_4_hypotheses`: the zero sequence satisfies the hypotheses of both parts of Lemma 4.
* `affine_sum_zero`: the paper's check (page 6) that `∑_i f_i(v) = 0` at every integer grid point `0 ≤ v ≤ a`,
  for the five weight arrays, by kernel evaluation (`decide`, about 3 s).
* `rankinCoeff_eq_Ck_five`: the shared coefficient `rankinCoeff` agrees with Table 1's `C_5`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs LeanProofs.E142.Table

theorem admissibleWith_deg_zero : AdmissibleWith 1 0 1 1 := by
  refine ⟨by norm_num, one_pos, one_pos, 1, 0, 0, 0, fun d _ => ?_⟩
  refine ⟨Set.Ico 0 1, le_rfl, ⟨fun _ => Set.Ico 0 1, fun _ => Set.ordConnected_Ico, (Set.iUnion_const _).symm⟩, ?_,
    fun _ => 0, fun _ _ => by simp, fun l x _ _ j i hi => absurd hi (by omega)⟩
  simp [Real.volume_Ico]

theorem lemma_2_hypotheses : ∃ (k D M : ℕ) (ρ : ℝ), AdmissibleWith k D M ρ :=
  ⟨1, 0, 1, 1, admissibleWith_deg_zero⟩

theorem proposition_3_hypotheses : ∃ (k : ℕ) (ρ : ℕ → ℝ) (γ : ℝ),
    (∀ j : ℕ, j + 2 ≤ Nat.clog 2 k → 0 < ρ j ∧ ρ j < 1 ∧ Admissible k (2 ^ j) (ρ j)) ∧
    0 < γ ∧ γ ≤ 1 ∧ TerminalBound k (2 ^ (Nat.clog 2 k - 1)) γ := by
  have h1 : Nat.clog 2 2 = 1 := by decide
  refine ⟨2, fun _ => 1 / 2, 1, fun j hj => absurd hj (by rw [h1]; omega), one_pos, le_rfl, ?_⟩
  rw [h1]
  intro ε hε
  refine ⟨1, fun H hH => ?_⟩
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h2 : (H : ℝ) ^ (1 - 1 - ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH' (by linarith)
  have h3 : (1 : ℝ) ≤ rkD 2 (2 ^ (1 - 1)) H := by exact_mod_cast one_le_rkD hH
  linarith

theorem lemma_4_hypotheses :
    CircleDegLE 3 1 (fun _ => 0) ∧ (∀ i < 3, (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < (1 : ℝ) / ((1 + 1) * 2 ^ (1 - 1))) ∧
    IsPeriodicPart 1 1 (fun _ => 0) := by
  refine ⟨fun i _ => ⟨0, ?_⟩, fun _ _ => ⟨le_rfl, by norm_num⟩, ⟨le_rfl, le_rfl, fun _ => rfl, by simp⟩⟩
  have := fwdDiff_iter_const (G := ℝ) 1 0
  simp [this]

theorem rankinCoeff_eq_Ck_five :
    rankinCoeff 3 1 (fun j => if j = 0 then 2 / 3 else 1 / 4) = Ck 5 := by
  simp [rankinCoeff, Ck, coeff, lg, Finset.prod_range_succ]
  norm_num
  rw [show (3 / 2 : ℝ) = (2 / 3)⁻¹ by norm_num, Real.logb_inv]; ring_nf

set_option maxRecDepth 100000 in
theorem affine_sum_zero :
    ∀ τ ∈ affineTests, ∀ v, v ≤ τ.a → ∑ i ∈ Finset.range τ.k, τ.val i v = 0 := by
  decide

end LeanProofs.E142.PeriodicLifts
