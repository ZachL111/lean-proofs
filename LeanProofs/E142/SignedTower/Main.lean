import LeanProofs.E142.SignedTower.Statements
import LeanProofs.Common.TowerRate
import LeanProofs.Common.TowerLogs

/-!
# signed-tower: Theorem 1 from the certified rate (Section 6), and the numerical part

* `log_inv_lam_bounds`: `log(1/0.580517)` to 20 digits (kernel-checked, `Common/TowerLogs.lean` method).
* `threshold_lt`: `√(8 log(1/λ)) < 2.08583067` (the abstract's claim and the last display of Section 6).
* `theorem_1_of_rate`: Theorem 1 follows from `TowerRate λ` (torus sets of every rate below `λ` with the height
  inequality: Lemmas 2-5 and (13) of the paper) by the shared transfer `tower_rate_transfer_C`.
  `TowerRate λ` itself is not proved yet: it needs Lemma 4 (compact trimming, height) and Lemma 5 (the operator
  inequality, i.e. the 64,007-evaluation certificate) in Lean.
-/

namespace LeanProofs.E142.SignedTower

theorem log_inv_lam_bounds :
    (0.543836193173938464540558 : ℝ) < Real.log (1 / lam) ∧
      Real.log (1 / lam) < 0.543836193173938464543685 := by
  obtain ⟨b1, b2⟩ := log_216_125_bounds
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 - 125 / (216 * (580517 / 10 ^ 6)))
    (by norm_num [abs_of_pos]) 8
  unfold lam
  rw [log_inv_eq_of_rate (by norm_num)]
  norm_num [Finset.sum_range_succ, abs_of_pos] at h ⊢
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem threshold_lt : Real.sqrt (8 * Real.log (1 / lam)) < 2.08583067 := by
  obtain ⟨l1, l2⟩ := log_inv_lam_bounds
  rw [Real.sqrt_lt' (by norm_num)]; nlinarith

theorem lam_pos : 0 < lam := by unfold lam; norm_num

/-- Theorem 1 of signed-tower from `TowerRate λ`. -/
theorem theorem_1_of_rate (h : TowerRate lam) : Theorem_1 := by
  have hC := tower_rate_transfer_C lam_pos h
  refine ⟨hC, ?_, threshold_lt⟩
  exact hC 2.085831 (lt_trans threshold_lt (by norm_num))

end LeanProofs.E142.SignedTower
