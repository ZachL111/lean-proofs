import LeanProofs.E142.PeriodicLifts.Prop10
import LeanProofs.E142.PeriodicLifts.GeneralOne
import LeanProofs.E142.PeriodicLifts.RecordsFiveSix

/-!
# periodic-lifts: non-vacuity witnesses added in session 2

* `lemma_9_hypotheses`: the hypotheses of Lemma 9 hold at `(k, D, γ) = (7, 4, 2/3)` (Proposition 10).
* `lemma_2_hypotheses_nondeg`, `proposition_3_hypotheses_nondeg` are in `GeneralOne.lean`.
-/

namespace LeanProofs.E142.PeriodicLifts

theorem lemma_9_hypotheses : ∃ (k D : ℕ) (γ : ℝ), 1 ≤ D ∧ 2 ≤ k ∧ ThinHyp k D γ :=
  ⟨7, 4, 2 / 3, by norm_num, by norm_num, thinHyp_7_4⟩

/-- The hypotheses of Lemma 5 and Theorem 6 can be met (and Theorem 6 is used non-vacuously in
`record_five_six`). -/
theorem lemma_5_hypotheses : ∃ D r k : ℕ, 1 ≤ D ∧ 1 ≤ r ∧ KDr D r ≤ k := ⟨1, 2, 5, le_rfl, by norm_num, by decide⟩

theorem theorem_6_hypotheses : (∃ D r k : ℕ, 1 ≤ D ∧ 1 ≤ r ∧ KDr D r ≤ k) ∧ ∃ k : ℕ, 14 ≤ k :=
  ⟨lemma_5_hypotheses, 14, le_rfl⟩

end LeanProofs.E142.PeriodicLifts
