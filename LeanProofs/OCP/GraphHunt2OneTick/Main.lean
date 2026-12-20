import LeanProofs.OCP.GraphHunt2OneTick.Bound
import LeanProofs.OCP.GraphHunt2OneTick.Attain
import LeanProofs.Common.ClockEqStructure

/-!
# Theorem 1 of `graph-hunt-2/one-tick`

The bound is `theorem_1_bound` (Bound.lean), `B_d < 1/e` is `Bd_lt_inv_exp` and the `⇐` half of the equality
clause is `theorem_1_equality_of_oneWay` (Attain.lean). The `⇒` half comes from
`LeanProofs.substochastic_firstTick_eq_law` (Common/ClockEqStructure.lean) with `Q = T₀` and the exit vector
`t_i = Σ_j (T₁)_{ij}`.
-/

namespace LeanProofs.OCP.GraphHunt2OneTick

open LeanProofs Finset Matrix

/-- The `⇒` half of the equality clause. -/
theorem theorem_1_oneWay_of_equality {d : ℕ} (c : Clock d (Fin 2)) (μ : Fin d → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (Fin d)) (L : ℕ) (hL : d < L) (heq : c.firstTickProb μ L = Bd d) :
    L = d + 1 ∧ IsOneWayClock c μ := by
  rw [firstTickProb_eq_mulVec, Bd_eq_clockBd] at heq
  have hc : ∀ i, ∑ j, c.T 0 i j + (fun k => ∑ j, c.T 1 k j) i = 1 := by
    intro i
    have := c.stochastic i
    rw [Fin.sum_univ_two] at this
    exact this
  obtain ⟨hLd, σ, h0, hμσ, hQσ, htσ⟩ := substochastic_firstTick_eq_law (fun i j => c.nonneg 0 i j)
    (fun k => Finset.sum_nonneg fun j _ => c.nonneg 1 k j) hc μ hμ hL heq
  refine ⟨hLd, σ, h0, hμσ, ?_, fun i => htσ i⟩
  intro i j
  rw [hQσ i j]
  by_cases hji : j = i
  · subst hji; simp
  · rw [if_neg hji, if_neg hji, zero_add]

/-- **Theorem 1** of `graph-hunt-2/one-tick`. -/
theorem theorem_1 : Theorem_1 := by
  intro d hd
  refine ⟨Bd_lt_inv_exp d, theorem_1_bound d hd, ?_⟩
  intro c μ hμ L hL
  exact ⟨theorem_1_oneWay_of_equality c μ hμ L hL, theorem_1_equality_of_oneWay c μ L⟩

end LeanProofs.OCP.GraphHunt2OneTick
