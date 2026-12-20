import LeanProofs.OCP.GraphHunt2OneTick.Statements
import LeanProofs.Common.ClockErasure
import LeanProofs.Common.ClockSanity


namespace LeanProofs.OCP.GraphHunt2OneTick

open LeanProofs Finset Matrix

lemma Bd_eq_clockBd (d : ℕ) : Bd d = clockBd d := rfl

/-- `P(τ = L) = Σ_i μ_i (T₀^{L-1} t)_i` with `t_i = Σ_j (T₁)_{ij}`. -/
lemma firstTickProb_eq_mulVec {d : ℕ} (c : Clock d (Fin 2)) (μ : Fin d → ℝ) (L : ℕ) :
    c.firstTickProb μ L = ∑ i, μ i * ((c.T 0 ^ (L - 1)) *ᵥ (fun k => ∑ j, c.T 1 k j)) i := by
  rw [Clock.firstTickProb_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Theorem 1, the bound.** -/
theorem theorem_1_bound : ∀ d : ℕ, 1 ≤ d →
    ∀ (c : Clock d (Fin 2)) (μ : Fin d → ℝ), μ ∈ stdSimplex ℝ (Fin d) → ∀ L : ℕ, d < L →
      c.firstTickProb μ L ≤ Bd d := by
  intro d _ c μ hμ L hL
  rw [firstTickProb_eq_mulVec, Bd_eq_clockBd]
  have hpt : ∀ i, ((c.T 0 ^ (L - 1)) *ᵥ (fun k => ∑ j, c.T 1 k j)) i ≤ clockBd d := by
    intro i
    refine substochastic_firstTick_le (fun i j => c.nonneg 0 i j)
      (fun k => Finset.sum_nonneg fun j _ => c.nonneg 1 k j) (fun k => ?_) i hL
    have := c.stochastic k
    rw [Fin.sum_univ_two] at this
    exact le_of_eq this
  calc ∑ i, μ i * ((c.T 0 ^ (L - 1)) *ᵥ (fun k => ∑ j, c.T 1 k j)) i
      ≤ ∑ i, μ i * clockBd d := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hμ.1 i)
    _ = clockBd d := by rw [← Finset.sum_mul, hμ.2, one_mul]

end LeanProofs.OCP.GraphHunt2OneTick
