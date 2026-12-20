import LeanProofs.Common.Clock
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A sharp finite-memory bound for the first tick (open-conjectures-public, graph-hunt-2/one-tick)

Definitions and statements only. Source: `problems/graph-hunt-2/one-tick/main.tex`. Clocks, `T_w` and the
first-tick probability `P(τ = L) = α T₀^{L-1} T₁ 𝟙` are in `LeanProofs/Common/Clock.lean` (Section 1 of the
paper). States are `Fin d`, indexed from `0`, so the paper's "state one" is `0` and the last state is `d - 1`.
-/

namespace LeanProofs.OCP.GraphHunt2OneTick

open LeanProofs

/-- `B_d = (d/(d+1))^{d+1}`. -/
noncomputable def Bd (d : ℕ) : ℝ := ((d : ℝ) / (d + 1)) ^ (d + 1)

/-- The clock of Theorem 1, up to relabeling (`σ`) and arbitrary choices of destination on the tick: start at
state one; each state holds with probability `1/(d+1)`, emitting zero; otherwise it advances one state, emitting
zero, except that advancement from the last state emits the tick. In relabeled coordinates `σ`: the initial law is
the point mass at `σ 0`; `T₀(σ i, σ i) = 1/(d+1)`, `T₀(σ i, σ (i+1)) = d/(d+1)` and all other entries of `T₀`
vanish; the row of `T₁` at the last state has total `d/(d+1)` (any destinations) and the other rows of `T₁`
vanish. -/
def IsOneWayClock {d : ℕ} (c : Clock d (Fin 2)) (μ : Fin d → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (h0 : 0 < d),
    μ = Pi.single (σ ⟨0, h0⟩) 1 ∧
    (∀ i j : Fin d, c.T 0 (σ i) (σ j) =
      if j = i then 1 / ((d : ℝ) + 1) else if (j : ℕ) = (i : ℕ) + 1 then (d : ℝ) / (d + 1) else 0) ∧
    (∀ i : Fin d, ∑ j, c.T 1 (σ i) j = if (i : ℕ) = d - 1 then (d : ℝ) / (d + 1) else 0)

/-- **Theorem 1** (Theorem `th:bound`, page 1). Every clock with `d ≥ 1` states and every integer `L > d` satisfy
`P(τ = L) ≤ B_d = (d/(d+1))^{d+1} < 1/e`. Equality in the first inequality requires `L = d + 1`, and it holds
precisely for the clock described in `IsOneWayClock` (up to relabeling and the destination of the tick). -/
def Theorem_1 : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    Bd d < 1 / Real.exp 1 ∧
    (∀ (c : Clock d (Fin 2)) (μ : Fin d → ℝ), μ ∈ stdSimplex ℝ (Fin d) → ∀ L : ℕ, d < L →
      c.firstTickProb μ L ≤ Bd d) ∧
    (∀ (c : Clock d (Fin 2)) (μ : Fin d → ℝ), μ ∈ stdSimplex ℝ (Fin d) → ∀ L : ℕ, d < L →
      (c.firstTickProb μ L = Bd d ↔ L = d + 1 ∧ IsOneWayClock c μ))

end LeanProofs.OCP.GraphHunt2OneTick
