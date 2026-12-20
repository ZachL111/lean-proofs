import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Finite-state classical clocks (shared by the graph-hunt-2 word papers)

Definitions follow Section 1 of `graph-hunt-2/one-tick`, `one-tick-range`, `small-state-words`,
`two-state-words`, `multiletter-words`, `unifilar-words` and `one-spare`:

* A classical clock with `d` internal states over a finite alphabet `α` is a family of nonnegative
  `d × d` matrices `T_a` (`a ∈ α`) whose sum `Σ_a T_a` is stochastic. In state `i` it emits `a` and moves to
  `j` with probability `(T_a)_{ij}`, using the same rule at each step. Binary clocks use `α = Fin 2`, with
  letter `1` the tick.
* For a word `w = w₁ ⋯ w_L`, `T_w = T_{w₁} ⋯ T_{w_L}`; the probability of producing `w` from an initial
  distribution `μ` is `μ T_w 𝟙`; `‖T_w‖` is the maximum row sum, the largest such probability over initial
  distributions (`wordProb_le_wordNorm`, `wordNorm_attained`).
* The first tick `τ` satisfies `P(τ = L) = μ T₀^{L-1} T₁ 𝟙` (`firstTickProb`, `firstTickProb_eq`).
* The deterministic complexity `D(w)` of Vieira and Budroni is the least `h + p` such that `w` is a prefix of
  a string `u v v v ⋯` with `|u| = h ≥ 0` and `|v| = p ≥ 1` (`detComplexity`). For the empty word this
  definition gives `1` (`two-state-words` puts `D(∅) = 0` by convention; that paper must handle it).
* `K(w)` is the number of distinct letters (`distinctLetters`); `M_d(w)` is the supremum of `‖T_w‖` over all
  `d`-state clocks (`maxWordProb`); `U_d(w)` is the same over unifilar clocks (each row of each `T_a` has at
  most one positive entry; `unifilarMax`).
-/

namespace LeanProofs

open Finset Matrix

/-- A classical clock with `d` internal states over the finite alphabet `α`. -/
structure Clock (d : ℕ) (α : Type*) [Fintype α] where
  /-- `T a i j`: the probability of emitting `a` and moving from `i` to `j`. -/
  T : α → Matrix (Fin d) (Fin d) ℝ
  nonneg : ∀ a i j, 0 ≤ T a i j
  stochastic : ∀ i, ∑ a, ∑ j, T a i j = 1

/-- Maximum row sum of a square matrix (`0` when there are no rows). -/
noncomputable def maxRowSum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := ⨆ i, ∑ j, M i j

namespace Clock

variable {d : ℕ} {α : Type*} [Fintype α]

/-- `T_w`, the product of the letter matrices of `w` in order. -/
def wordMat (c : Clock d α) (w : List α) : Matrix (Fin d) (Fin d) ℝ := (w.map c.T).prod

/-- `μ T_w 𝟙`, the probability of producing `w` from the initial distribution `μ`. -/
def wordProb (c : Clock d α) (μ : Fin d → ℝ) (w : List α) : ℝ := ∑ i, ∑ j, μ i * c.wordMat w i j

/-- `‖T_w‖`, the maximum row sum of `T_w`. -/
noncomputable def wordNorm (c : Clock d α) (w : List α) : ℝ := maxRowSum (c.wordMat w)

/-- A clock is unifilar when each row of each letter matrix has at most one positive entry. -/
def IsUnifilar (c : Clock d α) : Prop := ∀ a i j j', 0 < c.T a i j → 0 < c.T a i j' → j = j'

/-- `P(τ = L) = μ T₀^{L-1} T₁ 𝟙`, the probability that a binary clock emits its first tick (letter `1`)
at step `L`: the probability of the one-tick word `0^{L-1} 1`. -/
def firstTickProb (c : Clock d (Fin 2)) (μ : Fin d → ℝ) (L : ℕ) : ℝ :=
  c.wordProb μ (List.replicate (L - 1) 0 ++ [1])

end Clock

/-- `M_d(w)`: the supremum of `‖T_w‖` over all clocks with `d` states on the alphabet `α`. -/
noncomputable def maxWordProb (d : ℕ) (α : Type*) [Fintype α] (w : List α) : ℝ :=
  ⨆ c : Clock d α, c.wordNorm w

/-- `U_d(w)`: the supremum of `‖T_w‖` over unifilar clocks with `d` states on the alphabet `α`. -/
noncomputable def unifilarMax (d : ℕ) (α : Type*) [Fintype α] (w : List α) : ℝ :=
  ⨆ c : {c : Clock d α // c.IsUnifilar}, c.1.wordNorm w

/-- `w` is a prefix of an infinite string with a stem of length `h` followed by a repeating block of length
`p ≥ 1`. -/
def IsStemPeriod {α : Type*} (w : List α) (h p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ i < w.length, h ≤ i → i + p < w.length → w[i + p]? = w[i]?

instance {α : Type*} [DecidableEq α] (w : List α) (h p : ℕ) : Decidable (IsStemPeriod w h p) := by
  unfold IsStemPeriod; infer_instance

/-- The deterministic complexity `D(w)`: the least `h + p` with `IsStemPeriod w h p`. -/
noncomputable def detComplexity {α : Type*} (w : List α) : ℕ :=
  sInf {n | ∃ h p, IsStemPeriod w h p ∧ h + p = n}

/-- `K(w)`: the number of distinct letters occurring in `w`. -/
def distinctLetters {α : Type*} [DecidableEq α] (w : List α) : ℕ := w.toFinset.card

end LeanProofs
