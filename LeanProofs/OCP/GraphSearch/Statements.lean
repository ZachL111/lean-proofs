import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Minimal
import Mathlib.Data.Real.Basic

/-!
# Statements: "The exact worst ratio for Graffiti.pc 422b" (open-conjectures-public,
problems/graph-search, source commit ba5d7c6)

`Δ` maximum degree, `M` the vertices of degree `Δ`, `Q = V \ M`, `a = α(G[M])`, `s = γ(G[Q])` (zero
on the empty graph), `i = i(G)` the minimum size of a maximal independent set.
-/

namespace LeanProofs.OCP.GraphSearch.Paper

open SimpleGraph Finset Classical

variable {V : Type} [Fintype V]

/-- `M`: the vertices of maximum degree. -/
noncomputable def M (G : SimpleGraph V) : Finset V := {x | G.degree x = G.maxDegree}

/-- `Q = V \ M`. -/
noncomputable def Q (G : SimpleGraph V) : Finset V := (M G)ᶜ

/-- `α(G[M])`: the largest independent set of `G` inside `M`. -/
noncomputable def alphaM (G : SimpleGraph V) : ℕ :=
  ({S : Finset V | S ⊆ M G ∧ G.IsIndepSet (S : Set V)} : Finset (Finset V)).sup card

/-- `γ(G[Q])`: the least size of `S ⊆ Q` dominating `Q` in `G[Q]` (`0` when `Q = ∅`). -/
noncomputable def gammaQ (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S ⊆ Q G ∧ (∀ x ∈ Q G, x ∈ S ∨ ∃ y ∈ S, G.Adj y x) ∧ S.card = k}

/-- `i(G)`: the minimum cardinality of a maximal independent set. -/
noncomputable def iNum (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, Maximal (fun T : Set V => G.IsIndepSet T) (S : Set V) ∧ S.card = k}

/-- `p = max{0, ⌊(n-2)/2⌋}`. -/
def p (n : ℕ) : ℕ := (n - 2) / 2

/-- The ratio `i(G) / (α(G[M]) + γ(G - M)^2)`. -/
noncomputable def ratio (G : SimpleGraph V) : ℝ := (iNum G : ℝ) / ((alphaM G + gammaQ G ^ 2 : ℕ) : ℝ)

/-- Theorem 1 (ratio, p. 1). For each `n ≥ 1`, with `p = max{0, ⌊(n-2)/2⌋}`, the maximum of the ratio
over graphs on `n` vertices is `max{1, p/5}`, and a connected graph attains it. -/
def Theorem_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ G : SimpleGraph (Fin n), ratio G ≤ max 1 ((p n : ℝ) / 5)) ∧
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ ratio G = max 1 ((p n : ℝ) / 5)

/-- Corollary 2 (p. 1). A connected counterexample to entry 422b (`i ≤ a + s²`) exists at order `n`
if and only if `n ≥ 14`. -/
def Corollary_2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((∃ G : SimpleGraph (Fin n), G.Connected ∧ alphaM G + gammaQ G ^ 2 < iNum G) ↔ 14 ≤ n)

end LeanProofs.OCP.GraphSearch.Paper
