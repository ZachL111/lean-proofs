import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Statements: "The Mostar index, minimum transmission and a sharp bounded-degree asymptotic"
(open-conjectures-public, problems/graph-hunt-2/mostar, source commit ba5d7c6)

The definitions follow the paper's Lean file (`lean/Mostar.lean`, `lean/Mostar/Weighted.lean`):
`n_u(uv) = #{x | d(x,u) < d(x,v)}`, `Mo(G) = Σ_{uv ∈ E} |n_u(uv) - n_v(uv)|`,
`σ(v) = Σ_x d(x,v)`, `s(G) = min_v σ(v)`, and the weighted versions with `w`.
-/

namespace LeanProofs.OCP.GraphHunt2Mostar.Paper

open SimpleGraph Finset

variable {V : Type} [Fintype V]

/-- `n_u(uv)`: the number of vertices strictly closer to `u` than to `v`. -/
noncomputable def closer (G : SimpleGraph V) (u v : V) : ℕ := #{x | G.dist x u < G.dist x v}

/-- `|n_u(uv) - n_v(uv)|` as a function of the unordered pair. -/
noncomputable def edgeIndex (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => |(closer G u v : ℝ) - closer G v u|, fun _ _ => abs_sub_comm _ _⟩

/-- The Mostar index `Mo(G)`. -/
noncomputable def index (G : SimpleGraph V) [Fintype G.edgeSet] : ℝ := ∑ e : G.edgeSet, edgeIndex G e.val

/-- The transmission `σ(v) = Σ_x d(x, v)`. -/
noncomputable def sigma (G : SimpleGraph V) (v : V) : ℝ := ∑ x : V, (G.dist x v : ℝ)

/-- `s(G) = min_v σ(v)` (for nonempty `V`). -/
noncomputable def minSigma (G : SimpleGraph V) (h : Nonempty V) : ℝ :=
  univ.inf' (univ_nonempty_iff.mpr h) (sigma G)

/-- The total weight of the vertices strictly closer to `u` than to `v`. -/
noncomputable def mass (G : SimpleGraph V) (w : V → ℝ) (u v : V) : ℝ := ∑ x : V with G.dist x u < G.dist x v, w x

/-- The weighted Mostar index `Mo_w(G)`. -/
noncomputable def mostarW (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → ℝ) : ℝ :=
  ∑ e : G.edgeSet, Sym2.lift ⟨fun u v => |mass G w u v - mass G w v u|, fun _ _ => abs_sub_comm _ _⟩ e.val

/-- `σ_w(v) = Σ_x w_x d(x, v)`. -/
noncomputable def sigmaW (G : SimpleGraph V) (w : V → ℝ) (v : V) : ℝ := ∑ x : V, w x * G.dist x v

/-- Theorem 1 (transmission, p. 1). For every connected graph, `Mo(G) ≤ nm - 2s(G)`, with equality
if and only if `G` is a tree. -/
def Theorem_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (c : G.Connected),
    index G ≤ (Fintype.card V : ℝ) * Fintype.card G.edgeSet - 2 * minSigma G c.nonempty ∧
    (index G = (Fintype.card V : ℝ) * Fintype.card G.edgeSet - 2 * minSigma G c.nonempty ↔ G.IsTree)

open Classical in
/-- `M_Δ(n)`: the maximum of `Mo(G)` over graphs on `n` vertices with maximum degree at most `Δ`. -/
noncomputable def MDelta (Δ n : ℕ) : ℝ :=
  sSup {x | ∃ G : SimpleGraph (Fin n), (∀ v, G.degree v ≤ Δ) ∧ x = index G}

open Classical in
/-- The same maximum over connected bipartite graphs. -/
noncomputable def MDeltaBip (Δ n : ℕ) : ℝ :=
  sSup {x | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.Colorable 2 ∧ (∀ v, G.degree v ≤ Δ) ∧ x = index G}

/-- Theorem 2 (sharp, p. 2). For each fixed integer `Δ ≥ 3`, as `n → ∞`,
`M_Δ(n) = (Δ/2) n² - 4 n log_{Δ-1} n + O_Δ(n log log n)`; the same holds for connected bipartite
graphs. -/
def Theorem_2 : Prop :=
  ∀ Δ : ℕ, 3 ≤ Δ → ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    |MDelta Δ n - ((Δ : ℝ) / 2 * n ^ 2 - 4 * n * Real.logb (Δ - 1) n)| ≤ C * n * Real.log (Real.log n) ∧
    |MDeltaBip Δ n - ((Δ : ℝ) / 2 * n ^ 2 - 4 * n * Real.logb (Δ - 1) n)| ≤ C * n * Real.log (Real.log n)

/-- Proposition 4 (center, p. 3). For every orientation of a connected graph (each edge `e` given a
tail and a head with `e = {tail, head}`) there is a vertex `z` with `d(x, z) ≤ B_x` for every `x`,
where `B_x = Σ_e (1 + d(x, head e) - d(x, tail e))/2`. -/
def Proposition_4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet], G.Connected →
    ∀ tail head : G.edgeSet → V, (∀ e, s(tail e, head e) = e.val) →
      ∃ z : V, ∀ x : V,
        (G.dist x z : ℝ) ≤ ∑ e : G.edgeSet, (1 + (G.dist x (head e) : ℝ) - G.dist x (tail e)) / 2

/-- Theorem 5 (weighted, p. 4). Every connected graph with positive vertex weights satisfies
`Mo_w(G) ≤ W m - 2 min_v σ_w(v)`; equality holds precisely for trees. -/
def Theorem_5 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (c : G.Connected) (w : V → ℝ),
    (∀ x, 0 < w x) →
    mostarW G w ≤ (∑ x, w x) * Fintype.card G.edgeSet - 2 * univ.inf' (univ_nonempty_iff.mpr c.nonempty) (sigmaW G w) ∧
    (mostarW G w = (∑ x, w x) * Fintype.card G.edgeSet - 2 * univ.inf' (univ_nonempty_iff.mpr c.nonempty) (sigmaW G w)
      ↔ G.IsTree)

end LeanProofs.OCP.GraphHunt2Mostar.Paper
