import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The greedy (sorted-pairing) value of a tree degree list

Shared by `graph-hunt-2/euler-leaves` (Lemma 3, "sorted sum") and `graph-hunt-2/elliptic-trees` (Theorem 3,
`V(d)`): for a degree list `d₁ ≥ d₂ ≥ ⋯ ≥ d_n` of a tree, the parent slots are `d₁` copies of `d₁` and `dᵢ - 1`
copies of each `dᵢ` (`i > 1`), the children are `d₂, …, d_n`; pair the two decreasing lists in order and sum the
edge weight `f` over the pairs. Leaves (`dᵢ = 1`) give no slots.
-/

namespace LeanProofs

/-- The greedy value of a degree multiset `D` for the edge weight `f` (see the module docstring). -/
noncomputable def greedyTreeValue (f : ℕ → ℕ → ℝ) (D : Multiset ℕ) : ℝ :=
  match D.sort (· ≥ ·) with
  | [] => 0
  | a :: rest =>
      (List.zipWith f (List.replicate a a ++ rest.flatMap fun d => List.replicate (d - 1) d) rest).sum

/-- The edge sum `Σ_{uv ∈ E(G)} f(d_u, d_v)` (symmetrized as `(f(d_u,d_v) + f(d_v,d_u))/2`, the same expression
as the index `I` of the graph-hunt-2 papers). -/
noncomputable def greedyEdgeSum {V : Type*} [Fintype V] (f : ℕ → ℕ → ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y => f (G.degree x) (G.degree y) + f (G.degree y) (G.degree x),
    fun _ _ => add_comm _ _⟩ e / 2

/-- `u` is the parent of `v` in `G` rooted at `r`: `u ~ v` and `dist(r,u) + 1 = dist(r,v)`. -/
def greedyParent {V : Type*} (G : SimpleGraph V) (r u v : V) : Prop := G.Adj u v ∧ G.dist r u + 1 = G.dist r v

/-- The parent-child ordering condition of the greedy tree for `G` rooted at `r` (degrees taken in `G`): there
are no two parent-child pairs `(u, x)`, `(w, y)` with `deg u > deg w` and `deg x < deg y`; that is, every child of
a higher-degree parent has degree at least that of every child of a strictly lower-degree parent. -/
def greedyOrdered {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Prop :=
  ∀ u w x y : V, greedyParent G r u x → greedyParent G r w y → G.degree w < G.degree u →
    G.degree y ≤ G.degree x

end LeanProofs
