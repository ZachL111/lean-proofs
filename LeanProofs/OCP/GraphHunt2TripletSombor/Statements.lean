import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Statements: "The three conjectures of Ding, Zuo and Jahanbani on the triplet Sombor index"
(open-conjectures-public, problems/graph-hunt-2/triplet-sombor, source commit ba5d7c6)

`TSO(G) = Σ_{ {u,v,w} ∈ 𝒯(G) } √(d_u² + d_v² + d_w²)` over the unordered triples of distinct vertices
inducing a connected subgraph (definition as in the paper's Lean file `Triplet/Definition.lean`).
Uniqueness is up to isomorphism.
-/

namespace LeanProofs.OCP.GraphHunt2TripletSombor.Paper

open SimpleGraph Finset Classical

/-- The triplet Sombor index. -/
noncomputable def TSO {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ s ∈ (powersetCard 3 (univ : Finset V)).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x : ℝ) ^ 2)

/-- Connected unicyclic graphs: connected with as many edges as vertices. -/
def Unicyclic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := G.Connected ∧ G.edgeFinset.card = n

/-- A triangle `0, 1, 2` with a path of length `n - 3` attached at `2` (vertices `2, 3, …, n-1`). -/
def tadpole (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y : Fin n =>
    (x.val < 3 ∧ y.val < 3) ∨ (2 ≤ x.val ∧ y.val = x.val + 1)

/-- A star with centre `0` plus the edge `{1, 2}`. -/
def starPlusEdge (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y : Fin n => x.val = 0 ∨ (x.val = 1 ∧ y.val = 2)

/-- `F_{n,D}`: vertex `0` of degree `D` with `D - 1` legs of length one (vertices `1, …, D-1`) and one
leg of length `n - D` (`0 - D - (D+1) - ⋯ - (n-1)`). -/
def F (n D : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y : Fin n =>
    (x.val = 0 ∧ 1 ≤ y.val ∧ y.val ≤ D) ∨ (D ≤ x.val ∧ y.val = x.val + 1)

/-- Theorem 1 (DZJ Conjecture 1, p. 1). Among connected unicyclic graphs on `n ≥ 5` vertices the
minimum is attained uniquely by the triangle with a pendant path of length `n-3`; the second smallest
value is `2√3 n`, attained only by the cycle; the maximum is attained uniquely by a star plus an
edge. -/
def Theorem_1 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    Unicyclic (tadpole n) ∧ Unicyclic (cycleGraph n) ∧ Unicyclic (starPlusEdge n) ∧
    (∀ G : SimpleGraph (Fin n), Unicyclic G →
      TSO (tadpole n) ≤ TSO G ∧ (TSO G = TSO (tadpole n) ↔ Nonempty (G ≃g tadpole n))) ∧
    TSO (cycleGraph n) = 2 * Real.sqrt 3 * n ∧ TSO (tadpole n) < 2 * Real.sqrt 3 * n ∧
    (∀ G : SimpleGraph (Fin n), Unicyclic G → IsEmpty (G ≃g tadpole n) →
      2 * Real.sqrt 3 * n ≤ TSO G ∧ (TSO G = 2 * Real.sqrt 3 * n ↔ Nonempty (G ≃g cycleGraph n))) ∧
    (∀ G : SimpleGraph (Fin n), Unicyclic G →
      TSO G ≤ TSO (starPlusEdge n) ∧ (TSO G = TSO (starPlusEdge n) ↔ Nonempty (G ≃g starPlusEdge n)))

/-- Theorem 2 (DZJ Conjecture 2, p. 1). Among all triangle-free graphs on `n ≥ 4` vertices the unique
maximizer is `K_{⌊n/2⌋, ⌈n/2⌉}` (disconnected graphs included). -/
def Theorem_2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))).CliqueFree 3 ∧
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      TSO G ≤ TSO (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))) ∧
      (TSO G = TSO (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))) ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))))

/-- Theorem 3 (DZJ Conjecture 3, p. 1). For `n ≥ 6` the unique minimizer among trees other than the
path is `F_{n,3}`. More generally, for `3 ≤ D ≤ n - 3`, the unique minimizer among connected graphs of
order `n` and maximum degree `D` is `F_{n,D}`. -/
def Theorem_3 : Prop :=
  (∀ n : ℕ, 6 ≤ n →
    (F n 3).IsTree ∧ IsEmpty (F n 3 ≃g pathGraph n) ∧
    ∀ G : SimpleGraph (Fin n), G.IsTree → IsEmpty (G ≃g pathGraph n) →
      TSO (F n 3) ≤ TSO G ∧ (TSO G = TSO (F n 3) ↔ Nonempty (G ≃g F n 3))) ∧
  (∀ n D : ℕ, 3 ≤ D → D ≤ n - 3 →
    (F n D).Connected ∧ (F n D).maxDegree = D ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.maxDegree = D →
      TSO (F n D) ≤ TSO G ∧ (TSO G = TSO (F n D) ↔ Nonempty (G ≃g F n D)))

end LeanProofs.OCP.GraphHunt2TripletSombor.Paper
