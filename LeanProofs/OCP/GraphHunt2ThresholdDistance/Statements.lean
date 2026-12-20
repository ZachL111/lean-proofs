import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.List.Sort
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The largest Euclidean threshold distance of a tree (open-conjectures-public, graph-hunt-2/threshold-distance)

Definitions and statements only. Source: `problems/graph-hunt-2/threshold-distance/main.tex`.

Definitions follow Section 1 of the paper (which follows King, Definition 1): a threshold graph is obtained from
one vertex by successively adding either an isolated vertex or a vertex adjacent to all existing vertices; a
threshold partition of length `n` is the nonincreasing degree sequence of such a graph on `n` vertices;
`δ(d)² = min_τ Σ_i (d_i - τ_i)²` over threshold partitions `τ` of length `n` (the minimizing threshold graph may be
disconnected and have a different number of edges); `δ(G)` is this distance at the degree partition of `G`.
-/

namespace LeanProofs.OCP.GraphHunt2ThresholdDistance

open SimpleGraph

/-- One step of the threshold construction, on the list of current degrees (in creation order): add an
isolated vertex (`false`) or a vertex adjacent to all existing vertices (`true`). -/
def step (ds : List ℕ) (b : Bool) : List ℕ :=
  if b then ds.map (· + 1) ++ [ds.length] else ds ++ [0]

/-- Degrees, in creation order, of the threshold graph built from one vertex by the choices `s`. It has
`s.length + 1` vertices. -/
def creationDegrees (s : List Bool) : List ℕ := s.foldl step [0]

/-- Sort a list of naturals into nonincreasing order. -/
def sortDesc (l : List ℕ) : List ℕ := l.insertionSort (fun a b => b ≤ a)

/-- `τ` is a threshold partition of length `n`: the nonincreasing degree sequence of a threshold graph on `n`
vertices. -/
def IsThresholdPartition (n : ℕ) (τ : List ℕ) : Prop :=
  ∃ s : List Bool, s.length + 1 = n ∧ τ = sortDesc (creationDegrees s)

/-- Squared Euclidean distance `Σ_i (d_i - τ_i)²` between two lists (of equal length in every use). -/
def sqDist (d τ : List ℕ) : ℕ := (List.zipWith (fun a b => ((a : ℤ) - b).natAbs ^ 2) d τ).sum

/-- King's squared threshold distance `δ(d)²` of a list `d` of length `n`. -/
noncomputable def delta2 (n : ℕ) (d : List ℕ) : ℕ :=
  sInf {x | ∃ τ, IsThresholdPartition n τ ∧ x = sqDist d τ}

/-- Degree of `v` in `G`, with no decidability assumption. -/
noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ := Nat.card (G.neighborSet v)

/-- The degree partition of a graph on `Fin n`: its degrees in nonincreasing order. -/
noncomputable def degreePartition {n : ℕ} (G : SimpleGraph (Fin n)) : List ℕ :=
  sortDesc (List.ofFn fun i => deg G i)

/-- `δ(G)²`, the squared threshold distance of a graph on `Fin n`. -/
noncomputable def graphDelta2 {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := delta2 n (degreePartition G)

/-- The largest squared threshold distance of a tree of order `n`. -/
noncomputable def maxTreeDelta2 (n : ℕ) : ℕ :=
  sSup {x | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ x = graphDelta2 T}

/-! ## The parameters of Theorem 1 (equation (1) of the paper): `N = n - 2`, `N = m h + r` with `0 ≤ r < m`. -/

/-- `F_m = (m+3)N - (4m³+15m²+17m)/3` (the division is exact). -/
def Fm (n m : ℕ) : ℤ := (m + 3) * ((n : ℤ) - 2) - (4 * (m : ℤ) ^ 3 + 15 * m ^ 2 + 17 * m) / 3

/-- `B_m = F_m - r(m-r)` with `r = N mod m`. -/
def Bm (n m : ℕ) : ℤ := Fm n m - (((n - 2) % m : ℕ) : ℤ) * ((m : ℤ) - (((n - 2) % m : ℕ) : ℤ))

/-- `m ≥ 1` is admissible if `h = ⌊N/m⌋ ≥ 2m + 2`. -/
def Admissible (n m : ℕ) : Prop := 1 ≤ m ∧ 2 * m + 2 ≤ (n - 2) / m

/-- The list of parameter `m`: `h` entries `m+1`, one entry `r+1` if `r > 0`, and ones to fill `n` positions. -/
def paramList (n m : ℕ) : List ℕ :=
  let h := (n - 2) / m
  let r := (n - 2) % m
  List.replicate h (m + 1) ++ (if 0 < r then [r + 1] else []) ++
    List.replicate (n - h - (if 0 < r then 1 else 0)) 1

/-- `max_{m admissible} B_m`. -/
noncomputable def Bmax (n : ℕ) : ℤ := sSup {B | ∃ m, Admissible n m ∧ B = Bm n m}

/-- **Theorem 1** (Theorem `thm:maximum`, page 1). For every `n ≥ 6` the largest squared threshold distance of
a tree is `max_{m admissible} B_m`. The maximizing degree partitions are exactly the lists of the maximizing
parameters, with one additional partition when `n = 6`, namely `(3,3,1,1,1,1)`. Every tree with any of these
partitions attains the maximum.

"Exactly" is an equality of two sets of partitions: the last conjunct gives one inclusion and the converse for
trees, and the two realizability conjuncts say that each listed partition (the list of every maximizing admissible
`m`, and `(3,3,1,1,1,1)` when `n = 6`) is the degree partition of some tree on `n` vertices. -/
def Theorem_1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    (∀ T : SimpleGraph (Fin n), T.IsTree → (graphDelta2 T : ℤ) ≤ Bmax n) ∧
    (∃ T : SimpleGraph (Fin n), T.IsTree ∧ (graphDelta2 T : ℤ) = Bmax n) ∧
    (∀ m, Admissible n m → Bm n m = Bmax n →
      ∃ T : SimpleGraph (Fin n), T.IsTree ∧ degreePartition T = paramList n m) ∧
    (n = 6 → ∃ T : SimpleGraph (Fin n), T.IsTree ∧ degreePartition T = [3, 3, 1, 1, 1, 1]) ∧
    (∀ T : SimpleGraph (Fin n), T.IsTree →
      ((graphDelta2 T : ℤ) = Bmax n ↔
        ((∃ m, Admissible n m ∧ Bm n m = Bmax n ∧ degreePartition T = paramList n m) ∨
          (n = 6 ∧ degreePartition T = [3, 3, 1, 1, 1, 1]))))

/-- **Theorem 2** (Theorem `thm:formula`, page 2). For nonincreasing integers `n-1 ≥ d_1 ≥ ⋯ ≥ d_n ≥ 0` put
`b_i = d_i - i + 1`. Then `δ(d)² = Σ_i d_i² - 2 Σ_{i<j} (b_i + b_j)_+`. All nearest threshold partitions arise from
the graphs on `1,…,n` containing all pairs `i<j` with `b_i+b_j>0`, any subset of the pairs with `b_i+b_j=0`, and
no other edges. Vertices are indexed from `0` here, so `b_i = d_i - i`. The paper's setting has `n ≥ 1` (a
threshold graph starts from one vertex). -/
def Theorem_2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin n → ℕ, Antitone d → (∀ i, d i ≤ n - 1) →
    let b : Fin n → ℤ := fun i => (d i : ℤ) - (i : ℕ)
    ((delta2 n (List.ofFn d) : ℤ) =
        ∑ i, ((d i : ℤ)) ^ 2 - 2 * ∑ i, ∑ j, if i < j then max (b i + b j) 0 else 0) ∧
    ∀ τ : List ℕ, (IsThresholdPartition n τ ∧ sqDist (List.ofFn d) τ = delta2 n (List.ofFn d)) ↔
      ∃ E : Finset (Fin n × Fin n),
        (∀ i j, i < j → 0 < b i + b j → (i, j) ∈ E) ∧
        (∀ p ∈ E, p.1 < p.2 ∧ 0 ≤ b p.1 + b p.2) ∧
        τ = sortDesc (List.ofFn fun k => (E.filter fun p => p.1 = k ∨ p.2 = k).card)

/-- **Corollary 4** (page 5). The path is the unique maximizing tree for `7 ≤ n ≤ 31`. It ties at `n = 6, 32, 33`
and is strictly suboptimal for every `n ≥ 34`. As `n → ∞` the largest squared distance is `n^{3/2}/3 + O(n)`. -/
def Corollary_4 : Prop :=
  (∀ n : ℕ, 7 ≤ n → n ≤ 31 → ∀ T : SimpleGraph (Fin n), T.IsTree → IsEmpty (T ≃g pathGraph n) →
      graphDelta2 T < graphDelta2 (pathGraph n)) ∧
  (∀ n ∈ ({6, 32, 33} : Finset ℕ),
      (∀ T : SimpleGraph (Fin n), T.IsTree → graphDelta2 T ≤ graphDelta2 (pathGraph n)) ∧
      ∃ T : SimpleGraph (Fin n), T.IsTree ∧ IsEmpty (T ≃g pathGraph n) ∧
        graphDelta2 T = graphDelta2 (pathGraph n)) ∧
  (∀ n : ℕ, 34 ≤ n → ∃ T : SimpleGraph (Fin n), T.IsTree ∧ graphDelta2 (pathGraph n) < graphDelta2 T) ∧
  (∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      |(maxTreeDelta2 n : ℝ) - (n : ℝ) ^ ((3 : ℝ) / 2) / 3| ≤ C * n)

/-- Number of leaves (vertices of degree one). -/
noncomputable def leaves {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := Nat.card {v // deg G v = 1}

/-- Cyclomatic number `μ = |E(G)| - n + 1`. -/
noncomputable def cyclomatic {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ := (Nat.card G.edgeSet : ℤ) - n + 1

/-- **Theorem 5** (Theorem `thm:lower`, page 6). Let `G` be connected of order `n ≥ 2`, with `ℓ` leaves,
`r = n - ℓ` nonleaves and cyclomatic number `μ`. Every such graph satisfies `δ(G)² ≥ 2(r - 2 - μ)`. For every
`μ ≥ 0`, `r ≥ μ + 3` and `ℓ ≥ r - 1 - μ` this is attained by a connected graph with those parameters. In
particular the best universal constant in `δ(T)² ≥ c(r - 3)` for trees is `c = 2`. -/
def Theorem_5 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
      2 * (((n - leaves G : ℕ) : ℤ) - 2 - cyclomatic G) ≤ graphDelta2 G) ∧
  (∀ μ r ℓ : ℕ, μ + 3 ≤ r → (r : ℤ) - 1 - μ ≤ ℓ →
      ∃ G : SimpleGraph (Fin (r + ℓ)), G.Connected ∧ leaves G = ℓ ∧ cyclomatic G = μ ∧
        (graphDelta2 G : ℤ) = 2 * ((r : ℤ) - 2 - μ)) ∧
  ((∀ n : ℕ, 2 ≤ n → ∀ T : SimpleGraph (Fin n), T.IsTree →
      (2 : ℝ) * (((n - leaves T : ℕ) : ℝ) - 3) ≤ graphDelta2 T) ∧
    ∀ c : ℝ, 2 < c → ∃ n : ℕ, 2 ≤ n ∧ ∃ T : SimpleGraph (Fin n), T.IsTree ∧
      (graphDelta2 T : ℝ) < c * (((n - leaves T : ℕ) : ℝ) - 3))

/-- **King's Conjecture 1** as restated in Section 1 of the paper: King [Theorem 5 and Conjecture 1] obtains
`δ(P_n)² = 4(n - 5)` for `n ≥ 6` and asks whether the path uniquely maximizes the distance among trees of that
order. Read as: for every `n ≥ 6`, every tree of order `n` that is not isomorphic to the path has strictly smaller
squared distance than the path. (Copied from the paper's restatement; King's original text was not consulted.) -/
def KingConjecture1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ T : SimpleGraph (Fin n), T.IsTree → IsEmpty (T ≃g pathGraph n) →
    graphDelta2 T < graphDelta2 (pathGraph n)

end LeanProofs.OCP.GraphHunt2ThresholdDistance
