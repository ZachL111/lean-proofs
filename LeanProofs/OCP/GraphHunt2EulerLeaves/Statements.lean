import LeanProofs.OCP.GraphHunt2EulerDiameter.Statements
import LeanProofs.Common.GreedyTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Statements: "The minimum Euler-Sombor index with a prescribed number of leaves"
(open-conjectures-public, problems/graph-hunt-2/euler-leaves, source commit ba5d7c6)

Definitions and statements only. Graphs are simple graphs on `Fin n`. The index is the Euler-Diameter paper's
`I f G = Σ_{uv ∈ E(G)} f(d_u, d_v)` (`LeanProofs.OCP.GraphHunt2EulerDiameter.Paper.I`) with
`f = fl 1`, `fl 1 x y = √(x² + 1·x·y + y²)`, the Euler-Sombor weight `f(x,y) = √(x²+xy+y²)` of the paper.

The paper's standing assumption (Section 1): `n ≥ 3` and `2 ≤ k ≤ n - 1`, with `p = n - k`,
`M = 2n - 2 - k`, `q = M / p`. "Minimizer" means a connected graph of order `n` with exactly `k` leaves
(vertices of degree one) whose index is least among all such graphs.

Rooted trees: for a root `r`, `u` is the parent of `v` when `u ~ v` and `dist(r,u) + 1 = dist(r,v)`
(`LeanProofs.greedyParent`); the ordering condition of Lemma 3 is `LeanProofs.greedyOrdered`: every child of a
higher-degree parent has degree at least that of every child of a strictly lower-degree parent.
-/

namespace LeanProofs.OCP.GraphHunt2EulerLeaves

open SimpleGraph Classical
open LeanProofs.OCP.GraphHunt2EulerDiameter.Paper (I fl)

variable {n : ℕ}

/-- The number of leaves (vertices of degree one). -/
noncomputable def leafCount (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun v => G.degree v = 1).card

/-- Admissible graphs: connected, order `n` (vertex type `Fin n`), exactly `k` leaves. -/
def Adm (n k : ℕ) (G : SimpleGraph (Fin n)) : Prop := G.Connected ∧ leafCount G = k

/-- `G` minimizes the Euler-Sombor index among connected graphs of order `n` with `k` leaves. -/
def IsMin (n k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  Adm n k G ∧ ∀ H : SimpleGraph (Fin n), Adm n k H → I (fl 1) G ≤ I (fl 1) H

/-- The internal degree multiset: the degrees of the vertices of degree at least two. -/
noncomputable def internalDegrees (G : SimpleGraph (Fin n)) : Multiset ℕ :=
  (Finset.univ.filter fun v => 2 ≤ G.degree v).val.map fun v => G.degree v

/-- The degree multiset of `G`. -/
noncomputable def degreeMultiset (G : SimpleGraph (Fin n)) : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- `p = n - k`. -/
def pp (n k : ℕ) : ℕ := n - k

/-- `M = 2n - 2 - k`. -/
def MM (n k : ℕ) : ℕ := 2 * n - 2 - k

/-- `q = M / p`. -/
noncomputable def q (n k : ℕ) : ℝ := (MM n k : ℝ) / (pp n k : ℝ)

/-- A list (multiset) is balanced when its entries differ by at most one. -/
def Balanced (D : Multiset ℕ) : Prop := ∀ a ∈ D, ∀ b ∈ D, a ≤ b + 1

/-- The balanced list of length `p` and sum `M` (unique up to order): `M mod p` copies of `⌊M/p⌋ + 1` and
`p - M mod p` copies of `⌊M/p⌋`. -/
def balancedList (p M : ℕ) : Multiset ℕ :=
  Multiset.replicate (M % p) (M / p + 1) + Multiset.replicate (p - M % p) (M / p)

/-- The sorted sum of Lemma 3 for an internal degree list `D` with `k` ones appended: the greedy value
`LeanProofs.greedyTreeValue (fl 1)` of the full list. Sort decreasingly; the root has the maximum degree `d₁`;
parent slots are `d₁` copies of `d₁` and `d - 1` copies of each other degree `d` (the ones give no slots);
children are the other internal degrees followed by the `k` ones; pair the two decreasing lists in order and sum
`f` over the pairs. -/
noncomputable def sortedSum (k : ℕ) (D : Multiset ℕ) : ℝ :=
  LeanProofs.greedyTreeValue (fl 1) (D + Multiset.replicate k 1)

/-- `r` has maximum degree in `G`. -/
def IsMaxDegree (G : SimpleGraph (Fin n)) (r : Fin n) : Prop := ∀ v, G.degree v ≤ G.degree r

/-- The number `t` of copies of `17` in Theorem 1(2), eq. (1), with `r = M - 15p`:
`t = 0` if `r < 15`, otherwise `max(0, min(⌊(p-2)/16⌋, ⌊(15r+2-p)/14⌋, ⌊(r+3)/17⌋))` (floors of integers,
computed in `ℤ`; integer division by a positive divisor is the floor). -/
def tCount (p r : ℤ) : ℤ :=
  if r < 15 then 0 else max 0 (min ((p - 2) / 16) (min ((15 * r + 2 - p) / 14) ((r + 3) / 17)))

/-- The internal degree list prescribed by Theorem 1: for `q ≤ 15` the balanced list of length `p` and sum
`M`; for `q > 15` (used only for `15 < q ≤ 16`) `t` copies of `17`, `r - 2t` of `16` and `p - r + t` of `15`,
with `r = M - 15p` and `t = tCount p r`. -/
noncomputable def ruleList (n k : ℕ) : Multiset ℕ :=
  if q n k ≤ 15 then balancedList (pp n k) (MM n k) else
    let p : ℤ := pp n k
    let r : ℤ := (MM n k : ℤ) - 15 * p
    let t := tCount p r
    Multiset.replicate t.toNat 17 + Multiset.replicate (r - 2 * t).toNat 16 +
      Multiset.replicate (p - r + t).toNat 15

/-- **Theorem 1** (Theorem `thm:main`, page 1). Let `n ≥ 3`, `2 ≤ k ≤ n - 1`. Every minimizer is a tree. For
`q ≤ 16` the internal degree multiset of every minimizer is the list `ruleList n k` of rules (1) and (2); the
minimum of the index is the sorted sum of Lemma 3 for that list; and the minimizers are exactly the trees with
that internal degree list satisfying the ordering condition of Lemma 3. Reading of "its ordering condition
describes all minimizers": every minimizer satisfies the condition for every root of maximum degree, and every
tree with this internal degree list satisfying it for some root of maximum degree is a minimizer. -/
def Theorem_1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
    (∀ G : SimpleGraph (Fin n), IsMin n k G → G.IsTree) ∧
    (q n k ≤ 16 →
      (∀ G : SimpleGraph (Fin n), IsMin n k G → internalDegrees G = ruleList n k) ∧
      (∃ G : SimpleGraph (Fin n), Adm n k G ∧ I (fl 1) G = sortedSum k (ruleList n k)) ∧
      (∀ G : SimpleGraph (Fin n), Adm n k G → sortedSum k (ruleList n k) ≤ I (fl 1) G) ∧
      (∀ G : SimpleGraph (Fin n), IsMin n k G → ∀ r, IsMaxDegree G r → LeanProofs.greedyOrdered G r) ∧
      (∀ G : SimpleGraph (Fin n), G.IsTree → internalDegrees G = ruleList n k →
        (∃ r, IsMaxDegree G r ∧ LeanProofs.greedyOrdered G r) → IsMin n k G))

/-- **Lemma 2** (Lemma `lem:tree`, page 2). If `n ≥ 3` and `2 ≤ k ≤ n - 1`, every minimizer is a tree. -/
def Lemma_2 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → ∀ G : SimpleGraph (Fin n), IsMin n k G → G.IsTree

/-- **Lemma 3** (Lemma `lem:slots`, page 2). Under the standing assumption, take any `p = n - k` integers at
least two with sum `M` and append `k` ones. The sorted sum `C` is the minimum of the index over trees with this
degree list (and it is attained), and a tree with this degree list attains it precisely when it satisfies the
ordering condition for the chosen root of maximum degree (stated for every such root). -/
def Lemma_3 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
    ∀ D : Multiset ℕ, Multiset.card D = pp n k → (∀ d ∈ D, 2 ≤ d) → D.sum = MM n k →
      (∃ T : SimpleGraph (Fin n), T.IsTree ∧ degreeMultiset T = D + Multiset.replicate k 1 ∧
        I (fl 1) T = sortedSum k D) ∧
      ∀ T : SimpleGraph (Fin n), T.IsTree → degreeMultiset T = D + Multiset.replicate k 1 →
        sortedSum k D ≤ I (fl 1) T ∧
        ∀ r, IsMaxDegree T r → (I (fl 1) T = sortedSum k D ↔ LeanProofs.greedyOrdered T r)

/-- **Lemma 4** (Lemma `lem:band`, page 3). If the largest and smallest internal degrees `a, b` of a minimizing
tree satisfy `a ≥ b + 2`, then `b ≥ 15`; if moreover `b = 15`, then `a = 17`. -/
def Lemma_4 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → ∀ G : SimpleGraph (Fin n), IsMin n k G → G.IsTree →
    ∀ u v : Fin n, IsMaxDegree G u → 2 ≤ G.degree v → (∀ w, 2 ≤ G.degree w → G.degree v ≤ G.degree w) →
      G.degree v + 2 ≤ G.degree u → 15 ≤ G.degree v ∧ (G.degree v = 15 → G.degree u = 17)

/-- The list of Proposition 5 for a root degree `a`: one `a` and the balanced list of length `p - 1` and sum
`M - a`. -/
def starList (n k a : ℕ) : Multiset ℕ := a ::ₘ balancedList (pp n k - 1) (MM n k - a)

/-- `C(a)` of eq. (star): `(a - p + 1) f(a,1) + Σ_{j=2}^p ((d_j - 1) f(d_j,1) + f(a,d_j))` over the balanced
list `d_2, …, d_p` of sum `M - a`. -/
noncomputable def Cstar (n k a : ℕ) : ℝ :=
  ((a : ℝ) - pp n k + 1) * fl 1 a 1 +
    ((balancedList (pp n k - 1) (MM n k - a)).map fun d : ℕ => ((d : ℝ) - 1) * fl 1 d 1 + fl 1 a d).sum

/-- **Proposition 5** (Proposition `prop:star`, page 5). Suppose `p ≥ 2` and `q > p - 2`. For each
`⌈q⌉ ≤ a ≤ k` the sorted sum of `starList a` is `C(a)`. Keeping precisely the `a` minimizing `C(a)` and applying
Lemma 3 gives all minimizers (stated as: every minimizer is a tree whose internal list is `starList a` for a
minimizing `a` and which satisfies the ordering condition for every root of maximum degree; every tree with such
a list satisfying the ordering condition for some root of maximum degree is a minimizer). The forward differences
of `C(a)` strictly increase. -/
def Proposition_5 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 → 2 ≤ pp n k → (pp n k : ℝ) - 2 < q n k →
    (∀ a : ℕ, ⌈q n k⌉ ≤ (a : ℤ) → a ≤ k → sortedSum k (starList n k a) = Cstar n k a) ∧
    (∀ G : SimpleGraph (Fin n), IsMin n k G → G.IsTree ∧
      (∃ a : ℕ, ⌈q n k⌉ ≤ (a : ℤ) ∧ a ≤ k ∧
        (∀ a' : ℕ, ⌈q n k⌉ ≤ (a' : ℤ) → a' ≤ k → Cstar n k a ≤ Cstar n k a') ∧
        internalDegrees G = starList n k a) ∧
      ∀ r, IsMaxDegree G r → LeanProofs.greedyOrdered G r) ∧
    (∀ G : SimpleGraph (Fin n), G.IsTree →
      (∃ a : ℕ, ⌈q n k⌉ ≤ (a : ℤ) ∧ a ≤ k ∧
        (∀ a' : ℕ, ⌈q n k⌉ ≤ (a' : ℤ) → a' ≤ k → Cstar n k a ≤ Cstar n k a') ∧
        internalDegrees G = starList n k a) →
      (∃ r, IsMaxDegree G r ∧ LeanProofs.greedyOrdered G r) → IsMin n k G) ∧
    (∀ a : ℕ, ⌈q n k⌉ ≤ (a : ℤ) → a + 2 ≤ k →
      Cstar n k (a + 1) - Cstar n k a < Cstar n k (a + 2) - Cstar n k (a + 1))

/-- **Corollary 6** (Corollary `cor:first`, page 5). The smallest order admitting an unbalanced minimizing
internal degree list with `k ≥ 2` is `269`: some minimizer of order `269` with some `k ≥ 2` leaves has an
unbalanced internal degree list, and every minimizer of order `n < 269` with `k ≥ 2` leaves has a balanced one. -/
def Corollary_6 : Prop :=
  (∃ k : ℕ, 2 ≤ k ∧ ∃ G : SimpleGraph (Fin 269), IsMin 269 k G ∧ ¬ Balanced (internalDegrees G)) ∧
  ∀ n k : ℕ, n < 269 → 2 ≤ k → ∀ G : SimpleGraph (Fin n), IsMin n k G → Balanced (internalDegrees G)

/-! ### Section 6: the core recurrence -/

/-- `h(d) = d f(d,1)`. -/
noncomputable def hh (d : ℕ) : ℝ := d * fl 1 d 1

/-- `g(d,u) = f(d,u) - f(d,1) - f(u,1)`. -/
noncomputable def gg (d u : ℕ) : ℝ := fl 1 d u - fl 1 d 1 - fl 1 u 1

/-- The tables of Theorem 7 for labels in `[2, k]`, computed by the recurrences, with `+∞ = ⊤`:
`tab k j false 0 y u = F(j, y, u)` and `tab k j true d y t = H(d, j, y, t)`.
* `F(0, y, u) = ⊤`; for `j ≥ 1`, `F(j,y,u) = h(u) + min_{0 ≤ t ≤ min(j-1,u-1)} H(u, j-1, y-u, t)`
  (`⊤` if `y < u`);
* `H(d, 0, 0, 0) = 0` and `H(d, j, y, 0) = ⊤` otherwise; for `t > 0`,
  `H(d,j,y,t) = min_{1 ≤ i ≤ j, 0 ≤ z ≤ y, 2 ≤ u ≤ k} (F(i,z,u) + g(d,u) + H(d,j-i,y-z,t-1))`. -/
noncomputable def tab (k : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → WithTop ℝ
  | j, false, _, y, u =>
      if hj : j = 0 then ⊤ else
        if u ≤ y then
          ((hh u : ℝ) : WithTop ℝ) + (Finset.range (min (j - 1) (u - 1) + 1)).inf fun t =>
            tab k (j - 1) true u (y - u) t
        else ⊤
  | j, true, d, y, t =>
      if t = 0 then (if j = 0 ∧ y = 0 then 0 else ⊤) else
        (Finset.Icc 1 j).attach.inf fun i =>
          (Finset.range (y + 1)).inf fun z => (Finset.Icc 2 k).inf fun u =>
            tab k i.1 false 0 z u + ((gg d u : ℝ) : WithTop ℝ) + tab k (j - i.1) true d (y - z) (t - 1)
termination_by j b => 2 * j + if b then 1 else 0
decreasing_by
  all_goals simp_wf
  · omega
  · have := (Finset.mem_Icc.mp i.2).2; omega
  · have h1 := (Finset.mem_Icc.mp i.2).1; have h2 := (Finset.mem_Icc.mp i.2).2; omega

/-- The answer (eq. (answer)): `min_{2 ≤ d ≤ k, 0 ≤ t ≤ min(p-1, d)} (h(d) + H(d, p-1, M-d, t))` (`⊤` for
`d > M`). -/
noncomputable def answer (n k : ℕ) : WithTop ℝ :=
  (Finset.Icc 2 k).inf fun d => if d ≤ MM n k then
    (Finset.range (min (pp n k - 1) d + 1)).inf fun t =>
      ((hh d : ℝ) : WithTop ℝ) + tab k (pp n k - 1) true d (MM n k - d) t
  else ⊤

/-- `w` lies in the branch of `v` when `G` is rooted at `c` (`v` is on the path from `c` to `w`). -/
def InBranch (G : SimpleGraph (Fin n)) (c v w : Fin n) : Prop := G.dist c w = G.dist c v + G.dist v w

/-- The core vertices of the branch of `v` (core = vertices of degree at least two). -/
noncomputable def branchCore (G : SimpleGraph (Fin n)) (c v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => 2 ≤ G.degree w ∧ InBranch G c v w

/-- The value of the branch of `v`: `Σ h(d_w)` over its core vertices plus `Σ g(d_x, d_y)` over the core edges
inside it (the edge to the parent is excluded). -/
noncomputable def branchValue (G : SimpleGraph (Fin n)) (c v : Fin n) : ℝ :=
  (∑ w ∈ branchCore G c v, hh (G.degree w)) +
    ∑ x ∈ branchCore G c v, ∑ y ∈ branchCore G c v,
      if x < y ∧ G.Adj x y then gg (G.degree x) (G.degree y) else 0

/-- **Theorem 7** (Theorem `thm:dp`, page 6). Under the standing assumption, the minimum index equals the
answer computed from the recurrences, and retaining every tying choice gives exactly the minimizing trees.
Reading of the tie clause: a graph is a minimizer exactly when it is a tree which, rooted at some core vertex
`c` (labels = degrees), has every core branch optimal (`branchValue = F(j, y, u)` for its number `j` of core
vertices, total label `y` and root label `u`) and total value equal to the answer; this is the set of trees
assembled from tying choices of the recurrences, with roots and orders forgotten. The operation counts in the
text after the theorem are not part of the statement. -/
def Theorem_7 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → k ≤ n - 1 →
    (∃ G : SimpleGraph (Fin n), Adm n k G ∧ ((I (fl 1) G : ℝ) : WithTop ℝ) = answer n k) ∧
    (∀ G : SimpleGraph (Fin n), Adm n k G → answer n k ≤ ((I (fl 1) G : ℝ) : WithTop ℝ)) ∧
    (∀ G : SimpleGraph (Fin n), Adm n k G →
      (IsMin n k G ↔ G.IsTree ∧ ∃ c : Fin n, 2 ≤ G.degree c ∧
        (∀ v : Fin n, 2 ≤ G.degree v → v ≠ c →
          ((branchValue G c v : ℝ) : WithTop ℝ) =
            tab k (branchCore G c v).card false 0 (∑ w ∈ branchCore G c v, G.degree w) (G.degree v)) ∧
        ((I (fl 1) G : ℝ) : WithTop ℝ) = answer n k))

end LeanProofs.OCP.GraphHunt2EulerLeaves
