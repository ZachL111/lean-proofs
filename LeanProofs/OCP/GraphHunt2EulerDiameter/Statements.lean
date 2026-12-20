import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Statements: "Maximizing Euler-Sombor type indices at fixed order and diameter"
(open-conjectures-public, problems/graph-hunt-2/euler-diameter, source commit ba5d7c6)

`I_f(G) = Σ_{uv ∈ E(G)} f(d_u, d_v)` for a symmetric weight `f` on pairs of positive integers,
`f_λ(x, y) = √(x² + λxy + y²)`. Graphs are simple graphs on `Fin n`; the diameter is Mathlib's
`SimpleGraph.diam`. `P_{n,d}(i)` replaces `v_i` on a path `v_0, …, v_d` by `s = n - d` pairwise adjacent
vertices, each adjacent to `v_{i-1}` and `v_{i+1}`: we realise it on `Fin n` by a layer function and
"adjacent iff distinct with layers differing by at most one".
-/

namespace LeanProofs.OCP.GraphHunt2EulerDiameter.Paper

open SimpleGraph Finset Classical

/-- `I_f(G)`. -/
noncomputable def I {n : ℕ} (f : ℕ → ℕ → ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y => f (G.degree x) (G.degree y) + f (G.degree y) (G.degree x),
    fun _ _ => add_comm _ _⟩ e / 2

/-- `f_λ(x, y) = √(x² + λxy + y²)`. -/
noncomputable def fl (l : ℝ) (x y : ℕ) : ℝ := Real.sqrt ((x : ℝ) ^ 2 + l * x * y + (y : ℝ) ^ 2)

/-- The layer of vertex `k` in `P_{n,d}(i)`: `0, …, i-1`, then `s = n-d` vertices in layer `i`, then
`i+1, …, d`. -/
def layer (n d i : ℕ) (k : ℕ) : ℕ := if k < i then k else if k < i + (n - d) then i else k - (n - d) + 1

/-- `P_{n,d}(i)`. -/
def P (n d i : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ layer n d i x ≤ layer n d i y + 1 ∧ layer n d i y ≤ layer n d i x + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The maximizer claimed by Theorem 1. -/
def target (n d : ℕ) : SimpleGraph (Fin n) := if d = 1 then ⊤ else if d ≤ 3 then P n d 1 else P n d 2

/-- `G` maximizes `I_f` among connected graphs of order `n` and diameter `d`. -/
def IsMax {n : ℕ} (f : ℕ → ℕ → ℝ) (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ G.diam = d ∧ ∀ H : SimpleGraph (Fin n), H.Connected → H.diam = d → I f H ≤ I f G

/-- Theorem 1 (sombor, p. 1). Fix `n ≥ 2`, `1 ≤ d ≤ n-1`, `0 ≤ λ < 2`. Among connected graphs of order
`n` and diameter `d`, the unique maximizer of `I_{f_λ}`, up to isomorphism, is `K_n` (`d = 1`),
`P_{n,d}(1)` (`d = 2, 3`), `P_{n,d}(2)` (`d ≥ 4`). -/
def Theorem_1 : Prop :=
  ∀ n d : ℕ, ∀ l : ℝ, 2 ≤ n → 1 ≤ d → d ≤ n - 1 → 0 ≤ l → l < 2 →
    IsMax (fl l) d (target n d) ∧
    ∀ G : SimpleGraph (Fin n), IsMax (fl l) d G ↔ Nonempty (G ≃g target n d)

/-- The hypotheses on `f` in Section 2: symmetric, positive, strictly increasing in each coordinate,
and convex along rows, columns and both diagonals (eq. (3)) on the positive integer quadrant. -/
def Hyp (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ x y, f x y = f y x) ∧ (∀ x y, 1 ≤ x → 1 ≤ y → 0 < f x y) ∧
  (∀ x y, 1 ≤ x → 1 ≤ y → f x y < f (x + 1) y) ∧
  (∀ x y, 2 ≤ x → 1 ≤ y → 2 * f x y ≤ f (x + 1) y + f (x - 1) y) ∧
  (∀ x y, 1 ≤ x → 2 ≤ y → 2 * f x y ≤ f x (y + 1) + f x (y - 1)) ∧
  (∀ x y, 2 ≤ x → 2 ≤ y → 2 * f x y ≤ f (x + 1) (y + 1) + f (x - 1) (y - 1)) ∧
  (∀ x y, 2 ≤ x → 2 ≤ y → 2 * f x y ≤ f (x + 1) (y - 1) + f (x - 1) (y + 1))

/-- The quantity `B = f(2,2) - f(2,1) - f(D,2) + f(D,1)` with `D = s + 1` (eq. (5)). -/
noncomputable def Bq (f : ℕ → ℕ → ℝ) (n d : ℕ) : ℝ := f 2 2 - f 2 1 - f (n - d + 1) 2 + f (n - d + 1) 1

/-- The maximizing positions for `d ≥ 6` by the sign of `B`. -/
def positions (f : ℕ → ℕ → ℝ) (n d i : ℕ) : Prop :=
  (0 < Bq f n d ∧ (i = 2 ∨ i = d - 2)) ∨ (Bq f n d = 0 ∧ 2 ≤ i ∧ i ≤ d - 2) ∨
  (Bq f n d < 0 ∧ 3 ≤ i ∧ i ≤ d - 3)

/-- Theorem 2 (general, p. 2). Under the hypotheses on `f`, if `d ≥ 2` and `s = n - d ≥ 2`, every
maximizer of `I_f` is a `P_{n,d}(i)`. For `d ≤ 5` the list of Theorem 1 still applies. For `d ≥ 6` the
full set of maximizing positions is given by the sign of `B`. For `s = 1` all positions describe the
path.

Readings: the `d ≤ 5` clause is stated for every `s ≥ 1` (the stronger reading: Theorem 1's list is for every
`1 ≤ d ≤ n - 1`); the `d ≥ 6` table is stated for `s ≥ 2` only, as the paper's table cannot hold for `s = 1`.
"All positions describe the path" is: for `s = 1` each `P_{n,d}(i)`, `1 ≤ i ≤ d - 1`, is isomorphic to the path
`SimpleGraph.pathGraph n`. -/
def Theorem_2 : Prop :=
  ∀ (f : ℕ → ℕ → ℝ), Hyp f → ∀ n d : ℕ, 2 ≤ d → d < n →
    (2 ≤ n - d → ∀ G : SimpleGraph (Fin n), IsMax f d G →
      ∃ i, 1 ≤ i ∧ i ≤ d - 1 ∧ Nonempty (G ≃g P n d i)) ∧
    (d ≤ 5 → ∀ G : SimpleGraph (Fin n), IsMax f d G ↔ Nonempty (G ≃g target n d)) ∧
    (2 ≤ n - d → 6 ≤ d → ∀ i, 1 ≤ i → i ≤ d - 1 → (IsMax f d (P n d i) ↔ positions f n d i)) ∧
    (n - d = 1 → ∀ i, 1 ≤ i → i ≤ d - 1 → Nonempty (P n d i ≃g SimpleGraph.pathGraph n))

/-- Corollary 5 (p. 4). Let `d ≥ 6` and `s ≥ 2`. For `f_2(x,y) = x + y` every `2 ≤ i ≤ d-2` maximizes.
For the elliptic Sombor weight `e(x,y) = (x+y)√(x²+y²)` the maximizing positions are exactly
`3 ≤ i ≤ d-3`. -/
def Corollary_5 : Prop :=
  ∀ n d : ℕ, 6 ≤ d → 2 ≤ n - d → d < n →
    (∀ i, 2 ≤ i → i ≤ d - 2 → IsMax (fun x y => (x : ℝ) + y) d (P n d i)) ∧
    (∀ i, 1 ≤ i → i ≤ d - 1 →
      (IsMax (fun x y => ((x : ℝ) + y) * Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) d (P n d i) ↔
        3 ≤ i ∧ i ≤ d - 3))

end LeanProofs.OCP.GraphHunt2EulerDiameter.Paper
