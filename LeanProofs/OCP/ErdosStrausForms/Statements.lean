import Mathlib.Data.Int.GCD
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Group.Abs

/-!
# A factorization-free batch test for the Erdős–Straus equation (open-conjectures-public, erdos-straus-forms)

Definitions and statements only. Source: `problems/erdos-straus-forms/main.tex` at commit ba5d7c6.
Rows: T1 (line 73), L2 (line 99), L3 (line 109), T4 (line 178), L5 (line 182).

Only Lemma 3 is stated here. Theorems 1 and 4 and Lemmas 2 and 5 are claims about operation counts of
algorithms (`O_m(N^{5/4})` arithmetic operations, `O_m(N^{9/8} log² N)` work, `(1+k)(log N)^{O(1)}` operations) in
the unit-cost model of Dahan's Section 3; they need a model of computation, which is not chosen.

Reading choices for Lemma 3.
* The enumeration loops over integral matrices `Q = [[A, B], [B, C]]` with `AC - B² = D`, `|2B| ≤ A ≤ C`,
  `A > 0` (`IsLoopForm`), and over primitive columns `w = (a, b)` with `|a| ≤ √(2L/A)`, `|b| ≤ √(2L/C)`
  (`InRect`, written `A a² ≤ 2L` and `C b² ≤ 2L`, the same condition for integers). It sets `e = wᵀQw`, skips
  unless `2 ≤ e ≤ L` and `gcd(e, D) = 1`, chooses `v` with `det[w, v] = 1`, and returns `(e, h)` with
  `h = wᵀQv mod e`. `Returns D L Q w e h` says that the step at `(Q, w)` can return `(e, h)` for some admissible
  `v`. "With multiplicity at most 12" is read as: for each valid pair `(e, h)` the number of steps `(Q, w)`
  returning it is between `1` and `12`.
* The lemma's sentence "One may take `A ≤ √(4D/3)`" is stated as: every loop matrix has `3A² ≤ 4D`.
* A valid pair: `2 ≤ e ≤ L`, `0 ≤ h < e`, `gcd(e, D) = 1`, `h² ≡ -D (mod e)`.
-/

namespace LeanProofs.OCP.ErdosStrausForms

/-- A matrix `[[A, B], [B, C]]` of the loop: `AC - B² = D`, `|2B| ≤ A ≤ C`, `A > 0`. -/
def IsLoopForm (D A B C : ℤ) : Prop := A * C - B ^ 2 = D ∧ |2 * B| ≤ A ∧ A ≤ C ∧ 0 < A

/-- The column `(a, b)` is primitive and lies in the rectangle `|a| ≤ √(2L/A)`, `|b| ≤ √(2L/C)`. -/
def InRect (L A C a b : ℤ) : Prop := Int.gcd a b = 1 ∧ A * a ^ 2 ≤ 2 * L ∧ C * b ^ 2 ≤ 2 * L

/-- `wᵀ Q w'` for `Q = [[A, B], [B, C]]`, `w = (a, b)`, `w' = (a', b')`. -/
def bil (A B C a b a' b' : ℤ) : ℤ := A * a * a' + B * (a * b' + b * a') + C * b * b'

/-- The step at `Q = (A, B, C)` and `w = (a, b)` returns `(e, h)`: `e = wᵀQw` with `2 ≤ e ≤ L` and
`gcd(e, D) = 1`, and `h = wᵀQv mod e` for some `v = (c, d)` with `det[w, v] = ad - bc = 1`. -/
def Returns (D L A B C a b e h : ℤ) : Prop :=
  e = bil A B C a b a b ∧ 2 ≤ e ∧ e ≤ L ∧ Int.gcd e D = 1 ∧
    ∃ c d : ℤ, a * d - b * c = 1 ∧ h = bil A B C a b c d % e

/-- A pair `(e, h)` to be generated: `2 ≤ e ≤ L`, `0 ≤ h < e`, `gcd(e, D) = 1`, `h² ≡ -D (mod e)`. -/
def Valid (D L e h : ℤ) : Prop := 2 ≤ e ∧ e ≤ L ∧ 0 ≤ h ∧ h < e ∧ Int.gcd e D = 1 ∧ e ∣ h ^ 2 + D

/-- The steps `(A, B, C, a, b)` of the enumeration that return `(e, h)`. -/
def steps (D L e h : ℤ) : Set (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  {s | IsLoopForm D s.1 s.2.1 s.2.2.1 ∧ InRect L s.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧
    Returns D L s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 e h}

/-- Lemma 3 (page 2). Let `D ≥ 1` and `L ≥ 2` be integers. Every loop matrix has `A ≤ √(4D/3)`; every pair
returned is valid; and every valid pair `(e, h)` is returned by at least one and at most `12` steps `(Q, w)`. -/
def Lemma_3 : Prop :=
  ∀ D L : ℤ, 1 ≤ D → 2 ≤ L →
    (∀ A B C : ℤ, IsLoopForm D A B C → 3 * A ^ 2 ≤ 4 * D) ∧
    (∀ A B C a b e h : ℤ, IsLoopForm D A B C → InRect L A C a b → Returns D L A B C a b e h → Valid D L e h) ∧
    (∀ e h : ℤ, Valid D L e h → 1 ≤ (steps D L e h).ncard ∧ (steps D L e h).ncard ≤ 12)

end LeanProofs.OCP.ErdosStrausForms
