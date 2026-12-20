import LeanProofs.Common.APFree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Round

/-!
# Statements: A two-thirds alphabet for five-term progression-free sets (five-terms)

Paper: erdos-142 commit 1d79401, `five-terms/main.tex` (Z. J. Lewis, December 2026).
Only definitions and closed `Prop` statements live here.

Conventions of the paper. `r_k(N)` is the largest size of a subset of `[0,N) ∩ ℤ` with no nonconstant
`k`-term progression; "translation gives the same quantity on `{1,…,N}`", which is `LeanProofs.r k N`.
`lg = log₂`. Points of the circle `𝕋 = ℝ/ℤ` are represented by real numbers; every quantity used below
(`sRep`, `fract (2 x)`, the circle-progression condition) is `1`-periodic in each representative, so a
statement about representatives is the same as the statement about circle points (see `Sanity.lean`).
-/

namespace LeanProofs.E142.FiveTerms

/-- The signed representative in `[-1/2, 1/2)` of the circle point represented by `x`. -/
noncomputable def sRep (x : ℝ) : ℝ := x - ⌊x + 1 / 2⌋

/-- Membership in `X_η = [-1/3, -η] ∪ [η, 1/3)` (signed representatives). -/
def InX (η x : ℝ) : Prop :=
  (-1 / 3 ≤ sRep x ∧ sRep x ≤ -η) ∨ (η ≤ sRep x ∧ sRep x < 1 / 3)

/-- `x₀, …, x₄` is a circle progression: consecutive differences are constant modulo one. -/
def IsCircleProg5 (x : Fin 5 → ℝ) : Prop :=
  ∃ t : ℝ, ∀ i : Fin 4, ∃ m : ℤ, x i.succ - x i.castSucc = t + m

/-- `y₀, …, y₄` is a real progression (constant consecutive differences in `ℝ`; possibly constant). -/
def IsRealProg5 (y : Fin 5 → ℝ) : Prop := ∃ a b : ℝ, ∀ i : Fin 5, y i = a + b * (i : ℕ)

/-- Lemma 2 (lem:circle, page 2). For `0 < η < 1/3`, `w(x) = ‖x‖_𝕋 = |sRep x|`, `y(x) = {2x}`: for any
circle progression `x₀,…,x₄` in `X_η`, `J = w(x₀) + w(x₄) - 2 w(x₂) ≥ 0`, and if `J < 2η` then the five
values `y(xᵢ)` form a real progression. -/
def Lemma_2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∀ x : Fin 5 → ℝ, IsCircleProg5 x → (∀ i, InX η (x i)) →
    0 ≤ |sRep (x 0)| + |sRep (x 4)| - 2 * |sRep (x 2)| ∧
    (|sRep (x 0)| + |sRep (x 4)| - 2 * |sRep (x 2)| < 2 * η →
      IsRealProg5 (fun i => Int.fract (2 * x i)))

/-- The digit map `V_j(n) = ⌊2n / q^j⌋ mod q`. -/
def V (q j n : ℕ) : ℕ := (2 * n / q ^ j) % q

/-- Lemma 3 (lem:outer, page 2). There are an absolute `c > 0` and `d₀` such that for every `d ≥ d₀` and
every odd `q ≥ d²` (with `η = 1/(10d)`, which enters only the proof) there is `A ⊆ [0, q^d)` with
`|A| ≥ c q^d (2/3)^d d^{-3/2}`, `V = (V₀,…,V_{d-1})` injective on `A`, and `V` carrying every five-term
progression in `A` to a real vector progression. -/
def Lemma_3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 0 < d → ∀ q : ℕ, Odd q → d ^ 2 ≤ q →
    ∃ A : Finset ℕ, A ⊆ Finset.range (q ^ d) ∧
      c * (q : ℝ) ^ d * (2 / 3 : ℝ) ^ d * (d : ℝ) ^ (-(3 / 2 : ℝ)) ≤ A.card ∧
      Set.InjOn (fun n => fun j : Fin d => V q j n) A ∧
      ∀ a e : ℕ, (∀ i : ℕ, i < 5 → a + i * e ∈ A) →
        ∃ v w : Fin d → ℝ, ∀ i : ℕ, i < 5 → ∀ j : Fin d, (V q j (a + i * e) : ℝ) = v j + i * w j

/-- A length-five integer sequence is quadratic: both third differences vanish. -/
def IsQuadratic5 (m : Fin 5 → ℤ) : Prop :=
  m 0 - 3 * m 1 + 3 * m 2 - m 3 = 0 ∧ m 1 - 3 * m 2 + 3 * m 3 - m 4 = 0

/-- Lemma 4 (lem:inner, page 3). There are an absolute `c > 0` and `M₀` such that for every integer
`M ≥ M₀`, with `B = lg M` and `t = ⌈√B⌉`, there is `Y ⊆ [0, M)` in which every quadratic sequence of
length five is constant and `|Y| ≥ c M √t 2^{-2t-2B/t}`. -/
def Lemma_4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    let B : ℝ := Real.logb 2 M
    let t : ℕ := ⌈Real.sqrt B⌉₊
    ∃ Y : Finset ℕ, Y ⊆ Finset.range M ∧
      (∀ m : Fin 5 → ℕ, (∀ i, m i ∈ Y) → IsQuadratic5 (fun i => (m i : ℤ)) → ∀ i, m i = m 0) ∧
      c * M * Real.sqrt t * (2 : ℝ) ^ (-2 * (t : ℝ) - 2 * B / t) ≤ Y.card

/-- Theorem 1 (thm:main, page 1). With `L = lg N` and `a = lg(3/2)`, for some absolute `c > 0` and all
sufficiently large integers `N`, `r₆(N) ≥ r₅(N) ≥ c N L^{-1/3} 2^{-6 (a L)^{1/3}}`. -/
def Theorem_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L : ℝ := Real.logb 2 N
    let a : ℝ := Real.logb 2 (3 / 2)
    r 5 N ≤ r 6 N ∧
      c * N * L ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-6 * (a * L) ^ (1 / 3 : ℝ)) ≤ (r 5 N : ℝ)

end LeanProofs.E142.FiveTerms
