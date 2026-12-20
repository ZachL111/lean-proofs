import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements: Reciprocal squares and primes missing from the Erdős–Moser exponent

Paper: open-conjectures-public commit ba5d7c6, `problems/erdos-moser-reciprocals/main.tex`.
Setting (Section 1): positive integers `m, k` with `S_k(m) := ∑_{0 ≤ j < m} j^k = m^k` and `k ≥ 2`;
`𝒟` is the set of odd primes `p` with `p - 1 ∣ k`.
-/

namespace LeanProofs.OCP.ErdosMoserReciprocals

open Finset

/-- `S_k(m) = ∑_{0 ≤ j < m} j^k`. -/
def S (k m : ℕ) : ℕ := ∑ j ∈ range m, j ^ k

/-- The hypotheses of the paper: positive `m, k` with `S_k(m) = m^k` and `k ≥ 2`. -/
def IsSolution (m k : ℕ) : Prop := 0 < m ∧ 2 ≤ k ∧ S k m = m ^ k

/-- `p ∈ 𝒟`: `p` is an odd prime with `p - 1 ∣ k`. -/
def InD (k p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ p - 1 ∣ k

/-- Theorem 1 (page 1). Every `p ∈ 𝒟` satisfies `m ≥ p² + 2p + 4`. In fact, if `p > 3` and
`m < 3p² - p + 1`, then `p ≡ 1 (mod 3)` and `m = p² + d(p+1) + 2` with `d ≡ 2 (mod 3)` or `d ≡ 4 (mod 9)`,
and `2 ≤ d ≤ p - 3`. (Since `d ≥ 2`, `d` is taken in `ℕ`.) -/
def Theorem_1 : Prop :=
  ∀ m k : ℕ, IsSolution m k → ∀ p : ℕ, InD k p →
    p ^ 2 + 2 * p + 4 ≤ m ∧
    (3 < p → m < 3 * p ^ 2 - p + 1 →
      p % 3 = 1 ∧ ∃ d : ℕ, m = p ^ 2 + d * (p + 1) + 2 ∧ (d % 3 = 2 ∨ d % 9 = 4) ∧ 2 ≤ d ∧ d ≤ p - 3)

/-- The four Moser shifts `m - 1, (m+1)/2, 2m - 1, 2m + 1` (natural-number arithmetic; `m` is odd for a
solution, so `(m+1)/2` is exact). -/
def shifts (m : ℕ) : List ℕ := [m - 1, (m + 1) / 2, 2 * m - 1, 2 * m + 1]

/-- The product of all primes dividing `n` but not `k`. -/
def missingProduct (n k : ℕ) : ℕ := ∏ q ∈ n.primeFactors with ¬ q ∣ k, q

/-- Theorem 2 (page 1). For each `n ∈ {m-1, (m+1)/2, 2m-1, 2m+1}` there is an odd prime `q ∣ n` with
`q ∤ k` and `q ≤ 10 n^{1/3}`. For every `ε > 0` the product of all primes dividing `n` but not `k` is
`≫_ε n^{1/2-ε}` (a constant `c_ε > 0` independent of the solution). Consequently for sufficiently large
solutions at least two primes are missing from `k` in each shift. -/
def Theorem_2 : Prop :=
  (∀ m k : ℕ, IsSolution m k → ∀ n ∈ shifts m,
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ ¬ q ∣ k ∧ (q : ℝ) ≤ 10 * (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ m k : ℕ, IsSolution m k → ∀ n ∈ shifts m,
    c * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ missingProduct n k) ∧
  (∃ M : ℕ, ∀ m k : ℕ, IsSolution m k → M ≤ m → ∀ n ∈ shifts m,
    2 ≤ (n.primeFactors.filter fun q => ¬ q ∣ k).card)

end LeanProofs.OCP.ErdosMoserReciprocals
