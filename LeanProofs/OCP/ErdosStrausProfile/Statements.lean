import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Quasi-linear interval tests for unit fractions (open-conjectures-public, erdos-straus-profile)

Definitions and statements only. Source: `problems/erdos-straus-profile/main.tex` at commit ba5d7c6.
Rows: T1 (line 72), L2 (line 114), L3 (line 135), L4 (line 152).

Only Lemma 4 is stated here. Theorem 1 and Lemmas 2 and 3 are claims about the bit cost of an algorithm on a
random-access machine ("`\widetilde O_m(N)` bit time and space", "can be computed in `\widetilde O_m(N)` bit
time", "report … in `\widetilde O_m(τ(M)^3)` time"); they need a model of computation, which is not chosen.

Reading choices for Lemma 4. The paper fixes integers `N ≥ m ≥ 4` and writes `\widetilde O_m(X)` for
`O_m(X (log 2N)^{O_m(1)})`; so the constant and the exponent of the logarithm depend on `m` only, and the bound
holds uniformly in `N ≥ m` and in the box. `U, D` are read as arbitrary positive reals with `U, D ≤ N`, and
`u, d` run over the positive integers with `U ≤ u < 2U`, `D ≤ d < 2D` (all such `u, d` are at most `2N`).
`τ(n)` is the number of positive divisors of `n`. The exponent `O_m(1)` of the logarithm is taken to be a natural
number `A` (equivalent, since `log 2N ≥ log 8 > 1`).
-/

namespace LeanProofs.OCP.ErdosStrausProfile

open Real Finset

/-- The positive integers `t` with `T ≤ t < 2T` (for `0 < T ≤ N` they all lie in `[1, 2N]`). -/
noncomputable def dyadic (N : ℕ) (T : ℝ) : Finset ℕ :=
  (Icc 1 (2 * N)).filter fun t => T ≤ (t : ℝ) ∧ (t : ℝ) < 2 * T

/-- Lemma 4 (page 4). Fix `m ≥ 4`. On any dyadic box `U ≤ u < 2U`, `D ≤ d < 2D` with `U, D ≤ N`,
`∑_{u,d} τ(m u² d + 1)³ = \widetilde O_m(UD)`, and the same estimate holds with `u + d` as the argument. -/
def Lemma_4 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ (C : ℝ) (A : ℕ), ∀ N : ℕ, m ≤ N → ∀ U D : ℝ, 0 < U → 0 < D → U ≤ N → D ≤ N →
    (∑ u ∈ dyadic N U, ∑ d ∈ dyadic N D, ((m * u ^ 2 * d + 1).divisors.card : ℝ) ^ 3
        ≤ C * (U * D) * Real.log (2 * N) ^ A) ∧
    (∑ u ∈ dyadic N U, ∑ d ∈ dyadic N D, ((u + d).divisors.card : ℝ) ^ 3
        ≤ C * (U * D) * Real.log (2 * N) ^ A)

end LeanProofs.OCP.ErdosStrausProfile
