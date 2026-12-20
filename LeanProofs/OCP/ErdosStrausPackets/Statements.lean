import LeanProofs.OCP.ErdosStrausProfile.Statements

/-!
# An interval test for unit fractions without gcds (open-conjectures-public, erdos-straus-packets)

Definitions and statements only. Source: `problems/erdos-straus-packets/main.tex` at commit ba5d7c6.
Rows: T1 (line 73), L2 (line 131), L3 (line 145), L4 (line 168).

Only Lemma 4 is stated here. Theorem 1 and Lemmas 2 and 3 are claims about the bit cost of an algorithm
("`\widetilde O_m(N)` bit time and space", "in time polynomial in `H + log G`", "in `\widetilde O_m(N)` bit time
and space"); they need a model of computation, which is not chosen.

Reading choices for Lemma 4: as for Lemma 4 of erdos-straus-profile (whose dyadic ranges `dyadic` are reused),
with the power `3` replaced by any fixed `j ≥ 1`; the paper says "The implicit logarithmic exponents may also
depend on `j`", so the constant and the exponent depend on `m` and `j`.
-/

namespace LeanProofs.OCP.ErdosStrausPackets

open Real Finset LeanProofs.OCP.ErdosStrausProfile

/-- Lemma 4 (page 4). Fix `m ≥ 4` and `j ≥ 1`. On a dyadic box `U ≤ u < 2U`, `D ≤ d < 2D` with `U, D ≤ N`,
`∑_{u,d} τ(m u² d + 1)^j = \widetilde O_m(UD)`; the same estimate holds for `u + d`; the implicit constants and
logarithmic exponents depend on `m` and `j`. -/
def Lemma_4 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ j : ℕ, 1 ≤ j → ∃ (C : ℝ) (A : ℕ), ∀ N : ℕ, m ≤ N → ∀ U D : ℝ, 0 < U → 0 < D → U ≤ N → D ≤ N →
    (∑ u ∈ dyadic N U, ∑ d ∈ dyadic N D, ((m * u ^ 2 * d + 1).divisors.card : ℝ) ^ j
        ≤ C * (U * D) * Real.log (2 * N) ^ A) ∧
    (∑ u ∈ dyadic N U, ∑ d ∈ dyadic N D, ((u + d).divisors.card : ℝ) ^ j
        ≤ C * (U * D) * Real.log (2 * N) ^ A)

end LeanProofs.OCP.ErdosStrausPackets
