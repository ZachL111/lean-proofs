import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Debt: Guo–Wang, a divisibility theorem for the `q`-Catalan triangle

Source read: V. J. W. Guo and S.-D. Wang, *Factors of sums involving q-binomial coefficients and powers of
q-integers*, arXiv:1701.07016v2 (31 July 2017), Section 1, Theorem 1.3 (`thm:ppower` in the TeX source);
published in J. Difference Equ. Appl. 23 (2017), doi 10.1080/10236198.2017.1355366 (journal version not opened).
Cited as "[GW, Theorem 1.3]" by `ocp/catalan-triangle-parity` (Theorem 10 there, used for Proposition 9,
Proposition 12, Theorem 1 and Corollary 2). Quoted from the arXiv TeX source:

> Recall that the q-integers are defined by [n] = (1−q^n)/(1−q) and the q-shifted factorials are defined by
> (a;q)_0 = 1 and (a;q)_n = (1−a)(1−aq)⋯(1−aq^{n−1}) for n = 1, 2, …. The q-binomial coefficients are defined as
> [n brack k] = (q;q)_n / ((q;q)_k (q;q)_{n−k}) if 0 ≤ k ≤ n, and 0 otherwise.
> […] the q-Catalan triangle with entries given by B_{n,k}(q) := ([k]/[n]) [2n brack n−k], 1 ≤ k ≤ n.
> **Theorem 1.3.** Let n be a positive integer. Let r ≥ 0 and s ≥ 1 such that r ≢ s (mod 2). Then, for
> 0 ≤ j ≤ s, the expression
> [2n brack n]^{−1} ∑_{k=1}^{n} (1+q^k) [k]^r B_{n,k}^s(q) q^{jk² − (r+s+1)k/2}
> is a Laurent polynomial in q with integer coefficients.

Formalization choices:
* All quantities live in the field `RatFunc ℚ` of rational functions in `q`; `[n] = 1 + q + ⋯ + q^{n−1}`
  (equal to `(1−q^n)/(1−q)` there).
* "is a Laurent polynomial in q with integer coefficients" is written as: some `q^N` times the expression is (the
  image of) a polynomial with integer coefficients. This is equivalent.
* The exponent `(r+s+1)k/2` is a natural number because `r + s + 1` is even; it is written
  `((r + s + 1) / 2) * k`, which equals it exactly under the hypothesis `r ≢ s (mod 2)`.
-/

namespace LeanProofs.Debts.GuoWangQCatalan

open Polynomial

/-- The variable `q` of `ℚ(q)`. -/
noncomputable def q : RatFunc ℚ := RatFunc.X

/-- The `q`-integer `[n] = 1 + q + ⋯ + q^{n−1}`. -/
noncomputable def qint (n : ℕ) : RatFunc ℚ := ∑ i ∈ Finset.range n, q ^ i

/-- `(q;q)_n = (1 − q)(1 − q²)⋯(1 − q^n)`. -/
noncomputable def qPoch (n : ℕ) : RatFunc ℚ := ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

/-- The `q`-binomial coefficient `[n brack k]`, `0` unless `k ≤ n`. -/
noncomputable def qbinom (n k : ℕ) : RatFunc ℚ :=
  if k ≤ n then qPoch n / (qPoch k * qPoch (n - k)) else 0

/-- The `q`-Catalan triangle `B_{n,k}(q) = ([k]/[n]) [2n brack n−k]`. -/
noncomputable def B (n k : ℕ) : RatFunc ℚ := qint k / qint n * qbinom (2 * n) (n - k)

/-- The expression of Theorem 1.3. -/
noncomputable def expr (n r s j : ℕ) : RatFunc ℚ :=
  (qbinom (2 * n) n)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
    (1 + q ^ k) * qint k ^ r * B n k ^ s *
      q ^ (((j * k ^ 2 : ℕ) : ℤ) - (((r + s + 1) / 2 * k : ℕ) : ℤ))

/-- `f` is a Laurent polynomial in `q` with integer coefficients. -/
def IsIntLaurent (f : RatFunc ℚ) : Prop :=
  ∃ (N : ℕ) (P : ℤ[X]), q ^ N * f = algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ))

/-- Guo–Wang, Theorem 1.3 (arXiv:1701.07016v2, Section 1). -/
def guoWang_theorem_1_3 : Prop :=
  ∀ n r s j : ℕ, 1 ≤ n → 1 ≤ s → r % 2 ≠ s % 2 → j ≤ s → IsIntLaurent (expr n r s j)

end LeanProofs.Debts.GuoWangQCatalan
