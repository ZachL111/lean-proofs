import LeanProofs.Common.TwoByTwo
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# Sharp quadratic coefficients for the hypergeometric quantile coupling (open-conjectures-public,
hypergeometric-coupling)

Definitions and statements only. Source: `problems/hypergeometric-coupling/main.tex`.
Shared objects (`hyperCDF`, `tableMean`, `tableD`, `tableG`, `tableLo`, `tableHi`,
`IntersectionInequality`) are in `LeanProofs/Common/TwoByTwo.lean`.

* `ValidTable N n r`: `0 < n < N` and `0 < r < N` (integers).
* `sigma`: `σ = √(nqrs/N³)`; `kappa`: `κ = |(N-2n)(N-2r)|/N²`.
* `quantile N n r y = X(y) = min {j ∈ ℤ : F(j) ≥ Φ(y)}`.
* `inv N n r y = h(y)`: the inverse of `G` on the support interval `I`, extended by the nearer endpoint of `I`
  for `y` outside `G(I)`. Written as `lo` for `y < G(lo)` and `sup {u ∈ I : G(u) ≤ y}` otherwise; since `G` is
  continuous and strictly increasing on `I` (paper, Section 2), this is `G⁻¹(y)` for `y ∈ G(I)` and `hi` for
  `y > G(hi)`.
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real LeanProofs

/-- The standing assumption `0 < n, r < N`. -/
def ValidTable (N n r : ℕ) : Prop := 0 < n ∧ n < N ∧ 0 < r ∧ r < N

/-- `σ = √(n q r s / N³)` with `q = N - n`, `s = N - r`. -/
noncomputable def sigma (N n r : ℕ) : ℝ := √((n : ℝ) * (N - n) * r * (N - r) / (N : ℝ) ^ 3)

/-- `κ = |(N - 2n)(N - 2r)| / N²`. -/
noncomputable def kappa (N n r : ℕ) : ℝ := |((N : ℝ) - 2 * n) * ((N : ℝ) - 2 * r)| / (N : ℝ) ^ 2

/-- The quantile coupling `X(y) = min {j ∈ ℤ : F(j) ≥ Φ(y)}`. -/
noncomputable def quantile (N n r : ℕ) (y : ℝ) : ℤ := sInf {j : ℤ | stdNormalCDF y ≤ hyperCDF N n r j}

/-- The clipped inverse `h(y)` of `G` on `I = [lo, hi]`. -/
noncomputable def inv (N n r : ℕ) (y : ℝ) : ℝ :=
  if y < tableG N n r (tableLo N n r) then tableLo N n r
  else sSup {u : ℝ | u ∈ Set.Icc (tableLo N n r) (tableHi n r) ∧ tableG N n r u ≤ y}

/-- Theorem 1 (p. 1). "Assume the intersection inequality (hyp) below. For every real `y`,
`|X(y) - μ| < 1 + σ|y| + κ y²/6` and `|X(y) - μ - σ y| < 1 + y²/4`. The coefficients `1/6` and `1/4` are best
possible over all positive margins, even allowing any fixed additive constants in place of 1."
The assumption governs the whole theorem, so both sharpness clauses are under it. Readings: the bounds are stated
per table under (hyp) for that table (the stronger reading); "best possible over all positive margins" ranges
over all tables, so in the sharpness clauses "Assume (hyp)" is (hyp) for every valid table, which is Harremoës's
Conjecture 3 (hypergeometric-intersection, Theorem 1). The paper remarks after the theorem that the sharpness of
`1/4` "uses only the support"; that unconditional form is `theorem_1_sharp_quarter` (in `Sharp.lean`), a
remark-level result that is not part of this statement. -/
def Theorem_1 : Prop :=
  (∀ N n r : ℕ, ValidTable N n r → IntersectionInequality N n r → ∀ y : ℝ,
    |(quantile N n r y : ℝ) - tableMean N n r| < 1 + sigma N n r * |y| + kappa N n r * y ^ 2 / 6 ∧
    |(quantile N n r y : ℝ) - tableMean N n r - sigma N n r * y| < 1 + y ^ 2 / 4) ∧
  ((∀ N n r : ℕ, ValidTable N n r → IntersectionInequality N n r) →
    ∀ b : ℝ, b < 1 / 6 → ∀ C : ℝ, ∃ N n r : ℕ, ValidTable N n r ∧ ∃ y : ℝ,
      C + sigma N n r * |y| + b * kappa N n r * y ^ 2 ≤ |(quantile N n r y : ℝ) - tableMean N n r|) ∧
  ((∀ N n r : ℕ, ValidTable N n r → IntersectionInequality N n r) →
    ∀ b : ℝ, b < 1 / 4 → ∀ C : ℝ, ∃ N n r : ℕ, ValidTable N n r ∧ ∃ y : ℝ,
      C + b * y ^ 2 ≤ |(quantile N n r y : ℝ) - tableMean N n r - sigma N n r * y|)

/-- Lemma 2 (p. 2). Under (hyp), `|X(y) - h(y)| < 1` for every real `y`. -/
def Lemma_2 : Prop :=
  ∀ N n r : ℕ, ValidTable N n r → IntersectionInequality N n r → ∀ y : ℝ,
    |(quantile N n r y : ℝ) - inv N n r y| < 1

/-- Lemma 3 (p. 3). For `z = |y|` and `x = |h(y) - μ|`: `σ z - z²/4 ≤ x ≤ σ z + κ z²/6`. -/
def Lemma_3 : Prop :=
  ∀ N n r : ℕ, ValidTable N n r → ∀ y : ℝ,
    sigma N n r * |y| - |y| ^ 2 / 4 ≤ |inv N n r y - tableMean N n r| ∧
    |inv N n r y - tableMean N n r| ≤ sigma N n r * |y| + kappa N n r * |y| ^ 2 / 6

end LeanProofs.OCP.HypergeometricCoupling
