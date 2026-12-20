import LeanProofs.Common.GaussianTail
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Group.Int

/-!
# Two-by-two tables: the hypergeometric law, the table divergence and its signed root

Shared by `hypergeometric-intersection` and `hypergeometric-coupling` (open-conjectures-public).

Draw `n` items uniformly without replacement from `N` items, of which `r` are marked (`0 < n, r < N`).
Write `q = N - n`, `s = N - r`. For a real `u` in the support interval `I = [max(0, n+r-N), min(n,r)]` the
observed and expected cells are `c(u) = (u, n-u, r-u, q-r+u)` and `m = (nr, ns, qr, qs)/N`; the table
divergence is `D(u) = Σ c_i log(c_i/m_i)` (natural logarithms, `0 log 0 = 0`, automatic since
`Real.log 0 = 0`) and the signed root is `G(u) = sgn(u - μ) √(2 D(u))` with `μ = nr/N`.
(Source: `hypergeometric-coupling/main.tex`, Section 2; `hypergeometric-intersection/main.tex`, Section 1.)
-/

namespace LeanProofs

open Real

/-- The hypergeometric mass `P(X = i) = C(r,i) C(N-r, n-i) / C(N,n)` (zero outside `0 ≤ i ≤ n`). -/
noncomputable def hyperPMF (N n r : ℕ) (i : ℤ) : ℝ :=
  if 0 ≤ i ∧ i ≤ n then
    ((r.choose i.toNat : ℝ) * ((N - r).choose (n - i.toNat) : ℝ)) / (N.choose n : ℝ)
  else 0

/-- The hypergeometric distribution function `F(j) = P(X ≤ j)`. -/
noncomputable def hyperCDF (N n r : ℕ) (j : ℤ) : ℝ :=
  ∑ i ∈ Finset.Icc (0 : ℤ) j, hyperPMF N n r i

/-- The mean `μ = nr/N`. -/
noncomputable def tableMean (N n r : ℕ) : ℝ := (n : ℝ) * r / N

/-- Lower end `max(0, n+r-N)` of the support interval. -/
noncomputable def tableLo (N n r : ℕ) : ℝ := max 0 ((n : ℝ) + r - N)

/-- Upper end `min(n, r)` of the support interval. -/
noncomputable def tableHi (n r : ℕ) : ℝ := min (n : ℝ) r

/-- The table divergence `D(u) = Σ_{i=1}^4 c_i(u) log(c_i(u)/m_i)`. -/
noncomputable def tableD (N n r : ℕ) (u : ℝ) : ℝ :=
  u * log (u / ((n : ℝ) * r / N)) +
  ((n : ℝ) - u) * log (((n : ℝ) - u) / ((n : ℝ) * (N - r) / N)) +
  ((r : ℝ) - u) * log (((r : ℝ) - u) / (((N : ℝ) - n) * r / N)) +
  (((N : ℝ) - n) - r + u) * log ((((N : ℝ) - n) - r + u) / (((N : ℝ) - n) * (N - r) / N))

/-- The signed root `G(u) = sgn(u - μ) √(2 D(u))` (at `u = μ` both signs give `0`). -/
noncomputable def tableG (N n r : ℕ) (u : ℝ) : ℝ :=
  if u < tableMean N n r then -√(2 * tableD N n r u) else √(2 * tableD N n r u)

/-- Harremoës's Conjecture 3 (strict Gaussian intersection inequality) for one table, in the form
`F(j-1) < Φ(G(j)) < F(j)` for every feasible integer `j` (hypergeometric-coupling, inequality (hyp);
hypergeometric-intersection, Theorem 1: `P(X < a) < Φ(G(a)) < P(X ≤ a)`). -/
def IntersectionInequality (N n r : ℕ) : Prop :=
  ∀ j : ℤ, tableLo N n r ≤ j → (j : ℝ) ≤ tableHi n r →
    hyperCDF N n r (j - 1) < stdNormalCDF (tableG N n r j) ∧
    stdNormalCDF (tableG N n r j) < hyperCDF N n r j

end LeanProofs
