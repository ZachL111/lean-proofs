import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# High even exponents in odd perfect numbers coprime to fifteen (open-conjectures-public, odd-perfect-groups)

Definitions and statements only. Source: `problems/odd-perfect-groups/main.tex` at commit ba5d7c6
(Theorem 1 line 71, Lemma 2 line 99, Lemma 3 line 117).

Reading choices.
* The paper's standing setting (Section 1) is "an odd integer `N > 1` with `σ(N) = 2N`"; `h(N)` counts the
  primes `p` with `v_p(N) ∈ {4, 6, 8, …}`. Theorem 1 is stated for every column `(P, H)` of its table.
* Section 2 fixes `X = 2^30`, `K = 100000`, `Φ(x) = x² + x + 1` and `w(x) = log(x/(x-1))` (natural logarithm).
  For the column's `P` the groups partition the primes `p ≥ P`: each prime `q ≥ P` with `q ≡ 1 (mod 3)` starts
  a group labelled `q`; a prime `x ≥ P` with `x ≡ 2 (mod 3)`, `x < X` and every prime factor of `Φ(x)` at least
  `P` joins the group labelled by the largest prime factor of `Φ(x)`; every remaining prime `p ≥ P` is a
  singleton. The weight of a group is the sum of `w` over its members.
* Lemma 3: "positive integer solutions `x < z`" is read with `x, z, u, v` natural numbers and `0 < x`
  (then `u, v > 0` is automatic since `Φ(x) > 0`).
-/

namespace LeanProofs.OCP.OddPerfectGroups

open ArithmeticFunction

/-- `h(N) = #{p prime : v_p(N) ∈ {4, 6, 8, …}}`. -/
def h (N : ℕ) : ℕ :=
  (N.primeFactors.filter fun p => Even (N.factorization p) ∧ 4 ≤ N.factorization p).card

/-- The columns `(P, H)` of the table of Theorem 1. -/
def table : List (ℕ × ℕ) := [(7, 10), (11, 23), (13, 31), (17, 36), (19, 39), (23, 41)]

/-- Theorem 1 (page 1). Let `N > 1` be odd with `σ(N) = 2N`. If every prime divisor of `N` is at least `P`,
then `h(N) ≥ H`, for each column `(P, H)` of the table. -/
def Theorem_1 : Prop :=
  ∀ PH ∈ table, ∀ N : ℕ, Odd N → 1 < N → sigma 1 N = 2 * N →
    (∀ p : ℕ, p.Prime → p ∣ N → PH.1 ≤ p) → PH.2 ≤ h N

/-- `Φ(x) = x² + x + 1`. -/
def Phi (x : ℕ) : ℕ := x ^ 2 + x + 1

/-- `w(x) = log(x/(x-1))`. -/
noncomputable def w (x : ℕ) : ℝ := Real.log ((x : ℝ) / ((x : ℝ) - 1))

/-- `X = 2^30`. -/
def X : ℕ := 2 ^ 30

/-- `K = 100000`. -/
def K : ℕ := 100000

/-- The largest prime factor of `n` (`0` if there is none). -/
def largestPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id

/-- `q` is a group label for the column with least prime `P`: a prime `q ≥ P` with `q ≡ 1 (mod 3)`. -/
def IsLabel (P q : ℕ) : Prop := q.Prime ∧ P ≤ q ∧ q % 3 = 1

/-- The prime `x` joins a labelled group: `x ≥ P` prime, `x ≡ 2 (mod 3)`, `x < X`, and every prime factor of
`Φ(x)` is at least `P`. It then joins the group labelled by the largest prime factor of `Φ(x)`. -/
def IsGrouped (P x : ℕ) : Prop :=
  x.Prime ∧ P ≤ x ∧ x % 3 = 2 ∧ x < X ∧ ∀ r ∈ (Phi x).primeFactors, P ≤ r

/-- The members of the group labelled `q`: `q` itself and the grouped primes `x` whose `Φ(x)` has largest
prime factor `q`. -/
noncomputable def groupMembers (P q : ℕ) : Finset ℕ :=
  open Classical in
  insert q ((Finset.range X).filter fun x => IsGrouped P x ∧ largestPrimeFactor (Phi x) = q)

/-- The weight of the group labelled `q`. -/
noncomputable def groupWeight (P q : ℕ) : ℝ := ∑ x ∈ groupMembers P q, w x

/-- `p` forms a singleton: a prime `p ≥ P` that is neither a label nor a grouped prime. Its group weight is
`w(p)`. -/
def IsSingleton (P p : ℕ) : Prop := p.Prime ∧ P ≤ p ∧ ¬ IsLabel P p ∧ ¬ IsGrouped P p

/-- Lemma 2 (page 2). For each column of Theorem 1, a group labelled by a prime `q > K`, or a singleton larger
than `K`, has weight less than `1/250`. -/
def Lemma_2 : Prop :=
  ∀ PH ∈ table,
    (∀ q : ℕ, IsLabel PH.1 q → K < q → groupWeight PH.1 q < 1 / 250) ∧
    (∀ p : ℕ, IsSingleton PH.1 p → K < p → w p < 1 / 250)

/-- Lemma 3 (page 2). For `D ≥ 7` odd, two positive integer solutions `x < z` of `Φ(x) = D u²`,
`Φ(z) = D v²` satisfy `z > 7x`. -/
def Lemma_3 : Prop :=
  ∀ D x z u v : ℕ, 7 ≤ D → Odd D → 0 < x → x < z → Phi x = D * u ^ 2 → Phi z = D * v ^ 2 → 7 * x < z

end LeanProofs.OCP.OddPerfectGroups
