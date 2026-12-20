import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Combinatorics.Additive.SubsetSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Statements of "On the convergence of the reciprocal sum of primitive semiperfect numbers" (Z. J. Lewis),
repository ZachL111/erdos469-preprint at commit 7cbf74e, `paper/main.tex`.

The paper (Introduction) calls a positive integer *semiperfect* when it is a sum of distinct proper divisors
of itself (the inclusive convention: perfect numbers are semiperfect), and *primitive semiperfect* when it is
semiperfect and no proper divisor of it is semiperfect. These are written out directly below, with a finite
set of natural numbers standing for a collection of distinct divisors, as in the original formalization's
`ProblemMembership` (`formal/Erdos469/ProblemStatement.lean`). `Sanity.lean` shows that they agree with
Mathlib's `Nat.Pseudoperfect` and with the set in `formal-conjectures`' `Erdos469.erdos_469`. -/

namespace LeanProofs.E469.Main

/-- `n` is semiperfect: `n` is positive and some finite set `D` of divisors `d ∣ n` with `d < n` (that is, of
distinct proper divisors of `n`) has sum `n`. -/
def IsSemiperfect (n : ℕ) : Prop :=
  0 < n ∧ ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ n ∧ d < n) ∧ ∑ d ∈ D, d = n

/-- `n` is primitive semiperfect: `n` is semiperfect and no divisor `m ∣ n` with `m < n` is semiperfect. -/
def IsPrimitiveSemiperfect (n : ℕ) : Prop :=
  IsSemiperfect n ∧ ∀ m : ℕ, m ∣ n → m < n → ¬IsSemiperfect m

/-- The main theorem (`thm:main`, Theorem 1, `paper/main.tex` line 139). Let `𝒮` be the set of primitive
semiperfect positive integers. Then `∑_{N ∈ 𝒮} 1/N < ∞`: the family `N ↦ 1/N` over `𝒮` is summable (its terms
are positive, so this is convergence of the sum). -/
def MainTheorem : Prop :=
  Summable fun N : {n : ℕ // IsPrimitiveSemiperfect n} => (N.1 : ℝ)⁻¹

/-! ## Section 1 notation (`paper/main.tex` lines 146-178) and Lemma 2.1

`Σ(n) = σ(n)` is `ArithmeticFunction.sigma 1 n`; `A(n) = Σ(n) - 2n` is an integer; `X(n)` and `Y(n)` are the
subset-sum sets of the divisors and of the proper divisors (`Finset.subsetSum`: all sums of subsets, the empty
subset included). For weird `n` the paper puts `C_n = {t ≥ 1 : A(n) + t ∈ Y(n)}`, `g(n) = min C_n` and
`τ(n) = Σ(n)/g(n)`. Below `g(n)` is `sInf C_n` (the minimum whenever `C_n` is nonempty, which the paper shows for
weird `n`), and `τ(n)` is a rational number. "Weird" is Mathlib's `Nat.Weird` (abundant and not pseudoperfect);
the paper's "abundant" is `Σ(n) > 2n`, which for `n > 0` is Mathlib's `Nat.Abundant`. -/

/-- `A(n) = Σ(n) - 2n`, an integer. -/
def paperA (n : ℕ) : ℤ := (ArithmeticFunction.sigma 1 n : ℤ) - 2 * n

/-- `X(n)`: the subset sums of the divisors of `n`. -/
def paperX (n : ℕ) : Finset ℕ := n.divisors.subsetSum

/-- `Y(n)`: the subset sums of the proper divisors of `n`. -/
def paperY (n : ℕ) : Finset ℕ := n.properDivisors.subsetSum

/-- `C_n = {t ≥ 1 : A(n) + t ∈ Y(n)}`. -/
def paperC (n : ℕ) : Set ℕ := {t | 1 ≤ t ∧ ∃ y ∈ paperY n, (y : ℤ) = paperA n + t}

/-- `g(n) = min C_n`. -/
noncomputable def paperG (n : ℕ) : ℕ := sInf (paperC n)

/-- `τ(n) = Σ(n) / g(n)`. -/
noncomputable def paperTau (n : ℕ) : ℚ := (ArithmeticFunction.sigma 1 n : ℚ) / (paperG n : ℚ)

/-- Lemma 2.1 (`lem:transition`, `paper/main.tex` line 191). Let `n` be weird and `p` a prime with `(p, n) = 1`;
put `Σ = Σ(n)`, `g = g(n)`, `τ = τ(n)`. Then
1. `np` is semiperfect iff some `t ∈ C_n` has `pt ∈ X(n)`;
2. if `np` is weird, `g(np) = min_{t ∈ C_n, x ∈ X(n), x < pt} (pt - x)` (written with `IsLeast`; `x < pt` makes
   the natural subtraction exact);
3. if `p > τ`, then `np` is (forced) weird, `g(np) = pg - Σ` and `τ(np) = τ(p+1)/(p - τ)`;
4. if `p ≤ τ` and `np` is weird, then `g(np) ≤ pg` and `τ(np) ≥ τ(1 + 1/p) > p`. -/
def Lemma_2_1 : Prop :=
  ∀ n p : ℕ, n.Weird → p.Prime → Nat.Coprime p n →
    (IsSemiperfect (n * p) ↔ ∃ t ∈ paperC n, p * t ∈ paperX n) ∧
    ((n * p).Weird →
      IsLeast {s : ℕ | ∃ t ∈ paperC n, ∃ x ∈ paperX n, x < p * t ∧ s = p * t - x} (paperG (n * p))) ∧
    (paperTau n < p →
      (n * p).Weird ∧
      (paperG (n * p) : ℤ) = p * paperG n - ArithmeticFunction.sigma 1 n ∧
      paperTau (n * p) = paperTau n * (p + 1) / (p - paperTau n)) ∧
    ((p : ℚ) ≤ paperTau n → (n * p).Weird →
      paperG (n * p) ≤ p * paperG n ∧
      paperTau n * (1 + 1 / p) ≤ paperTau (n * p) ∧
      (p : ℚ) < paperTau n * (1 + 1 / p))

/-! ## Notation of Sections 3 and 4 (`paper/main.tex` lines 278-292 and 350-365) and Lemma 4.1

For real `x`, `C(x) = ∏_{q ≤ x} q/(q+1)` and `S(x) = ∑_{q ≤ x} log(q+1)/(q+1)` over primes `q`; for a constant `K`,
`R(x) = K - S(x)` and `V(Σ, P) = C(P)(log Σ + R(P))` (the paper's second form of `V`; its first form
`C(P)(log(Σ/P) + b(P))` with `b(P) = log P + K - S(P)` is the same number for `Σ, P > 0`). -/

/-- `C(x) = ∏_{q ≤ x, q prime} q/(q+1)`. -/
noncomputable def paperPrimeC (x : ℝ) : ℝ :=
  ∏ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) ≤ x), ((q : ℝ) / ((q : ℝ) + 1))

/-- `S(x) = ∑_{q ≤ x, q prime} log(q+1)/(q+1)`. -/
noncomputable def paperPrimeS (x : ℝ) : ℝ :=
  ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) ≤ x),
    Real.log ((q : ℝ) + 1) / ((q : ℝ) + 1)

/-- `R(x) = K - S(x)`. -/
noncomputable def paperR (K x : ℝ) : ℝ := K - paperPrimeS x

/-- `V(Σ, P) = C(P)(log Σ + R(P))`, with `Σ` written `Sig`. -/
noncomputable def paperV (K Sig P : ℝ) : ℝ := paperPrimeC P * (Real.log Sig + paperR K P)

/-- Lemma 4.1 (`lem:telescoping`, exact telescoping, `paper/main.tex` line 367). For a state with divisor sum
`Σ` and artificial frontier `P ≥ 3/2`, and every real `X > P`,
`∑_{P < p ≤ X} V(Σ(p+1), p)/p = V(Σ, P) - C(X)(log Σ + R(X))`, the sum over primes `p`.
`Σ` is written `Sig`. Strongest reading: for every constant `K` (the paper fixes some `K > H + 1`) and every real `Σ > 0`. -/
def Lemma_4_1 : Prop :=
  ∀ K Sig P X : ℝ, 0 < Sig → 3 / 2 ≤ P → P < X →
    ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ P < (p : ℝ) ∧ (p : ℝ) ≤ X),
        paperV K (Sig * ((p : ℝ) + 1)) p / p =
      paperV K Sig P - paperPrimeC X * (Real.log Sig + paperR K X)

end LeanProofs.E469.Main
