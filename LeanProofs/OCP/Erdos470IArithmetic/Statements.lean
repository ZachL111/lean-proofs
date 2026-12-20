import LeanProofs.Common.OddWeird.Basic

/-!
# Statements: An odd weird number must have at least seven distinct prime factors (Erdős 470(i))

Paper: open-conjectures-public commit ba5d7c6, `problems/erdos470-i/arithmetic/main.tex`.

Notation of the paper and its Lean counterparts (all in `LeanProofs/Common/OddWeird/Basic.lean`, built on
`LeanProofs/Common/Weird.lean` and Mathlib):
* `σ(m)` is `ArithmeticFunction.sigma 1 m`; `𝒫(m)` (subset sums of distinct proper divisors, with `0`) is
  `LeanProofs.subsetSums m`, as a finite set `OddWeird.ppSums m`;
* `L(m) = σ(m) - m` is `OddWeird.properSum m`; `D(m) = 2m - σ(m)`; `E = σ(n) - 2n` is `LeanProofs.excess n`;
* weird: Mathlib's `Nat.Weird` (abundant and not a sum of distinct proper divisors; the paper's definition
  "`D(m) ≤ 0` and `m ∉ 𝒫(m)`" is the same, see `LeanProofs.weird_iff`);
* `G(m)`, the largest difference between successive elements of `𝒫(m)`, is `OddWeird.gapP m`;
* `T(m) = L(m) - 2B + 1` is `OddWeird.marginT B m` (an integer); condition (1),
  `[B, L(m) - B] ∩ ℤ ⊆ 𝒫(m)` and `T(m) ≥ m/2`, is `OddWeird.IntervalCond B m`;
* the inequalities (2) for a prime `p`, `p^{a+1} G(A) ≤ T(m)` and `2 p L(A) ≥ A` where `m = p^a A`, `p ∤ A`,
  are `OddWeird.Step B m p`; the hypothesis of Lemma 3 is `OddWeird.PersistHyp m p`;
* `ω(n)` is `ArithmeticFunction.cardDistinctFactors n` (equal to `n.primeFactors.card`).

The paper fixes an integer `B ≥ 1` once for Section 2; every statement below quantifies over it.
-/

namespace LeanProofs.OCP.Erdos470IArithmetic

open ArithmeticFunction LeanProofs.OddWeird

/-- **Theorem 1** (main.tex line 72). Every odd weird number has at least seven distinct prime factors. -/
def Theorem_1 : Prop :=
  ∀ n : ℕ, Odd n → n.Weird → 7 ≤ cardDistinctFactors n

/-- **Lemma 2** (main.tex line 125). Suppose `m` satisfies (1) and write `m = p^a A` with `p` prime, `a ≥ 0`,
`p ∤ A` and `A > 1`. If `p^{a+1} G(A) ≤ T(m)` and `2 p L(A) ≥ A`, then `mp` satisfies (1) and
`G(mp) ≤ G(m)`. -/
def Lemma_2 : Prop :=
  ∀ B m p a A : ℕ, 1 ≤ B → IntervalCond B m → p.Prime → m = p ^ a * A → ¬ p ∣ A → 1 < A →
    ((p ^ (a + 1) * gapP A : ℕ) : ℤ) ≤ marginT B m → A ≤ 2 * p * properSum A →
    IntervalCond B (m * p) ∧ gapP (m * p) ≤ gapP m

/-- **Lemma 3** (main.tex line 148). The inequalities (2) for a given prime `p` persist under passage from `m`
to any odd multiple of `m` if `L(A)/A ≥ 1/3` for `p ≠ 3`, or `L(A)/A ≥ 1/5` for `p = 3`. Here `A` always
denotes the part prime to `p`. -/
def Lemma_3 : Prop :=
  ∀ B m p : ℕ, 1 ≤ B → p.Prime → Step B m p → PersistHyp m p →
    ∀ m' : ℕ, Odd m' → m ∣ m' → Step B m' p

/-- **Proposition 4** (main.tex line 167). The integer `n` is, as in Section 1 of the paper, an odd weird
number all of whose proper divisors are strictly deficient (the paper's `n`, the least odd weird number with at
most six prime bases, has these properties; we state the proposition for every such `n`). Suppose `m ∣ n`
contains exactly the smallest `k` prime bases of `n`, with `r` other bases remaining. Suppose (1) holds with
`G(m) ≤ G`. For each old prime whose exponent may increase, require (2) and the hypothesis of Lemma 3. For
`0 ≤ i < r` let `d_{k+i}` be a positive lower bound on the deficiency of strictly deficient odd multiples of `m`
with `k+i` bases. If `T(m) d_{k+i} ≥ 2(r-i) G m` (`0 ≤ i < r`), then `E` is a positive integer below `B`
missing from `𝒫(m)`. -/
def Proposition_4 : Prop :=
  ∀ (B n m k r G : ℕ) (d : ℕ → ℕ), 1 ≤ B →
    Odd n → n.Weird → (∀ e ∈ n.properDivisors, sigma 1 e < 2 * e) →
    m ∣ n → m.primeFactors.card = k →
    (∀ p ∈ m.primeFactors, ∀ q ∈ n.primeFactors \ m.primeFactors, p < q) →
    n.primeFactors.card = k + r →
    IntervalCond B m → gapP m ≤ G →
    (∀ p ∈ m.primeFactors, m.factorization p < n.factorization p → Step B m p ∧ PersistHyp m p) →
    (∀ i < r, 0 < d (k + i) ∧ ∀ c : ℕ, Odd c → m ∣ c → c.primeFactors.card = k + i →
      sigma 1 c < 2 * c → (d (k + i) : ℤ) ≤ 2 * (c : ℤ) - (sigma 1 c : ℤ)) →
    (∀ i < r, ((2 * (r - i) * G * m : ℕ) : ℤ) ≤ marginT B m * d (k + i)) →
    0 < excess n ∧ excess n < B ∧ (excess n).toNat ∉ subsetSums m

end LeanProofs.OCP.Erdos470IArithmetic
