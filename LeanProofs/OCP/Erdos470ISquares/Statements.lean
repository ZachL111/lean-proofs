import LeanProofs.Common.Weird

/-!
# Statements: Odd weird squares with eight distinct prime factors (Erdős 470(i))

Paper: open-conjectures-public commit ba5d7c6, `problems/erdos470-i/squares/main.tex`.
Notation of the paper: `S = σ`, `E(m) = S(m) - 2m` (`LeanProofs.excess`), `ω` (Mathlib's
`ArithmeticFunction.cardDistinctFactors`), `𝒫(m)` (`LeanProofs.subsetSums`), weird = `Nat.Weird`
(equal to the paper's definition by `LeanProofs.weird_iff`), primitive = no weird proper divisor
(`LeanProofs.PrimitiveWeird`).
-/

namespace LeanProofs.OCP.Erdos470ISquares

open ArithmeticFunction

/-- The two smallest prime factors of `N` are `a < b`. -/
def TwoSmallest (N a b : ℕ) : Prop := IsKthPrimeFactor N 1 a ∧ IsKthPrimeFactor N 2 b

/-- Theorem 1 (page 1). Let `N` be an odd weird square with `ω(N) ≤ 8`. Then `ω(N) ≥ 7` and the two smallest
prime factors are `3, 5` or `3, 7`. (1) If they are `3, 7`, then `ω(N) = 8` and `E(N) ∈ {5, 15}`. (2) If they
are `3, 5`, then `E(N) ∈ {7, 11}` unless `N = c q^a` where `q` is its largest prime, `q ∤ c`, `ω(c) = 7`, and
either (a) `c` is an odd weird square with `E(c) ∈ {7, 11}`, or (b) `S(c) = 2c - 1`, the third prime of `c` is
`17` or `19`, and `q = c + 2`. -/
def Theorem_1 : Prop :=
  ∀ N : ℕ, Odd N → N.Weird → IsSquare N → cardDistinctFactors N ≤ 8 →
    7 ≤ cardDistinctFactors N ∧ (TwoSmallest N 3 5 ∨ TwoSmallest N 3 7) ∧
    (TwoSmallest N 3 7 → cardDistinctFactors N = 8 ∧ (excess N = 5 ∨ excess N = 15)) ∧
    (TwoSmallest N 3 5 → excess N = 7 ∨ excess N = 11 ∨
      ∃ c q a : ℕ, N = c * q ^ a ∧ IsKthLargestPrimeFactor N 1 q ∧ ¬ q ∣ c ∧
        cardDistinctFactors c = 7 ∧
        ((Odd c ∧ c.Weird ∧ IsSquare c ∧ (excess c = 7 ∨ excess c = 11)) ∨
         (excess c = -1 ∧ (IsKthPrimeFactor c 3 17 ∨ IsKthPrimeFactor c 3 19) ∧ q = c + 2)))

/-- The four rows of Corollary 2: `S(N) - 2N`, the two smallest primes, and the additional excluded
primes. -/
def Rows (N : ℕ) : Prop :=
  (excess N = 5 ∧ TwoSmallest N 3 7) ∨
  (excess N = 15 ∧ TwoSmallest N 3 7 ∧ ¬ 11 ∣ N) ∨
  (excess N = 7 ∧ TwoSmallest N 3 5 ∧ ¬ 7 ∣ N) ∨
  (excess N = 11 ∧ TwoSmallest N 3 5 ∧ ¬ 7 ∣ N ∧ ¬ 11 ∣ N)

/-- Corollary 2 (page 2). Let `N` be odd with exactly eight distinct prime factors. Then `N` is a primitive
weird square if and only if it satisfies one of the four rows. -/
def Corollary_2 : Prop :=
  ∀ N : ℕ, Odd N → cardDistinctFactors N = 8 → (PrimitiveWeird N ∧ IsSquare N ↔ Rows N)

/-- Proposition 3 (page 2). Let `c > 1` be odd with `S(c) = 2c - 1`. Suppose `q = c + t` is prime and
`0 < t < c - 1`. Then the following are equivalent: (1) `t ∉ 𝒫(c)`; (2) `cq` is weird; (3) `cq^a` is weird
for every integer `a ≥ 1`. -/
def Proposition_3 : Prop :=
  ∀ c t q : ℕ, 1 < c → Odd c → sigma 1 c = 2 * c - 1 → q = c + t → q.Prime → 0 < t → t < c - 1 →
    (t ∉ subsetSums c ↔ (c * q).Weird) ∧ ((c * q).Weird ↔ ∀ a : ℕ, 1 ≤ a → (c * q ^ a).Weird)

end LeanProofs.OCP.Erdos470ISquares
