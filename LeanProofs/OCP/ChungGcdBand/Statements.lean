import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.IsPrimePow
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Finite.Basic


namespace LeanProofs.OCP.ChungGcdBand

/-- The largest prime power not exceeding `n` (the paper's `p^e`). -/
noncomputable def largestPrimePower (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ IsPrimePow m}

/-- The prime `p` with `p^e` the largest prime power not exceeding `n`. -/
noncomputable def distinguishedPrime (n : ℕ) : ℕ :=
  (largestPrimePower n).minFac

/-- Soulé's threshold `b(n) = n - p^e`. -/
noncomputable def soule (n : ℕ) : ℕ :=
  n - largestPrimePower n

/-- The gcd of the binomial coefficients `C(n, k)` with `b(n) < k < n - b(n)` and `gcd(n, k) = 1`. -/
noncomputable def gcdCoprimeBand (n : ℕ) : ℕ :=
  ((Finset.Ioo (soule n) (n - soule n)).filter (Nat.Coprime n)).gcd (n.choose ·)

/-- The set `B₁(n)` of the paper (p. 3 of the source): the values `C(n,k)` with `b(n) < k < n - b(n)`
and `gcd(n,k) = 1`. -/
noncomputable def B1 (n : ℕ) : Finset ℕ :=
  ((Finset.Ioo (soule n) (n - soule n)).filter (Nat.Coprime n)).image (n.choose ·)

/-- `δ_q(n) = ν_q(gcd B₁(n)) - ν_q(np)` of equation (1), as an integer. -/
noncomputable def delta (q n : ℕ) : ℤ :=
  (padicValNat q ((B1 n).gcd id) : ℤ) - (padicValNat q (n * distinguishedPrime n) : ℤ)

/-- Theorem 2 (th:main, p. 2). Let `n = 4782975 = 3^14 + 6 = 3·5²·63773`. Then `p^e = p = 4782971`,
`b(n) = 4` and `gcd B₁(n) = 3²·5²·63773·4782971 = 3np = 68630492156175`. In particular Conjecture 5.2
fails at `n = 4782975` (an odd `n > 2`, not a prime power, with `gcd B₁(n) ≠ np`), and `δ₃(n) = 1`. -/
def Theorem_2 : Prop :=
  (4782975 : ℕ) = 3 ^ 14 + 6 ∧ (4782975 : ℕ) = 3 * 5 ^ 2 * 63773 ∧
  largestPrimePower 4782975 = 4782971 ∧ Nat.Prime 4782971 ∧
  distinguishedPrime 4782975 = 4782971 ∧ soule 4782975 = 4 ∧
  (B1 4782975).gcd id = 3 ^ 2 * 5 ^ 2 * 63773 * 4782971 ∧
  3 ^ 2 * 5 ^ 2 * 63773 * 4782971 = 3 * 4782975 * distinguishedPrime 4782975 ∧
  3 * 4782975 * distinguishedPrime 4782975 = 68630492156175 ∧
  (2 < 4782975 ∧ Odd 4782975 ∧ ¬ IsPrimePow 4782975 ∧
    (B1 4782975).gcd id ≠ 4782975 * distinguishedPrime 4782975) ∧
  delta 3 4782975 = 1

/-- Theorem 3 (th:famA, p. 2). Let `s ≥ 2` with `s ≡ 2 (mod 4)`. Suppose `3^s + 2` is a prime power
and `3^s + 4` is not. Then `n = 3^s + 6` is odd, is not a prime power, `9` divides every element of
`B₁(n)`, and `ν₃(np) = 1`. Hence `gcd B₁(n) ≠ np`. -/
def Theorem_3 : Prop :=
  ∀ s : ℕ, 2 ≤ s → s % 4 = 2 → IsPrimePow (3 ^ s + 2) → ¬ IsPrimePow (3 ^ s + 4) →
    Odd (3 ^ s + 6) ∧ ¬ IsPrimePow (3 ^ s + 6) ∧ (∀ x ∈ B1 (3 ^ s + 6), 9 ∣ x) ∧
    padicValNat 3 ((3 ^ s + 6) * distinguishedPrime (3 ^ s + 6)) = 1 ∧
    (B1 (3 ^ s + 6)).gcd id ≠ (3 ^ s + 6) * distinguishedPrime (3 ^ s + 6)

/-- Theorem 4 (th:famB, p. 2). Let `r ≥ 6` with `r ≡ 6 (mod 84)`, `s = r + 15`, `n = 3^s + 3^r + 3`.
If some prime power lies in `(3^s, n]`, then `n` is odd, is not a prime power, `9` divides every
element of `B₁(n)`, and `ν₃(np) = 1`. Hence `gcd B₁(n) ≠ np`. -/
def Theorem_4 : Prop :=
  ∀ r : ℕ, 6 ≤ r → r % 84 = 6 →
    (∃ m : ℕ, 3 ^ (r + 15) < m ∧ m ≤ 3 ^ (r + 15) + 3 ^ r + 3 ∧ IsPrimePow m) →
    Odd (3 ^ (r + 15) + 3 ^ r + 3) ∧ ¬ IsPrimePow (3 ^ (r + 15) + 3 ^ r + 3) ∧
    (∀ x ∈ B1 (3 ^ (r + 15) + 3 ^ r + 3), 9 ∣ x) ∧
    padicValNat 3 ((3 ^ (r + 15) + 3 ^ r + 3) * distinguishedPrime (3 ^ (r + 15) + 3 ^ r + 3)) = 1 ∧
    (B1 (3 ^ (r + 15) + 3 ^ r + 3)).gcd id ≠
      (3 ^ (r + 15) + 3 ^ r + 3) * distinguishedPrime (3 ^ (r + 15) + 3 ^ r + 3)

/-- Corollary 5 (cor:inf, p. 2). There are infinitely many odd `n > 2` that are not prime powers and
satisfy `gcd B₁(n) ≠ np`. The least member of the family of Theorem 4 is
`n = 3^21 + 3^6 + 3 = 10460353935`, for which `p^e = 3^21 + 670 = 10460353873` is prime. -/
def Corollary_5 : Prop :=
  Set.Infinite {n : ℕ | 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ (B1 n).gcd id ≠ n * distinguishedPrime n} ∧
  (3 : ℕ) ^ 21 + 3 ^ 6 + 3 = 10460353935 ∧
  largestPrimePower 10460353935 = 3 ^ 21 + 670 ∧ (3 : ℕ) ^ 21 + 670 = 10460353873 ∧
  Nat.Prime 10460353873

/-- Proposition 6 (prop:min, p. 3, "computed"). Conjecture 5.2 holds for every odd `n` with
`2 < n < 4782975` that is not a prime power, and `4782975` is the only odd counterexample up to
`10^8`. The second sentence is the last two conjuncts: `4782975` is an odd counterexample up to
`10^8`, and every odd counterexample up to `10^8` equals it. -/
def Proposition_6 : Prop :=
  (∀ n : ℕ, 2 < n → n < 4782975 → Odd n → ¬ IsPrimePow n → (B1 n).gcd id = n * distinguishedPrime n) ∧
  (2 < 4782975 ∧ (4782975 : ℕ) ≤ 10 ^ 8 ∧ Odd 4782975 ∧ ¬ IsPrimePow 4782975 ∧
    (B1 4782975).gcd id ≠ 4782975 * distinguishedPrime 4782975) ∧
  (∀ n : ℕ, 2 < n → n ≤ 10 ^ 8 → Odd n → ¬ IsPrimePow n →
    (B1 n).gcd id ≠ n * distinguishedPrime n → n = 4782975)

end LeanProofs.OCP.ChungGcdBand
