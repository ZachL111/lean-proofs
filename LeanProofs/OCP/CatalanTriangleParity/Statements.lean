import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Parity

/-!
# Statements: "Parity of sums from the Catalan triangle" (open-conjectures-public,
problems/catalan-triangle-parity, source commit ba5d7c6)

`B_{n,k} = (k/n) C(2n, n-k)` (exact division), `S_{m,p}(n) = Σ_{k=1}^n k^m B_{n,k}^p`,
`D_n = C(2n, n)`, `Q_{m,p}(n) = 2 S_{m,p}(n) / D_n` (integer division; an integer when `m + p` is odd
by Guo and Wang, Theorem 10 below).
-/

namespace LeanProofs.OCP.CatalanTriangleParity.Paper

open Finset

/-- `B_{n,k} = (k/n) C(2n, n-k)`. -/
def B (n k : ℕ) : ℕ := k * Nat.choose (2 * n) (n - k) / n

/-- `S_{m,p}(n) = Σ_{k=1}^n k^m B_{n,k}^p`. -/
def S (m p n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, (k : ℤ) ^ m * (B n k : ℤ) ^ p

/-- `D_n = C(2n, n)`. -/
def D (n : ℕ) : ℤ := (Nat.choose (2 * n) n : ℤ)

/-- `C(2n-1, n)`. -/
def Hc (n : ℕ) : ℤ := (Nat.choose (2 * n - 1) n : ℤ)

/-- `Q_{m,p}(n) = 2 S_{m,p}(n) / D_n`. -/
def Q (m p n : ℕ) : ℤ := 2 * S m p n / D n

/-- `e_R(u)`: `e_0(0) = 0`, `e_0(u) = 1` for `u ≥ 1`, `e_{R+1}(u) = u² e_R(u) - u(u-1) e_R(u-1)`. -/
def e : ℕ → ℕ → ℤ
  | 0, u => if u = 0 then 0 else 1
  | R + 1, u => (u : ℤ) ^ 2 * e R u - (u : ℤ) * ((u : ℤ) - 1) * e R (u - 1)

/-- The chain sums `G_t(z)` for fixed `R` and `n` (Section 3.2). -/
def G (R n : ℕ) : ℕ → ℕ → ℤ
  | 0, z => ∑ u ∈ range (z + 1), (Nat.choose z u : ℤ) * (Nat.choose n u : ℤ) * ((u : ℤ) * e R u)
  | t + 1, z => ∑ u ∈ range (z + 1), (Nat.choose z u : ℤ) * (Nat.choose (2 * n) (n - u) : ℤ) * G R n t u

/-- Theorem 1 (main, p. 2). Let `m ≥ 0`, `p ≥ 2`, `m + p` odd, `n ≥ 1`. (1) If `m = 0`, `Q_{0,p}(n)` is
odd iff `n = 2^a - 2^b` for some `0 ≤ b < a`. (2) If `m ≥ 2` is even, `Q_{m,p}(n)` is odd iff
`n = 2^a - 1` for some `a ≥ 1`. (3) If `m` is odd, `Q_{m,p}(n)` is odd iff `n = 1`. -/
def Theorem_1 : Prop :=
  ∀ m p n : ℕ, 2 ≤ p → (m + p) % 2 = 1 → 1 ≤ n →
    (m = 0 → (Odd (Q m p n) ↔ ∃ a b : ℕ, b < a ∧ n = 2 ^ a - 2 ^ b)) ∧
    (2 ≤ m → m % 2 = 0 → (Odd (Q m p n) ↔ ∃ a : ℕ, 1 ≤ a ∧ n = 2 ^ a - 1)) ∧
    (m % 2 = 1 → (Odd (Q m p n) ↔ n = 1))

open Classical in
/-- Corollary 2 (cor, p. 2). Conjectures 7.2 and 7.4 of Guo and Zeng are true. Conjecture 7.3 is
false: for `s = 1`, every `r ≥ 0` and every `n ≥ 3` of the form `2^a + 1` (including `n = 3 = 4^1-1`),
`Σ_k k^(2r+1) B_{n,k}^2 ≡ 0 (mod C(2n,n))`, while the conjecture asserts `≡ C(2n-1,n)`. The smallest
case is `n = 3`, `r = 0`: `B_{3,k} = 5, 4, 1` and `Σ_k k B_{3,k}^2 = 60 ≡ 0 (mod 20)`. -/
def Corollary_2 : Prop :=
  -- Conjecture 7.2
  (∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
    (S 0 (2 * r + 1) n ≡ Hc n [ZMOD D n] ↔ ∃ a b : ℕ, b < a ∧ n = 2 ^ a - 2 ^ b)) ∧
  -- Conjecture 7.4
  (∀ n r s : ℕ, 1 ≤ n → 1 ≤ r → 1 ≤ s →
    S (2 * r) (2 * s + 1) n ≡ (if ∃ a : ℕ, n = 2 ^ a - 1 then Hc n else 0) [ZMOD D n]) ∧

  (¬ ∀ r s n : ℕ, 1 ≤ s → 4 ^ s - 1 ≤ n →
    S (2 * r + 1) (2 * s) n ≡
      (if n = 4 ^ s - 1 ∨ ∃ a : ℕ, n = 2 ^ a + 1 then Hc n * 4 ^ (s - 1) else 0) [ZMOD D n * 4 ^ (s - 1)]) ∧
  (∀ r n : ℕ, 3 ≤ n → (∃ a : ℕ, n = 2 ^ a + 1) →
    S (2 * r + 1) 2 n ≡ 0 [ZMOD D n] ∧ ¬ S (2 * r + 1) 2 n ≡ Hc n [ZMOD D n]) ∧
  (3 = 4 ^ 1 - 1 ∧ 3 = 2 ^ 1 + 1) ∧
  (B 3 1 = 5 ∧ B 3 2 = 4 ∧ B 3 3 = 1 ∧ S 1 2 3 = 60 ∧ D 3 = 20 ∧ S 1 2 3 ≡ 0 [ZMOD 20])

open Classical in
/-- Theorem 3 (s1, p. 3). For every `r ≥ 0` and `n ≥ 3`, `Σ_k k^(2r+1) B_{n,k}^2 ≡ 2 C(2n-1,n)` if
`n = 3` or `n = 2^a + 1`, and `≡ 0` otherwise, modulo `2 C(2n,n)`. -/
def Theorem_3 : Prop :=
  ∀ r n : ℕ, 3 ≤ n →
    S (2 * r + 1) 2 n ≡ (if n = 3 ∨ ∃ a : ℕ, n = 2 ^ a + 1 then 2 * Hc n else 0) [ZMOD 2 * D n]

/-- Theorem 7 (chain, p. 4). Fix `R` and `n ≥ 1`. For `t ≥ 0`,
`2 Σ_{k=0}^n k^(2R+1) C(2n,n-k)^(t+2) = C(2n,n) G_t(n)`. Consequently, if `m + p = 2R + 1` and
`p ≥ 2`, then `2 n^p S_{m,p}(n) = C(2n,n) G_{p-2}(n)`. -/
def Theorem_7 : Prop :=
  ∀ R n : ℕ, 1 ≤ n →
    (∀ t : ℕ, 2 * ∑ k ∈ range (n + 1), (k : ℤ) ^ (2 * R + 1) * (Nat.choose (2 * n) (n - k) : ℤ) ^ (t + 2) =
      D n * G R n t n) ∧
    (∀ m p : ℕ, m + p = 2 * R + 1 → 2 ≤ p → 2 * (n : ℤ) ^ p * S m p n = D n * G R n (p - 2) n)

/-- Proposition 9 (odd, p. 4). Let `n` be odd, `m + p` odd, `p ≥ 2` (and `R` with `m + p = 2R+1`).
Then `n^p Q_{m,p}(n) = G_{p-2}(n)`, so `Q_{m,p}(n) ≡ G_{p-2}(n) (mod 2)`. If `p` is odd, `Q_{m,p}(n)`
is odd iff `n = 2^a - 1`; if `p` is even, iff `n = 1`. -/
def Proposition_9 : Prop :=
  ∀ m p n R : ℕ, n % 2 = 1 → m + p = 2 * R + 1 → 2 ≤ p →
    (n : ℤ) ^ p * Q m p n = G R n (p - 2) n ∧ Q m p n ≡ G R n (p - 2) n [ZMOD 2] ∧
    (p % 2 = 1 → (Odd (Q m p n) ↔ ∃ a : ℕ, n = 2 ^ a - 1)) ∧
    (p % 2 = 0 → (Odd (Q m p n) ↔ n = 1))

/-- `[k] = 1 + q + ⋯ + q^(k-1)`. -/
noncomputable def qint (k : ℕ) : Polynomial ℤ := ∑ i ∈ range k, Polynomial.X ^ i

/-- The Gaussian binomial coefficient, by the `q`-Pascal rule
`[M, j] = [M-1, j-1] + q^j [M-1, j]`. -/
noncomputable def qbin : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | M + 1, j + 1 => qbin M j + Polynomial.X ^ (j + 1) * qbin M (j + 1)

/-- `B_{n,k}(q) = [2n-1, n-k] - q^k [2n-1, n-k-1]` (the second term is `0` when `k = n`). -/
noncomputable def qB (n k : ℕ) : Polynomial ℤ :=
  qbin (2 * n - 1) (n - k) - if k < n then Polynomial.X ^ k * qbin (2 * n - 1) (n - k - 1) else 0

/-- Theorem 10 (Guo and Wang, Theorem 1.3, as quoted on p. 5; a cited theorem). Let `n ≥ 1`, `m ≥ 0`,
`p ≥ 1` with `m + p` odd. Then
`P(q) = [2n, n]⁻¹ Σ_{k=1}^n (1 + q^k) [k]^m B_{n,k}(q)^p q^{-(m+p+1)k/2}` is a Laurent polynomial in
`q` with integer coefficients. -/
def Theorem_10 : Prop :=
  ∀ n m p : ℕ, 1 ≤ n → 1 ≤ p → (m + p) % 2 = 1 →
    ∃ P : LaurentPolynomial ℤ, P * Polynomial.toLaurent (qbin (2 * n) n) =
      ∑ k ∈ Icc 1 n, Polynomial.toLaurent ((1 + Polynomial.X ^ k) * qint k ^ m * qB n k ^ p) *
        LaurentPolynomial.T (-(((m + p + 1) / 2 * k : ℕ) : ℤ))

/-- Lemma 11 (minus, p. 5). `[M, j]` at `q = -1` equals `0` if `M` is even and `j` odd, and
`C(⌊M/2⌋, ⌊j/2⌋)` otherwise, for `0 ≤ j ≤ M`. (The paper's remark that both sides are `0` for `j < 0`
concerns negative `j`, which `qbin` on `ℕ` does not have.) -/
def Lemma_11 : Prop :=
  ∀ M j : ℕ, j ≤ M →
    (qbin M j).eval (-1) = if M % 2 = 0 ∧ j % 2 = 1 then 0 else ((M / 2).choose (j / 2) : ℤ)

/-- Proposition 12 (even, p. 5). Let `n = 2n'` with `n' ≥ 1`, and `m + p` odd. If `m ≥ 1`, then
`Q_{m,p}(n)` is even. If `m = 0`, then `Q_{0,p}(n) ≡ Q_{0,p}(n') (mod 2)`. The paper's standing assumption
`p ≥ 1` (Section 1, "For integers `m ≥ 0`, `p ≥ 1` put ...") is a hypothesis. -/
def Proposition_12 : Prop :=
  ∀ m p n' : ℕ, 1 ≤ p → 1 ≤ n' → (m + p) % 2 = 1 →
    (1 ≤ m → Even (Q m p (2 * n'))) ∧ (m = 0 → Q 0 p (2 * n') ≡ Q 0 p n' [ZMOD 2])

end LeanProofs.OCP.CatalanTriangleParity.Paper
