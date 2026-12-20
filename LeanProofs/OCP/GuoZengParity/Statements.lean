import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq

/-!
# Statements: "Parity of the Guo-Zeng quotients" (open-conjectures-public, problems/guo-zeng-parity,
source commit ba5d7c6)

Notation of the paper (Section 1): `a ≥ 1`, `r ≥ 0`, `p = 2a+1`, `s = 2r+1`, `ε ∈ {1, -1}`,
`N_ε(n) = Σ_{k=0}^n ε^k (2k+1)^s C(2n+1, n-k)^p` and `Q_ε(n) = N_ε(n) / C(2n, n)` (an integer by part 1
of Theorem 1; here integer division). `bits(x)` is described by `Nat.testBit`.
-/

namespace LeanProofs.OCP.GuoZengParity.Paper

open Finset

/-- `N_ε(n)` with `p = 2a+1`, `s = 2r+1`. -/
def N (ε : ℤ) (a r n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * r + 1) * ((Nat.choose (2 * n + 1) (n - k) : ℕ) : ℤ) ^ (2 * a + 1)

/-- `Q_ε(n) = C(2n,n)⁻¹ N_ε(n)`. -/
def Q (ε : ℤ) (a r n : ℕ) : ℤ := N ε a r n / (Nat.choose (2 * n) n : ℤ)

/-- `c_ε(u)`: `c_1(u) = 1`; `c_{-1}(0) = 1`, `c_{-1}(u) = 0` for `u ≥ 1`. -/
def c (ε : ℤ) (u : ℕ) : ℤ := if ε = 1 then 1 else if u = 0 then 1 else 0

/-- `e_r(u)`: `e_0(u) = c_ε(u)`, `e_{r+1}(u) = (2u+1)² e_r(u) - 4u² e_r(u-1)` for `u ≥ 1`,
`e_{r+1}(0) = e_r(0)`. -/
def e (ε : ℤ) : ℕ → ℕ → ℤ
  | 0, u => c ε u
  | r + 1, 0 => e ε r 0
  | r + 1, u + 1 => (2 * ((u + 1 : ℕ) : ℤ) + 1) ^ 2 * e ε r (u + 1) - 4 * ((u + 1 : ℕ) : ℤ) ^ 2 * e ε r u

/-- `G_t(z)`: `G_0(z) = Σ_u C(z,u) C(n,u) e_r(u)`, `G_{t+1}(z) = Σ_u C(z,u) C(2n+1,n-u) G_t(u)`. -/
def G (ε : ℤ) (r n : ℕ) : ℕ → ℕ → ℤ
  | 0, z => ∑ u ∈ range (z + 1), (Nat.choose z u : ℤ) * (Nat.choose n u : ℤ) * e ε r u
  | t + 1, z => ∑ u ∈ range (z + 1), (Nat.choose z u : ℤ) * (Nat.choose (2 * n + 1) (n - u) : ℤ) * G ε r n t u

/-- `h_r(u) = Σ_{k=0}^u ε^k (2k+1)^(2r+1) C(2u+1, u-k)`. -/
def hsum (ε : ℤ) (r u : ℕ) : ℤ :=
  ∑ k ∈ range (u + 1), ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * r + 1) * (Nat.choose (2 * u + 1) (u - k) : ℤ)

/-- Theorem 1 (main, p. 2). Let `a ≥ 1`, `r ≥ 0`, `n ≥ 0`. (1) For both signs `(2n+1) C(2n,n)`
divides `N_ε(n)`. (2) `Q_1(n)` is odd iff `n = 2^b - 1` for some `b ≥ 0`. (3) `Q_{-1}(n)` is odd iff
`n` is even and no `i` has `i ∈ bits(n)` and `i+1 ∈ bits(n)`. -/
def Theorem_1 : Prop :=
  ∀ a r n : ℕ, 1 ≤ a →
    (∀ ε : ℤ, (ε = 1 ∨ ε = -1) → (2 * (n : ℤ) + 1) * (Nat.choose (2 * n) n : ℤ) ∣ N ε a r n) ∧
    (Odd (Q 1 a r n) ↔ ∃ b : ℕ, n = 2 ^ b - 1) ∧
    (Odd (Q (-1) a r n) ↔ Even n ∧ ¬ ∃ i : ℕ, n.testBit i = true ∧ n.testBit (i + 1) = true)


def Corollary_2 : Prop :=
  (¬ ∀ a n r : ℕ, 1 ≤ a → 1 ≤ n → (Odd (Q (-1) a r n) ↔ ∃ b c : ℕ, n = 2 ^ b + 2 ^ c)) ∧
  (¬ ∀ a n r : ℕ, 1 ≤ a → 1 ≤ n →
      (Odd (Q (-1) a r n) ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ n = 2 ^ b + 2 ^ c)) ∧
  (6 = 2 ^ 1 + 2 ^ 2 ∧ N (-1) 1 0 6 = 924 * 352716 ∧ Q (-1) 1 0 6 = 352716 ∧ Even (Q (-1) 1 0 6)) ∧
  ((¬ ∃ b c : ℕ, 42 = 2 ^ b + 2 ^ c) ∧ Even 42 ∧
      (¬ ∃ i : ℕ, (42 : ℕ).testBit i = true ∧ (42 : ℕ).testBit (i + 1) = true) ∧ Odd (Q (-1) 1 0 42)) ∧
  (3 = 2 ^ 1 + 2 ^ 0 ∧ Q (-1) 1 0 3 = 840) ∧
  (∀ a r : ℕ, 1 ≤ a →
    {n : ℕ | 1 ≤ n ∧ n ≤ 64 ∧ ¬ (Odd (Q (-1) a r n) ↔ ∃ b c : ℕ, n = 2 ^ b + 2 ^ c)} =
      ({3, 5, 6, 9, 12, 17, 24, 33, 42, 48} : Set ℕ) ∧
    {n : ℕ | 1 ≤ n ∧ n ≤ 64 ∧ ¬ (Odd (Q (-1) a r n) ↔ ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ n = 2 ^ b + 2 ^ c)} =
      ({2, 6, 12, 24, 42, 48} : Set ℕ))

/-- Theorem 4 (chain, p. 3). For every `p ≥ 2`, `r ≥ 0`, `n ≥ 0` and both signs,
`Σ_{k=0}^n ε^k (2k+1)^(2r+1) C(2n+1, n-k)^p = (2n+1) C(2n,n) G_{p-2}(n)`. -/
def Theorem_4 : Prop :=
  ∀ p r n : ℕ, 2 ≤ p → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
    ∑ k ∈ range (n + 1), ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * r + 1) * ((Nat.choose (2 * n + 1) (n - k) : ℕ) : ℤ) ^ p =
      (2 * (n : ℤ) + 1) * (Nat.choose (2 * n) n : ℤ) * G ε r n (p - 2) n

/-- Lemma 5 (inner, p. 3). For all `r, u ≥ 0`, `u!² h_r(u) = (2u+1)! e_r(u)`; moreover `e_r(0) = 1`
and `e_r(u) ≡ c_ε(u) (mod 2)` (both signs). -/
def Lemma_5 : Prop :=
  ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ r u : ℕ,
    (u.factorial : ℤ) ^ 2 * hsum ε r u = ((2 * u + 1).factorial : ℤ) * e ε r u ∧ e ε r 0 = 1 ∧
    e ε r u ≡ c ε u [ZMOD 2]

/-- Lemma 6 (p. 4). For `0 ≤ k ≤ n` and `0 ≤ z ≤ n`,
`Σ_{u=0}^z C(z,u) C(2n+1,n-u) C(u,k) C(u+n+1,n-k) = C(z,k) C(z+n+1,n-k) C(2n+1,n-k)`. -/
def Lemma_6 : Prop :=
  ∀ n k z : ℕ, k ≤ n → z ≤ n →
    ∑ u ∈ range (z + 1), Nat.choose z u * Nat.choose (2 * n + 1) (n - u) * Nat.choose u k *
        Nat.choose (u + n + 1) (n - k) =
      Nat.choose z k * Nat.choose (z + n + 1) (n - k) * Nat.choose (2 * n + 1) (n - k)

end LeanProofs.OCP.GuoZengParity.Paper
