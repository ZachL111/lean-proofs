import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Statements: "The gcd equalities of Guo, Jouhet and Zeng" (open-conjectures-public,
problems/gjz-gcd-equalities, source commit ba5d7c6)

The definitions `S`, `betaAux`, `beta`, `sixesThenBig`, `gammaAux`, `gamma`, `IsGcdOfFamily`,
`SecondEquality` are copied from the paper's Lean file `lean/GJZ/Second.lean` (same commit).
`H s n = S s n / C(2n,n)` uses integer division; Proposition 7 of the paper (`C(2n,n) ∣ S_s(n)`)
makes this the paper's `H_s(n)`.
-/

namespace LeanProofs.OCP.GjzGcdEqualities
open Finset

/-- `S s n = ∑_{k=-n}^{n} (-1)^k C(2n, n+k)^s`, summed over integers `k`.
For `k ∈ [-n, n]` we have `(-1)^k = (-1)^|k|` and `n + k ≥ 0`. -/
def S (s n : ℕ) : ℤ :=
  ∑ k ∈ Icc (-(n : ℤ)) n, (-1 : ℤ) ^ k.natAbs * ((Nat.choose (2 * n) ((n : ℤ) + k).toNat : ℕ) : ℤ) ^ s

/-- The paper writes `n = [b₁ ⋯ bₛ]₇`, most significant digit first. `betaAux` takes the
digits in that order and counts the digits `1` that are not immediately followed by
`4`, `5` or `6`. -/
def betaAux : List ℕ → ℕ
  | [] => 0
  | d :: rest =>
      (if d = 1 ∧ ¬ (rest.head? = some 4 ∨ rest.head? = some 5 ∨ rest.head? = some 6) then 1 else 0)
        + betaAux rest

/-- `β(n)`: `Nat.digits 7 n` lists the digits least significant first, so we reverse it. -/
def beta (n : ℕ) : ℕ := betaAux (Nat.digits 7 n).reverse

/-- `sixesThenBig l` holds when `l` begins with zero or more `6`s followed by one of
`7, …, 12`. -/
def sixesThenBig : List ℕ → Bool
  | [] => false
  | d :: rest => if d = 6 then sixesThenBig rest else (decide (7 ≤ d) && decide (d ≤ 12))

/-- Counts the digits `1` immediately followed by one of `7, …, 12`, or immediately followed
by a number of `6`s and then one of `7, …, 12` (digits most significant first). -/
def gammaAux : List ℕ → ℕ
  | [] => 0
  | d :: rest => (if d = 1 ∧ sixesThenBig rest = true then 1 else 0) + gammaAux rest

/-- `γ(n)`, from the base 13 digits written most significant first. -/
def gamma (n : ℕ) : ℕ := gammaAux (Nat.digits 13 n).reverse

/-- `g` is a greatest common divisor of the family `f r`, `r ≥ 1`. -/
def IsGcdOfFamily (g : ℤ) (f : ℕ → ℤ) : Prop :=
  (∀ r, 1 ≤ r → g ∣ f r) ∧ ∀ d : ℤ, (∀ r, 1 ≤ r → d ∣ f r) → d ∣ g

/-- The second equality of Conjecture 5.4. -/
def SecondEquality : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsGcdOfFamily (((Nat.choose (2 * n) n : ℕ) : ℤ) * 7 ^ beta n * 13 ^ gamma n)
      (fun r => S (3 * r + 1) n)

/-- `H_s(n) = S_s(n) / C(2n, n)`. -/
def H (s n : ℕ) : ℤ := S s n / (Nat.choose (2 * n) n : ℤ)

/-- Theorem 1 (thm:74, p. 2). The second equality fails at `n = 74`. In base 7, `74 = [134]_7`, so
`β(74) = 1`; in base 13, `74 = [5 9]_13`, so `γ(74) = 0`. The prediction would make `7·C(148,74)`
divide `S_4(74)`. In fact `S_4(74) ≡ 5·C(148,74) (mod 7·C(148,74))`, that is `H_4(74) ≡ 5 (mod 7)`,
with the printed values of `C(148,74)` and `H_4(74)`. -/
def Theorem_1 : Prop :=
  Nat.digits 7 74 = [4, 3, 1] ∧ beta 74 = 1 ∧ Nat.digits 13 74 = [9, 5] ∧ gamma 74 = 0 ∧
  ¬ IsGcdOfFamily (((Nat.choose (2 * 74) 74 : ℕ) : ℤ) * 7 ^ beta 74 * 13 ^ gamma 74)
      (fun r => S (3 * r + 1) 74) ∧
  ¬ ((7 * Nat.choose 148 74 : ℕ) : ℤ) ∣ S 4 74 ∧
  S 4 74 % ((7 * Nat.choose 148 74 : ℕ) : ℤ) = 5 * (Nat.choose 148 74 : ℤ) ∧
  H 4 74 % 7 = 5 ∧
  Nat.choose 148 74 = 23362265873332749085315221863910685052043000 ∧
  H 4 74 = 677456925474577805761824344586828941546945402123957025727297238349219570649500117100317826011596484205046860879 ∧
  S 4 74 = (Nat.choose 148 74 : ℤ) * H 4 74 ∧
  ¬ SecondEquality

/-! ## Definitions for the remaining results -/

/-- The base `p` digit of `n` at position `i`. -/
def digit (p n i : ℕ) : ℕ := n / p ^ i % p

/-- The carry `b_i ∈ {0,1}` entering position `i` when `n` is doubled in base `p`:
`b_i = ⌊2 (n mod p^i) / p^i⌋`. -/
def carry (p n i : ℕ) : ℕ := 2 * (n % p ^ i) / p ^ i

/-- `β*(n)`: the number of base `7` digits `x_i = 1` with incoming carry `b_i = 0`. -/
def betaStar (n : ℕ) : ℕ := #{i ∈ range (n + 1) | digit 7 n i = 1 ∧ carry 7 n i = 0}

/-- `α(n)`: the number of maximal blocks of nonzero ternary digits that contain a `2` (the
paper's reading of "the number of disconnected 2s", p. 2). -/
def alpha (n : ℕ) : ℕ := ((Nat.digits 3 n).splitOn 0).countP (fun l => decide (2 ∈ l))

/-- `d` divides `G_j(n) = gcd(H_{3r+j}(n), r ≥ 1)`, i.e. `d` divides every member. -/
def DividesG (d : ℤ) (j n : ℕ) : Prop := ∀ r, 1 ≤ r → d ∣ H (3 * r + j) n

/-- The chain sum from `z`: `t` further steps `z = z_0 ≥ z_1 ≥ ⋯ ≥ z_t ≥ 0` with weights
`C(z_{i-1}, z_i) C(Y, X - z_i)`. -/
def chainFrom (X Y : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t + 1, z => ∑ w ∈ range (z + 1), Nat.choose z w * Nat.choose Y (X - w) * chainFrom X Y t w

/-- `Z_t(X, Y)`, the chain sum of Section 2 (starting at `z_0 = X`). -/
def Z (t X Y : ℕ) : ℕ := chainFrom X Y t X

/-- `ℓ_s(x, b) = Z_{s-2}(x, 2x + b)` (Definition 8). -/
def ell (s x b : ℕ) : ℕ := Z (s - 2) x (2 * x + b)

/-- All splittings of a list into consecutive nonempty parts. -/
def compositions {α : Type} : List α → List (List (List α))
  | [] => [[]]
  | a :: l => (compositions l).flatMap fun c =>
      match c with
      | [] => [[[a]]]
      | d :: c' => [[a] :: d :: c', (a :: d) :: c']

/-- The value `X_B = ∑ x_i p^i` of the first coordinates of a word (units position first). -/
def wordX (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | a :: l => a.1 + p * wordX p l

/-- The value `Y_B = ∑ y_i p^i` of the second coordinates of a word. -/
def wordY (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | a :: l => a.2 + p * wordY p l

/-- Theorem 2 (thm:second, p. 3). Parts (a)-(e). -/
def Theorem_2 : Prop :=
  -- (a)
  (∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, 1 ≤ r →
    (7 : ℤ) ^ betaStar n * 13 ^ gamma n ∣ H (3 * r + 1) n ∧
    (Nat.choose (2 * n) n : ℤ) * 7 ^ betaStar n * 13 ^ gamma n ∣ S (3 * r + 1) n) ∧
  -- (b)
  (∀ n : ℕ, 1 ≤ n →
    (DividesG 7 1 n ↔ 1 ≤ betaStar n) ∧ (DividesG 13 1 n ↔ 1 ≤ gamma n) ∧
    (betaStar n = 0 → ¬ (7 : ℤ) ∣ H 10 n) ∧ (gamma n = 0 → ¬ (13 : ℤ) ∣ H 10 n)) ∧
  -- (c)
  (164157502843 = 48 + 35 * 73 + 20 * 73 ^ 2 + 40 * 73 ^ 3 + 13 * 73 ^ 4 + 6 * 73 ^ 5 + 1 * 73 ^ 6 ∧
    (∀ n : ℕ, 1 ≤ n → n % 73 ^ 7 = 164157502843 % 73 ^ 7 → DividesG 73 1 n) ∧
    ∀ n : ℕ, 1 ≤ n → n < 164157502843 → ¬ DividesG 73 1 n) ∧
  -- (d)
  (∀ p : ℕ, p.Prime → ((p < 200 ∧ p ≠ 7 ∧ p ≠ 13 ∧ p ≠ 73) ∨ p % 3 = 2) →
    ∀ n : ℕ, 1 ≤ n → ¬ DividesG p 1 n) ∧
  -- (e)
  (∀ d : ℕ, 1 ≤ d →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ DividesG ((7 : ℤ) ^ (betaStar n + d)) 1 n} ∧
    Set.Infinite {n : ℕ | 1 ≤ n ∧ DividesG ((13 : ℤ) ^ (gamma n + d)) 1 n})

/-- Theorem 3 (thm:third, p. 3). For every `n ≥ 1` and `h ≥ 1`,
`gcd(S_{hr+2}(n), r = 1, 2, …) = C(2n, n)`. In particular the third equality holds. -/
def Theorem_3 : Prop :=
  ∀ n h : ℕ, 1 ≤ n → 1 ≤ h →
    IsGcdOfFamily (Nat.choose (2 * n) n : ℤ) (fun r => S (h * r + 2) n)

/-- Theorem 4 (thm:first, p. 3). (a) `3^α(n) ∣ H_{3r}(n)` for `r ≥ 1`, `H_6(n)/3^α(n) ≡ 1 (mod 3)`,
hence `ν₃(G₀(n)) = α(n)`. (b) No prime `p ≡ 2 (mod 3)` and no prime `p < 200` other than `3`
divides `G₀(n)`. Consequently `G₀(n) = 3^α(n) m` with every prime factor of `m` congruent to `1`
modulo `3` and larger than `200`. -/
def Theorem_4 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((∀ r : ℕ, 1 ≤ r → (3 : ℤ) ^ alpha n ∣ H (3 * r) n) ∧ (H 6 n / 3 ^ alpha n) % 3 = 1 ∧
      ∀ g : ℤ, IsGcdOfFamily g (fun r => H (3 * r) n) → padicValInt 3 g = alpha n) ∧
    (∀ p : ℕ, p.Prime → (p % 3 = 2 ∨ (p < 200 ∧ p ≠ 3)) → ¬ DividesG p 0 n) ∧
    (∀ g : ℤ, IsGcdOfFamily g (fun r => H (3 * r) n) →
      ∃ m : ℤ, g = 3 ^ alpha n * m ∧ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m → q % 3 = 1 ∧ 200 < q)

/-- Proposition 7 (prop:chain, p. 5). For `b ∈ {0,1}`, `x ≥ 0`, `s ≥ 2`,
`Z_{s-2}(x, 2x+b) = x!²/(2x+b)! ∑_{k ∈ R_b} λ_k C(2x+b, x-k)^s` (with `R_0 = ℤ`, `λ_k = (-1)^k`;
`R_1 = ℕ`, `λ_k = (-1)^k (2k+1)`; terms with `x - k ∉ [0, 2x+b]` vanish). In particular
`H_s(n) = Z_{s-2}(n, 2n)` is a positive integer for all `n ≥ 0`, `s ≥ 2`. -/
def Proposition_7 : Prop :=
  (∀ x s : ℕ, 2 ≤ s →
    (Z (s - 2) x (2 * x) : ℚ) = (x.factorial ^ 2 : ℚ) / (2 * x).factorial *
      ∑ k ∈ Icc (-(x : ℤ)) x, (-1 : ℚ) ^ k.natAbs * (Nat.choose (2 * x) (x - k).toNat : ℚ) ^ s) ∧
  (∀ x s : ℕ, 2 ≤ s →
    (Z (s - 2) x (2 * x + 1) : ℚ) = (x.factorial ^ 2 : ℚ) / (2 * x + 1).factorial *
      ∑ k ∈ range (x + 1), (-1 : ℚ) ^ k * (2 * k + 1) * (Nat.choose (2 * x + 1) (x - k) : ℚ) ^ s) ∧
  (∀ n s : ℕ, 2 ≤ s → (Nat.choose (2 * n) n : ℤ) ∣ S s n ∧ H s n = Z (s - 2) n (2 * n) ∧ 0 < H s n)

/-- Proposition 9 (prop:digits, p. 5). For a prime `p` and `X, Y ≥ 0` with base `p` digits
`x_i, y_i`, `Z_t(X, Y) ≡ ∏_i Z_t(x_i, y_i) (mod p)` (positions beyond both expansions contribute
`Z_t(0, 0) = 1`). -/
def Proposition_9 : Prop :=
  ∀ p t X Y : ℕ, p.Prime →
    Nat.ModEq p (Z t X Y) (∏ i ∈ range (X + Y + 1), Z t (digit p X i) (digit p Y i))

/-- Theorem 10 (thm:digits, p. 6, digit factorization). For every prime `p`, `n ≥ 0`, `s ≥ 2`,
`H_s(n) ≡ ∏_i ℓ_s(x_i, b_i) (mod p)` over the positions of `2n` (`x_i` the digits of `n`, `b_i` the
carries of doubling). -/
def Theorem_10 : Prop :=
  ∀ p n s : ℕ, p.Prime → 2 ≤ s →
    Int.ModEq p (H s n) ((∏ i ∈ range (2 * n + 1), ell s (digit p n i) (carry p n i) : ℕ) : ℤ)

/-- Theorem 16 (thm:blocks, p. 10). For every odd prime `p`, every `t ≥ 0` and every word `B` of
pairs of base `p` digits, `p^(|B|-1) ∣ W(B)`, where `W` is the unique integer function on words with
`Z(B) = ∑_{B = C_1 ⋯ C_q} ∏ W(C_m)` for every word, `Z(B) = Z_t(X_B, Y_B)` (eq. (5)). Stated for
every function `W` satisfying (5) on all words of base `p` digit pairs. -/
def Theorem_16 : Prop :=
  ∀ p t : ℕ, p.Prime → p ≠ 2 → ∀ W : List (ℕ × ℕ) → ℤ,
    (∀ B : List (ℕ × ℕ), B ≠ [] → (∀ a ∈ B, a.1 < p ∧ a.2 < p) →
      (Z t (wordX p B) (wordY p B) : ℤ) = ((compositions B).map fun c => (c.map W).prod).sum) →
    ∀ B : List (ℕ × ℕ), B ≠ [] → (∀ a ∈ B, a.1 < p ∧ a.2 < p) →
      (p : ℤ) ^ (B.length - 1) ∣ W B

end LeanProofs.OCP.GjzGcdEqualities
