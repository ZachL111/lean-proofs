import LeanProofs.Common.ArithmeticDerivative
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Order.LiminfLimsup

/-! Statements of "An infinite inverse chain for the arithmetic derivative" (Z. J. Lewis), open-conjectures-public
commit ba5d7c6, `problems/derivative-tree/main.tex`. `D` is `LeanProofs.Common.arithDeriv`. -/

namespace LeanProofs.OCP.DerivativeTree

open LeanProofs.Common Real Filter Topology
open scoped Classical

/-- `m = pqr` with `p < q < r` distinct primes, each in `(√n/3, √n)`. -/
def ThreePrimesNear (n m : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ m = p * q * r ∧
    ∀ x ∈ ({p, q, r} : Finset ℕ), √(n : ℝ) / 3 < x ∧ (x : ℝ) < √(n : ℝ)

/-- The chains of Theorem 1 with all the optional requirements imposed: `a₀ = 1`, strictly increasing,
`D(a_{i+1}) = a_i`, `a₁` prime, and for `i ≥ 2` each `a_i` a product of three distinct primes in
`(√a_{i-1}/3, √a_{i-1})` with `a_i ≡ 11 (mod 12)`. -/
def IsTheoremOneChain (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ StrictMono a ∧ (∀ i, arithDeriv (a (i + 1)) = a i) ∧ (a 1).Prime ∧
    ∀ i, 2 ≤ i → ThreePrimesNear (a (i - 1)) (a i) ∧ a i % 12 = 11

/-- The number of primes `p ≤ Y` with `p ≡ 11 (mod 12)` satisfying `good`. -/
noncomputable def countPrimes11 (good : ℕ → Prop) (Y : ℕ) : ℕ := by
  classical exact ((Finset.range (Y + 1)).filter fun p => p.Prime ∧ p % 12 = 11 ∧ good p).card

/-- Theorem 1 (page 1). There are `2^ℵ₀` chains as described (with the factor and congruence requirements),
and almost every prime `p ≡ 11 (mod 12)` (relative density one among such primes) is `a₁` of continuum many. -/
def Theorem_1 : Prop :=
  Cardinal.mk {a : ℕ → ℕ // IsTheoremOneChain a} = Cardinal.continuum ∧
    Tendsto (fun Y : ℕ => (countPrimes11
        (fun p => Cardinal.mk {a : ℕ → ℕ // IsTheoremOneChain a ∧ a 1 = p} = Cardinal.continuum) Y : ℝ) /
        (countPrimes11 (fun _ => True) Y : ℝ)) atTop (𝓝 1)

/-- `𝒜 = {n ≥ 1 : n ≡ 3, 11 (mod 12)}`. -/
def setA : Set ℕ := {n | 1 ≤ n ∧ (n % 12 = 3 ∨ n % 12 = 11)}

/-- `K(n)`: the products `m = pqr` of three distinct primes in `(√n/3, √n)` with `m ≡ 11 (mod 12)` and
`pq + pr + qr = n`. (Each such `m` is at most `n^{3/2}`, so `K(n)` is finite.) -/
noncomputable def childSet (n : ℕ) : Finset ℕ := by
  classical exact (Finset.range (n ^ 2 + 1)).filter fun m => ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    p < q ∧ q < r ∧ m = p * q * r ∧ m % 12 = 11 ∧ p * q + p * r + q * r = n ∧
    ∀ x ∈ ({p, q, r} : Finset ℕ), √(n : ℝ) / 3 < x ∧ (x : ℝ) < √(n : ℝ)

/-- The number of `n ∈ T` with `Y < n ≤ 2Y`. -/
noncomputable def countIn (T : Set ℕ) (Y : ℝ) : ℕ := by
  classical exact ((Finset.range (⌊2 * Y⌋₊ + 1)).filter fun n => n ∈ T ∧ Y < n ∧ (n : ℝ) ≤ 2 * Y).card

/-- Theorem 2 (page 2). There are `c, b > 0` and `S ⊆ 𝒜` with `#((𝒜 \ S) ∩ (Y, 2Y]) ≪ Y e^{-c√log Y}` for all
large `Y`, such that for `n ∈ S` and `m ∈ K(n)`: `m > n`, `|K(n)| ≥ b √n/(log n)^8`,
`|K(n) \ S| ≤ e^{-c√log n} |K(n)|`, and `|K(n) ∩ S| ≥ 2`. -/
def Theorem_2 : Prop :=
  ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∃ S : Set ℕ, S ⊆ setA ∧
    (∃ C₀ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → (countIn (setA \ S) Y : ℝ) ≤ C₀ * Y * exp (-c * √(log Y))) ∧
    ∀ n ∈ S, (∀ m ∈ childSet n, n < m) ∧
      b * √(n : ℝ) / (log n) ^ 8 ≤ (childSet n).card ∧
      (((childSet n).filter (· ∉ S)).card : ℝ) ≤ exp (-c * √(log n)) * (childSet n).card ∧
      2 ≤ ((childSet n).filter (· ∈ S)).card

/-- Lemma 3 (page 3), for a countable vertex set `V`, finite child sets `K(n)`, pairwise disjoint,
nonnegative weights `w`, and `E ⊆ V` of total weight at most `B` (every finite part of `E` weighs at most `B`).
`B_0 = E`, `B_{j+1} = E ∪ {n : ∑_{m ∈ K(n) ∩ B_j} w(m) ≥ 2 w(n)}`, `B_∞ = ⋃ B_j`. Conclusion: `B_∞` has
weight at most `2B`, and each `n ∉ B_∞` has `∑_{m ∈ K(n) ∩ B_∞} w(m) < 2 w(n)`. -/
def Lemma_3 : Prop :=
  ∀ (V : Type) [Countable V] (K : V → Finset V) (w : V → ℝ) (E : Set V) (B : ℝ),
    (∀ x y, x ≠ y → Disjoint (K x) (K y)) → (∀ n, 0 ≤ w n) →
    (∀ I : Finset V, (↑I : Set V) ⊆ E → ∑ n ∈ I, w n ≤ B) →
    ∀ Bs : ℕ → Set V, Bs 0 = E →
      (∀ j, Bs (j + 1) = E ∪ {n | 2 * w n ≤ ∑ m ∈ K n with m ∈ Bs j, w m}) →
      (∀ I : Finset V, (↑I : Set V) ⊆ ⋃ j, Bs j → ∑ n ∈ I, w n ≤ 2 * B) ∧
      ∀ n, n ∉ ⋃ j, Bs j → ∑ m ∈ K n with m ∈ ⋃ j, Bs j, w m < 2 * w n

/-- Admits continuum many strictly increasing infinite inverse chains: `n = b₀ < b₁ < ⋯`, `D(b_{i+1}) = b_i`. -/
def ContinuumChains (n : ℕ) : Prop :=
  Cardinal.mk {b : ℕ → ℕ // b 0 = n ∧ StrictMono b ∧ ∀ i, arithDeriv (b (i + 1)) = b i} =
    Cardinal.continuum

/-- `p` admits the continuations of Theorem 1: continuum many chains of Theorem 1 have `a₁ = p`. -/
def AdmitsContinuations (p : ℕ) : Prop :=
  Cardinal.mk {a : ℕ → ℕ // IsTheoremOneChain a ∧ a 1 = p} = Cardinal.continuum

/-- Corollary 4 (page 4). For every `h ≥ 2` there is `H` such that infinitely many strings of `h` consecutive
primes lie in intervals of length at most `H`, each prime admitting the continuations of Theorem 1. -/
def Corollary_4 : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∃ H : ℕ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    Nat.nth Nat.Prime (k + h - 1) - Nat.nth Nat.Prime k ≤ H ∧
    ∀ i < h, AdmitsContinuations (Nat.nth Nat.Prime (k + i))

/-- Corollary 5 (page 5). The set of positive integers admitting continuum many strictly increasing infinite
inverse chains has lower natural density at least `1/4`. -/
def Corollary_5 : Prop :=
  (1 / 4 : ℝ) ≤ liminf (fun X : ℕ => (((Finset.Icc 1 X).filter ContinuumChains).card : ℝ) / X) atTop

/-- `H_j(Z)`: the number of `m ≤ Z` with `D^{j+1}(m) = 1`, `D^i(m) ≠ 1` for `i ≤ j`, admitting continuum
many strictly increasing inverse chains. -/
noncomputable def countH (j : ℕ) (Z : ℝ) : ℕ := by
  classical exact ((Finset.range (⌊Z⌋₊ + 1)).filter fun m => arithDeriv^[j + 1] m = 1 ∧
    (∀ i ≤ j, arithDeriv^[i] m ≠ 1) ∧ ContinuumChains m).card

/-- Corollary 6 (page 5). With `α = 3/2`, uniformly for `j ≥ 0` with `T = Z^{α^{-j}}` sufficiently large,
`H_j(Z) ≥ Z exp(-O(α^j + (j+1) log log Z))`. Thus `H_j(Z) = Z^{1-o(1)}` whenever `α^j = o(log Z)`.

The second sentence is the second conjunct: for every choice `j = j(Z)` with `α^{j(Z)} / log Z → 0` as
`Z → ∞`, `log H_{j(Z)}(Z) / log Z → 1`, which says `H_{j(Z)}(Z) = Z^{1 - o(1)}`. -/
def Corollary_6 : Prop :=
  (∃ C T₀ : ℝ, ∀ j : ℕ, ∀ Z : ℝ, 1 < Z → T₀ ≤ Z ^ ((3 / 2 : ℝ) ^ (-(j : ℝ))) →
    Z * exp (-C * ((3 / 2 : ℝ) ^ j + (j + 1) * log (log Z))) ≤ countH j Z) ∧
  ∀ j : ℝ → ℕ, Tendsto (fun Z : ℝ => (3 / 2 : ℝ) ^ (j Z) / log Z) atTop (𝓝 0) →
    Tendsto (fun Z : ℝ => log (countH (j Z) Z) / log Z) atTop (𝓝 1)

end LeanProofs.OCP.DerivativeTree
