import LeanProofs.Common.OddWeird.Basic

/-!
# Statements: Odd weird multiples of 315, 1155 and 1365 (Erdős 470(i))

Paper: open-conjectures-public commit ba5d7c6, `problems/erdos470-i/structure/main.tex`.

Notation of the paper: `σ` is `ArithmeticFunction.sigma 1`; `s(n) = σ(n) - n` is `OddWeird.properSum n`;
`u(n) = n - s(n)`; `𝒫(n)` (subset sums of distinct proper divisors, with `0`) is `LeanProofs.subsetSums n`, as
a finite set `OddWeird.ppSums n`; "`m` has the interval at `B`", `[B, s(m) - B] ⊆ 𝒫(m)`, is
`OddWeird.HasIntervalAt B m`; `G(m)`, the largest difference between consecutive members of `𝒫(m)`, is
`OddWeird.gapP m`; `ω` is `ArithmeticFunction.cardDistinctFactors`; weird is Mathlib's `Nat.Weird`
(abundant and `n ∉ 𝒫(n)`, as in the paper).
-/

namespace LeanProofs.OCP.Erdos470IStructure

open ArithmeticFunction LeanProofs.OddWeird

/-- **Theorem 1** (main.tex line 81). If an odd weird number `N` is divisible by `315`, `1155` or `1365`, then
`ω(N) ≥ 9`. If `1365 ∣ N` and the exponent of `13` in `N` is odd, then `ω(N) ≥ 25`. -/
def Theorem_1 : Prop :=
  (∀ N : ℕ, Odd N → N.Weird → (315 ∣ N ∨ 1155 ∣ N ∨ 1365 ∣ N) → 9 ≤ cardDistinctFactors N) ∧
  (∀ N : ℕ, Odd N → N.Weird → 1365 ∣ N → Odd (N.factorization 13) → 25 ≤ cardDistinctFactors N)

/-- **Lemma 2** (main.tex line 110). Suppose `m ≥ 315` is odd with least prime `3`, `0.96 m ≤ s(m) < m`, and
the interval at `3` holds. For any prime `p ∤ m` with `5 ≤ p ≤ s(m) - 5` the interval at `3` holds for `m p^a`
for every `a ≥ 1`. -/
def Lemma_2 : Prop :=
  ∀ m : ℕ, 315 ≤ m → Odd m → m.minFac = 3 → 96 * m ≤ 100 * properSum m → properSum m < m →
    HasIntervalAt 3 m → ∀ p : ℕ, p.Prime → ¬ p ∣ m → 5 ≤ p → p + 5 ≤ properSum m →
      ∀ a : ℕ, 1 ≤ a → HasIntervalAt 3 (m * p ^ a)

/-- The two cases of Section 2 (table after "We have therefore reduced to the following cases"): the base `h`,
the bound `p₀` for the first new prime, and the number `k` of new primes allowed. -/
def Cases : List (ℕ × ℕ × ℕ) := [(315, 311, 5), (1155, 1151, 4)]

/-- A pair `p < q` is eligible for the base `h` with `k` new primes allowed (proof of Lemma 3):
`(R/(R+1)) (p/(p-1)) ∏_{i=0}^{k-2} (q+2i)/(q+2i-1) > 1`, where `R = (h-3)/3`. -/
def Eligible (h k p q : ℕ) : Prop :=
  ((h - 3) / 3 : ℚ) / ((h - 3) / 3 + 1) * ((p : ℚ) / (p - 1)) *
    (∏ i ∈ Finset.range (k - 1), ((q : ℚ) + 2 * i) / ((q : ℚ) + 2 * i - 1)) > 1

/-- **Lemma 3** (main.tex line 265). For every eligible pair `p, q` in the two cases above (`p₀ ≤ p < q`, both
prime), `m = h p^a q^b` has the interval at `B = 48 h` and `G(m) ≤ 6` for all `a, b ≥ 1`. -/
def Lemma_3 : Prop :=
  ∀ h p₀ k : ℕ, (h, p₀, k) ∈ Cases → ∀ p q : ℕ, p.Prime → q.Prime → p₀ ≤ p → p < q → Eligible h k p q →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → HasIntervalAt (48 * h) (h * p ^ a * q ^ b) ∧ gapP (h * p ^ a * q ^ b) ≤ 6

end LeanProofs.OCP.Erdos470IStructure
