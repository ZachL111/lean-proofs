import LeanProofs.Common.Weird

/-!
# Statements: Carries and prime-power extensions of odd weird candidates (Erdős 470(i))

Paper: open-conjectures-public commit ba5d7c6, `problems/erdos470-i/carries/main.tex`.
`σ` is `ArithmeticFunction.sigma 1`, `𝒫(n)` is `LeanProofs.subsetSums n`, `𝒜(n)` is
`LeanProofs.divisorSubsetSums n`, `E = σ(c) - 2c` is `LeanProofs.excess`, weird is `Nat.Weird`
(the paper's definition `σ(n) > 2n ∧ n ∉ 𝒫(n)` agrees by `LeanProofs.weird_iff`).
-/

namespace LeanProofs.OCP.Erdos470ICarries

open ArithmeticFunction

/-- Theorem 1 (page 1). Let `c ≥ 1`, let `q` be prime with `q ∤ c`, and set `S = σ(c)`,
`B = ⌊(S - 1)/(q - 1)⌋`, `N_a = c q^a`. For every `a ≥ B`, `N_a` is weird iff `N_B` is weird. A
representation `N_a ∈ 𝒫(N_a)` at any exponent implies `N_B ∈ 𝒫(N_B)`. Abundance at any exponent implies
`σ(N_B) ≥ 2 N_B`. -/
def Theorem_1 : Prop :=
  ∀ c q : ℕ, 1 ≤ c → q.Prime → ¬ q ∣ c →
    let B := (sigma 1 c - 1) / (q - 1)
    (∀ a : ℕ, B ≤ a → ((c * q ^ a).Weird ↔ (c * q ^ B).Weird)) ∧
    (∀ a : ℕ, c * q ^ a ∈ subsetSums (c * q ^ a) → c * q ^ B ∈ subsetSums (c * q ^ B)) ∧
    (∀ a : ℕ, 2 * (c * q ^ a) < sigma 1 (c * q ^ a) → 2 * (c * q ^ B) ≤ sigma 1 (c * q ^ B))

/-- Theorem 3 (page 3). Suppose `c` is odd and weird, `q` is prime, `q ∤ c`, `3q > σ(c)` and `a ≥ 1`.
Put `A = 𝒜(c)`, `E = σ(c) - 2c`, `N_a = c q^a`.
(1) If `15 ∣ c` and `E ∈ {7, 11}`, or `21 ∣ c` and `E = 15`, then `N_a` is weird iff `q ∉ A` and `2q ∉ A`.
(2) If `7 ∣ c` and `E = 5`, then `N_1` is weird iff `2q ∉ A`, and for `a ≥ 2`, `N_a` is weird iff `2q ∉ A`
and (`q ∉ A` or `2q - 1 ∉ A`). -/
def Theorem_3 : Prop :=
  ∀ c q : ℕ, Odd c → c.Weird → q.Prime → ¬ q ∣ c → sigma 1 c < 3 * q →
    (((15 ∣ c ∧ (excess c = 7 ∨ excess c = 11)) ∨ (21 ∣ c ∧ excess c = 15)) →
      ∀ a : ℕ, 1 ≤ a →
        ((c * q ^ a).Weird ↔ q ∉ divisorSubsetSums c ∧ 2 * q ∉ divisorSubsetSums c)) ∧
    (7 ∣ c → excess c = 5 →
      ((c * q).Weird ↔ 2 * q ∉ divisorSubsetSums c) ∧
      ∀ a : ℕ, 2 ≤ a → ((c * q ^ a).Weird ↔ 2 * q ∉ divisorSubsetSums c ∧
        (q ∉ divisorSubsetSums c ∨ 2 * q - 1 ∉ divisorSubsetSums c)))

end LeanProofs.OCP.Erdos470ICarries
