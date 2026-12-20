import LeanProofs.Common.Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Statements of `replica-permutation` Section 2.2 (entropy transport)

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, Proposition 2.8 (`prop:entropy-margin`,
l.856-901). Only definitions and closed `Prop`s.

Random variables are represented by their finite joint laws (`LeanProofs/Common/Entropy.lean`):

* the pair `(U, Z)` by a law `r` on `G × 𝒵`;
* a channel from `Z` producing `B = (L, B_g)` by a Markov kernel `κ : 𝒵 → (Λ × G → ℝ)`; the joint law of
  `(U, B)` is `(u, b) ↦ ∑_z r(u,z) κ(z)(b)` (`jointUB`);
* "conditionally i.i.d. copies `U_1, …, U_n` of `U` given `B`": given `B = b`, the sum `∑ U_l` has the `n`-th
  convolution power of the conditional law of `U` given `B = b` (`condLawU`, `lawConvPow`);
* noisy scores `h_R(X | L) = H(X + R | L) − H(R)` with `R` independent of everything (l.800-802).

Reading choices (notes `RP-MAP-2-6.md`, section 5): entropies in nats (the proposition says it holds in bits or in
nats alike; `J√ε ≥ ln(3C_0/η)` uses the natural logarithm in both); the label alphabet `Λ` is fixed once and used
both for the channels of the hypothesis and for the output `(L, Y)` of the conclusion (the text writes `L` in
both places); the conditional law of `U` given a value `b` of probability zero is the zero function (such `b`
carry zero weight in every formula). The consequences (i), (ii) are not stated.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

section Laws

variable {G Λ 𝒵 : Type*} [AddCommGroup G] [Fintype G] [Fintype Λ] [Fintype 𝒵]

/-- `κ` is a Markov kernel from `𝒵` to `Λ × G`. -/
def IsChannel (κ : 𝒵 → Λ × G → ℝ) : Prop := ∀ z, IsLaw (κ z)

/-- The joint law of `(U, B)` where `B` is produced from `Z` by the channel `κ`. -/
noncomputable def jointUB (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) : G × (Λ × G) → ℝ :=
  fun x => ∑ z, r (x.1, z) * κ z x.2

/-- The law of `B`. -/
noncomputable def lawB (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) : Λ × G → ℝ := sndLaw (jointUB r κ)

/-- The conditional law of `U` given `B = b` (zero if `P(B = b) = 0`). -/
noncomputable def condLawU (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) (b : Λ × G) : G → ℝ :=
  fun u => jointUB r κ (u, b) / lawB r κ b

open Classical in
/-- The `n`-th convolution power of a law on `G` (`n = 0`: the point mass at `0`). -/
noncomputable def lawConvPow (p : G → ℝ) : ℕ → G → ℝ
  | 0 => pointLaw 0
  | n + 1 => lawConv (lawConvPow p n) p

/-- `h_R(∑_{l ≤ n} U_l | B)` for conditionally i.i.d. copies of `U` given `B`:
`H(B, ∑ U_l + R) − H(B) − H(R)`. -/
noncomputable def iidSumScore (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) (R : G → ℝ) (n : ℕ) : ℝ :=
  entropy (fun x : (Λ × G) × G => lawB r κ x.1 * lawConv (lawConvPow (condLawU r κ x.1) n) R x.2) -
    entropy (lawB r κ) - entropy R

/-- `I(U; B)`. -/
noncomputable def infoUB (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) : ℝ := mutualInfo (jointUB r κ)

/-- For an output `(L, Y)` of the channel `κ` and an independent noise `R`, the law of `(L, Y + R)`. -/
noncomputable def lawLYR (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) (R : G → ℝ) : Λ × G → ℝ :=
  fun x => ∑ y, lawB r κ (x.1, y) * R (x.2 - y)

/-- The law of `(L, Y + U + R)`. -/
noncomputable def lawLYUR (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) (R : G → ℝ) : Λ × G → ℝ :=
  fun x => ∑ u, ∑ y, jointUB r κ (u, (x.1, y)) * R (x.2 - y - u)

/-- The law of `L`. -/
noncomputable def lawL (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) : Λ → ℝ := fstLaw (lawB r κ)

/-- `h_R(Y | L) = H(L, Y + R) − H(L) − H(R)`. -/
noncomputable def scoreYgivenL (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) (R : G → ℝ) : ℝ :=
  entropy (lawLYR r κ R) - entropy (lawL r κ) - entropy R

/-- `h_R(Y + U | L) = H(L, Y + U + R) − H(L) − H(R)`. -/
noncomputable def scoreYUgivenL (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) (R : G → ℝ) : ℝ :=
  entropy (lawLYUR r κ R) - entropy (lawL r κ) - entropy R

/-- `I(U; L, Y + R)`. -/
noncomputable def infoU_LYR (r : G × 𝒵 → ℝ) (κ : 𝒵 → Λ × G → ℝ) (R : G → ℝ) : ℝ :=
  mutualInfo (fun x : G × (Λ × G) => ∑ y, jointUB r κ (x.1, (x.2.1, y)) * R (x.2.2 - y))

end Laws

/-- Proposition 2.8 (`prop:entropy-margin`, l.856-878), in nats, main assertion (sec2-margin-bound). For real
`C > 2`, `1 < λ < C/2`, `C_0 ≥ 1` there are `K ≥ 1` and `ε_0 ∈ (0, 1/4)` such that: for every finite abelian
group `G`, finite label alphabet `Λ` and finite record alphabet `𝒵`, all `H_0, D_* ≥ 1`, `A ≤ C_0 H_0`,
`0 < η ≤ 1`, `0 < ε ≤ ε_0`, integers `J ≥ 1` with `J√ε ≥ ln(3C_0/η)`, every joint law `r` of `(U, Z)` and all
noises `R_0, …, R_{J+1}, R_*` with `h_{R_{v+1}}(R_v) ≤ H_0 ε` and `h_{R_*}(R_v) ≤ H_0 ε` (`v ≤ J`): if for every
channel `B` and every dyadic `n ≤ D_*(K/η)^K`, `(1/n) h_{R_*}(∑_{l ≤ n} U_l | B) ≥ A − C I(U;B)` (eq.
(sec2-iid-lb)), then for every channel output `(L, Y)` with `h_{R_0}(Y | L) ≤ H_0 D_*`,
`λ [h_{R_0}(Y + U | L) − h_{R_0}(Y | L)] ≥ A − C I(U; L, Y + R_0) − η H_0`. -/
def Proposition_2_8 : Prop :=
  ∀ C lam C₀ : ℝ, 2 < C → 1 < lam → lam < C / 2 → 1 ≤ C₀ →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 4 ∧
      ∀ (G Λ 𝒵 : Type) [AddCommGroup G] [Fintype G] [Fintype Λ] [Fintype 𝒵],
      ∀ (H₀ Dstar A η ε : ℝ) (J : ℕ), 1 ≤ H₀ → 1 ≤ Dstar → A ≤ C₀ * H₀ → 0 < η → η ≤ 1 → 0 < ε →
        ε ≤ ε₀ → 1 ≤ J → Real.log (3 * C₀ / η) ≤ J * Real.sqrt ε →
      ∀ (r : G × 𝒵 → ℝ), IsLaw r →
      ∀ (R : ℕ → G → ℝ) (Rstar : G → ℝ), (∀ v, v ≤ J + 1 → IsLaw (R v)) → IsLaw Rstar →
        (∀ v, v ≤ J → noiseScore (R (v + 1)) (R v) ≤ H₀ * ε) →
        (∀ v, v ≤ J → noiseScore Rstar (R v) ≤ H₀ * ε) →
        (∀ κ : 𝒵 → Λ × G → ℝ, IsChannel κ → ∀ j : ℕ, (2 : ℝ) ^ j ≤ Dstar * (K / η) ^ K →
          A - C * infoUB r κ ≤ iidSumScore r κ Rstar (2 ^ j) / 2 ^ j) →
        ∀ κ' : 𝒵 → Λ × G → ℝ, IsChannel κ' → scoreYgivenL r κ' (R 0) ≤ H₀ * Dstar →
          A - C * infoU_LYR r κ' (R 0) - η * H₀ ≤
            lam * (scoreYUgivenL r κ' (R 0) - scoreYgivenL r κ' (R 0))

end LeanProofs.E142.ReplicaPermutation
