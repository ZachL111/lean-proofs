import LeanProofs.Common.APFree
import LeanProofs.Common.TowerCount
import LeanProofs.E142.SignedTower.Witness
import Mathlib.Analysis.SpecialFunctions.Pow.Real


namespace LeanProofs.E142.SignedTower

open MeasureTheory

/-- `λ = 580517/10⁶`. -/
noncomputable def lam : ℝ := 580517 / 10 ^ 6

/-- Theorem 1 (Section 1). "Put `λ = 580517/10⁶`. For every fixed `C > √(8 log(1/λ))` and all sufficiently large
`N`, `r_3(N) ≥ N exp(-C √(log N))`. In particular one may take `C = 2.085831`." The abstract adds that the
coefficient "is strictly below `2.08583067`", that is `√(8 log(1/λ)) < 2.08583067` (checked in Section 6). -/
def Theorem_1 : Prop :=
  (∀ C : ℝ, Real.sqrt (8 * Real.log (1 / lam)) < C → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (r 3 N : ℝ)) ∧
  (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) * Real.exp (-(2.085831 : ℝ) * Real.sqrt (Real.log N)) ≤ (r 3 N : ℝ)) ∧
  Real.sqrt (8 * Real.log (1 / lam)) < 2.08583067

/-- Lemma 2 (Section 3). Three states `(z_j, σ_j)` at the same depth `d ≥ 1` with
`∑ U_j = 0`, `∑ σ_j ℓ ≥ 0`, `∑ (s_j + σ_j ℓ) ≤ 0` (7): three points of the corresponding sets cannot add to
`τ` on the torus. -/
def Lemma_2 : Prop :=
  ∀ d : ℕ, ∀ z : Fin 3 → ℝ, ∀ σ : Fin 3 → Flag, (∀ j, z j ∈ I) →
    ∑ j, Uv (z j) (σ j) = 0 → 0 ≤ ∑ j, (σ j).val * ell → ∑ j, (sv (z j) (σ j) + (σ j).val * ell) ≤ 0 →
    ∀ X : Fin 3 → Torus (d + 1), (∀ j, X j ∈ S (d + 1) (z j) (σ j)) → X 0 + X 1 + X 2 ≠ tau (d + 1)

/-- Corollary 3 (Section 3). At depth `d ≥ 2`, a torus progression `X₁ + X₃ = 2X₂` with `X_j ∈ S_d(z_j, σ_j)`,
states all active or all inactive, `U₁ + U₃ = 2U₂`: it is impossible to have both `Y₁ + Y₃ - 2Y₂ = -1` and the
branch order direct, reflected, direct (8). (Points are indexed `0, 1, 2`.) -/
def Corollary_3 : Prop :=
  ∀ d : ℕ, ∀ z : Fin 3 → ℝ, ∀ σ : Fin 3 → Flag, (∀ j, z j ∈ I) →
    ∀ X : Fin 3 → Torus (d + 2), (∀ j, X j ∈ S (d + 2) (z j) (σ j)) → X 0 + X 2 = X 1 + X 1 →
    ((active (z 0) (σ 0) ↔ active (z 1) (σ 1)) ∧ (active (z 1) (σ 1) ↔ active (z 2) (σ 2))) →
    Uv (z 0) (σ 0) + Uv (z 2) (σ 2) = 2 * Uv (z 1) (σ 1) →
    ¬ (rep (X 0 0) + rep (X 2 0) - 2 * rep (X 1 0) = -1 ∧
        direct (z 0) (σ 0) (rep (X 0 0) - (σ 0).val * ell) ∧
        ¬ direct (z 1) (σ 1) (rep (X 1 0) - (σ 1).val * ell) ∧
        direct (z 2) (σ 2) (rep (X 2 0) - (σ 2).val * ell))

/-- Lemma 4 (Section 4). Fix `d ≥ 1`, `K = 2^d`. There are compact `S ⊆ S_d = S_d(0, 0)` with measure arbitrarily
close to that of `S_d`, with a bounded measurable `F` and a constant `c > 0` such that (9)
`F(X₁) + F(X₃) - 2F(X₂) ≥ c ∑_j ‖K(X_{1,j} - X_{3,j})‖²` for all `X₁, X₂, X₃ ∈ S` with `X₁ + X₃ = 2X₂`. -/
def Lemma_4 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ η : ℝ, 0 < η → ∃ Sc : Set (Torus d), IsCompact Sc ∧ Sc ⊆ S d 0 .zero ∧
    (volume (S d 0 .zero)).toReal - η ≤ (volume Sc).toReal ∧
    ∃ F : Torus d → ℝ, Measurable F ∧ (∃ M : ℝ, ∀ x, |F x| ≤ M) ∧
      ∃ c : ℝ, 0 < c ∧ LeanProofs.HeightIneq Sc F c (2 ^ d)

/-- Lemma 5 (Section 5). The continuous positive pair `f` prescribed by `witness.txt` (linear interpolation)
satisfies `T f ≥ λ f` on `I` (12). -/
def Lemma_5 : Prop :=
  (∀ i : Fin 2, ContinuousOn (fW i) I ∧ ∀ z ∈ I, 0 < fW i z) ∧
  ∀ i : Fin 2, ∀ z ∈ I, lam * fW i z ≤ T fW i z

end LeanProofs.E142.SignedTower
