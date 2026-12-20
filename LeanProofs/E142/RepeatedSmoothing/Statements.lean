import LeanProofs.Common.APFree
import LeanProofs.Common.BohrAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Basic


open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- Theorem 1 (thm:main, page 1). For every `0 < ε < 1/4` there are `c_ε > 0` and `N_ε` such that
`r_3(N) ≤ N exp(-c_ε (log N)^{1/4-ε})` for every integer `N ≥ N_ε`. -/
def Theorem_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (LeanProofs.r 3 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4 - ε))

/-- Lemma 2 (lem:local, local spectrum, page 3). `V` regular of rank `d` and radius `r`, `q` a density
supported on `V_{1+1/(200d)}` with `q(x)/M ≤ e^m/|V|`, `m ≥ 1`; `0 < δ, ν ≤ 1`; `R_sp = δ^{-2} m`. Then there
is a regular `C` of rank at most `d + O(R_sp)` and radius between `c_sp r ν/(d^2 R_sp)` and `r` with
`|1 - χ(x)| ≤ ν` for `x ∈ C` and `|q̂(χ)| ≥ δ`. The constants `c_sp > 0` and `K` (the `O`) are absolute. -/
def Lemma_2 : Prop :=
  ∃ csp : ℝ, 0 < csp ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), IsBohrPresentation Γ ρ → IsRegular Γ ρ →
    ∀ (q : G → ℝ) (m : ℝ), IsDensity q → 1 ≤ m →
      (∀ x, q x ≠ 0 → x ∈ bohr Γ ((1 + 1 / (200 * (Γ.card : ℝ))) * ρ)) →
      (∀ x, q x / (Fintype.card G : ℝ) ≤ Real.exp m / ((bohr Γ ρ).card : ℝ)) →
    ∀ δ ν : ℝ, 0 < δ → δ ≤ 1 → 0 < ν → ν ≤ 1 →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * (δ⁻¹ ^ 2 * m) ∧
      csp * ρ * ν / ((Γ.card : ℝ) ^ 2 * (δ⁻¹ ^ 2 * m)) ≤ ρ' ∧ ρ' ≤ ρ ∧
      ∀ x ∈ bohr Γ' ρ', ∀ χ : AddChar G ℂ, δ ≤ ‖ft q χ‖ → ‖1 - χ x‖ ≤ ν

/-- Lemma 4 (lem:high, high energy, page 5). Fix `0 < κ, η, τ < 1/4` and `C₁ ≥ 1`. For sufficiently large
`L`: `f` a subdensity with `βf ≤ e^a`, `0 < β ≤ 1`, `a ≤ C₁ L`; `q` satisfies (5) at a regular host `V` with
`ι ≤ L/2` and point cost `L² ≤ m ≤ L⁶`; `v = log(β‖f*q‖₂²) ≥ κa` and `v ≥ v_high(κ,η,τ,C₁)`. Then there is a
regular `C` of radius at most `r(V)` with `β‖f*μ_C‖₂² ≥ exp((1-η)v)`, `rk(C) ≤ d + O(m a^{1+τ} L^τ)`,
`log(r(V)/r(C)) ≪ log L log(2dL)`; constants may depend on the four fixed parameters. -/
def Lemma_4 : Prop :=
  ∀ κ η τ C₁ : ℝ, 0 < κ → κ < 1 / 4 → 0 < η → η < 1 / 4 → 0 < τ → τ < 1 / 4 → 1 ≤ C₁ →
  ∃ vhigh L₀ K K' : ℝ, 0 < K ∧ 0 < K' ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (β a : ℝ) (f : G → ℝ), 0 < β → β ≤ 1 → IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → a ≤ C₁ * L →
    ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), IsBohrPresentation Γ ρ → IsRegular Γ ρ →
    ∀ (q : G → ℝ) (m : ℝ) (ι : ℕ), IsDensity q → HasPointCost q Γ ρ L m ι → (ι : ℝ) ≤ L / 2 →
      L ^ 2 ≤ m → m ≤ L ^ 6 →
      κ * a ≤ Real.log (β * l2sq (conv f q)) → vhigh ≤ Real.log (β * l2sq (conv f q)) →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧ ρ' ≤ ρ ∧
      Real.exp ((1 - η) * Real.log (β * l2sq (conv f q))) ≤ β * l2sq (conv f (mu (bohr Γ' ρ'))) ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * (m * a ^ (1 + τ) * L ^ τ) ∧
      Real.log (ρ / ρ') ≤ K' * (Real.log L * Real.log (2 * (Γ.card : ℝ) * L))

/-- Lemma 5 (lem:bounded, page 8). Fix `B₀ > 1`, `0 < η₀ < 1/100`. `f` a density, `βf ≤ e^a`, `0 < a ≤ L`,
`q, V` as in (5) (so `V` is a regular host, `m ≥ 1`, and the index satisfies `ι ≤ L` as in all uses),
`m ≤ L⁶`; `g = f*q`, `Q = β‖g‖₂² ≥ 1`. If `𝔼 g (βg) 1_{βg ≥ e^{B₀}} < η₀ Q` then there is a regular `C` of
rank at most `d + O_{B₀,η₀}(m(1+a))` and radius between `r(V)/(2dL)^{O_{B₀,η₀}(1)}` and `r(V)` with
`β‖f*μ_C*q‖₂² ≥ (1-2η₀)² Q`. The scale satisfies `0 < β ≤ 1` (Section 2 of the paper). -/
def Lemma_5 : Prop :=
  ∀ B₀ η₀ : ℝ, 1 < B₀ → 0 < η₀ → η₀ < 1 / 100 →
  ∃ K K' : ℝ, 0 < K ∧ 0 < K' ∧ ∀ L : ℝ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (β a : ℝ) (f : G → ℝ), 0 < β → β ≤ 1 → IsDensity f → (∀ x, β * f x ≤ Real.exp a) → 0 < a → a ≤ L →
    ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), IsBohrPresentation Γ ρ → IsRegular Γ ρ →
    ∀ (q : G → ℝ) (m : ℝ) (ι : ℕ), IsDensity q → HasPointCost q Γ ρ L m ι → 1 ≤ m → (ι : ℝ) ≤ L →
      m ≤ L ^ 6 →
      1 ≤ β * l2sq (conv f q) →
      (𝔼 x, conv f q x * (β * conv f q x) *
          (if Real.exp B₀ ≤ β * conv f q x then (1 : ℝ) else 0)) < η₀ * (β * l2sq (conv f q)) →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * (m * (1 + a)) ∧
      ρ / (2 * (Γ.card : ℝ) * L) ^ K' ≤ ρ' ∧ ρ' ≤ ρ ∧
      (1 - 2 * η₀) ^ 2 * (β * l2sq (conv f q)) ≤ β * l2sq (conv (conv f (mu (bohr Γ' ρ'))) q)

/-- Proposition 6 (prop:increment, page 9). Fix `0 < τ < 1/10` and `C₀ ≥ 1`. Let `L` be sufficiently large,
`f₀, q₀` densities, `V` a regular rank `d` Bohr set, `0 < β ≤ 1`. Suppose `q₀` satisfies (5) at `V` with
`ι = 0`, `m = C₀ L²`, and `βf₀ ≤ e^L`, `β‖f₀*q₀‖₂² ≥ 1 + 2⁻⁷`. Then there are a regular `C` of radius at
most `r(V)` and a number `R ≥ 2⁻¹⁰` with `log(β‖f₀*μ_C‖_∞) ≥ R`, `rk(C) ≤ d + O_{τ,C₀}(R L^{2+4τ})`,
`log(r(V)/r(C)) ≪_{τ,C₀} log L log(2dL)`. -/
def Proposition_6 : Prop :=
  ∀ τ C₀ : ℝ, 0 < τ → τ < 1 / 10 → 1 ≤ C₀ →
  ∃ L₀ K K' : ℝ, 0 < K ∧ 0 < K' ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (f₀ q₀ : G → ℝ) (Γ : Finset (AddChar G ℂ)) (ρ β : ℝ),
      IsDensity f₀ → IsDensity q₀ → IsBohrPresentation Γ ρ → IsRegular Γ ρ → 0 < β → β ≤ 1 →
      HasPointCost q₀ Γ ρ L (C₀ * L ^ 2) 0 →
      (∀ x, β * f₀ x ≤ Real.exp L) →
      1 + (2 : ℝ)⁻¹ ^ 7 ≤ β * l2sq (conv f₀ q₀) →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' R : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧ ρ' ≤ ρ ∧
      (2 : ℝ)⁻¹ ^ 10 ≤ R ∧
      R ≤ Real.log (β * supNorm (conv f₀ (mu (bohr Γ' ρ')))) ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * (R * L ^ (2 + 4 * τ)) ∧
      Real.log (ρ / ρ') ≤ K' * (Real.log L * Real.log (2 * (Γ.card : ℝ) * L))

end LeanProofs.E142.RepeatedSmoothing
