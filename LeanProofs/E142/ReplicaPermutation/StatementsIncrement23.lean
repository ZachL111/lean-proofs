import LeanProofs.Common.WeightedSiftDefs


open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.WSift

/-- Lemma 2.3 (`lem:weighted-sift`, weighted sift via consecutive moments, page 7, lines 405-458). In the setting
(sec2-sift-state)-(sec2-moments) with `0 ≤ j ≤ U`: for every integer `p ≥ 1` there are probability densities `X`,
`Y` supported on `V_*`, `V_+`, with point costs `m_X = log 4 + A_p + p(a - ℓ)` relative to `V_*` (support index
`0`) and `m_Y = log 4 + A_p + p(u - ℓ)` relative to `V` (support index `j + 1`), such that
`β 𝔼 (f*Y)(h*X) ≥ (1/4) exp(ℓ - Δ_p)`. A point cost is `≥ 1` by definition (line 386); the proof (line 440) says
both costs are at least `log 4`; both are part of the conclusion. -/
def Lemma_2_3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ (U : ℝ), 10 ≤ U →
  ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
  ∀ (q : G → ℝ) (m : ℝ) (j : ℕ), IsDensity q → HasPointCost q Γ r U m j → 1 ≤ m → (j : ℝ) ≤ U →
  ∀ (β a u ℓ : ℝ) (f h : G → ℝ), 0 < β → β ≤ 1 → IsSubdensity f → IsSubdensity h →
    (∀ x, β * f x ≤ Real.exp a) → (∀ x, β * h x ≤ Real.exp u) →
    Real.exp ℓ ≤ β * 𝔼 x, conv f q x * h x →
  ∀ s : ℝ, omega Γ.card U / 2 ≤ s → s ≤ omega Γ.card U → IsRegular Γ (s * r) →
  ∀ p : ℕ, 1 ≤ p →
    ∃ X Y : G → ℝ, IsDensity X ∧ IsDensity Y ∧
      HasPointCost X Γ (s * r) U
        (Real.log 4 + siftA (siftWeight Γ r U j s) (siftJ β f h) ℓ p + p * (a - ℓ)) 0 ∧
      HasPointCost Y Γ r U
        (Real.log 4 + siftA (siftWeight Γ r U j s) (siftJ β f h) ℓ p + p * (u - ℓ)) (j + 1) ∧
      Real.log 4 ≤ Real.log 4 + siftA (siftWeight Γ r U j s) (siftJ β f h) ℓ p + p * (a - ℓ) ∧
      Real.log 4 ≤ Real.log 4 + siftA (siftWeight Γ r U j s) (siftJ β f h) ℓ p + p * (u - ℓ) ∧
      1 ≤ Real.log 4 + siftA (siftWeight Γ r U j s) (siftJ β f h) ℓ p + p * (a - ℓ) ∧
      1 ≤ Real.log 4 + siftA (siftWeight Γ r U j s) (siftJ β f h) ℓ p + p * (u - ℓ) ∧
      Real.exp (ℓ - siftDelta (siftWeight Γ r U j s) (siftJ β f h) ℓ p) / 4 ≤
        β * 𝔼 x, conv f Y x * conv h X x

/-- The main assertion of Lemma 2.4 (`lem:high-moment-transfer`, high-energy smoothing at arbitrarily small powers,
page 8, lines 465-477), eq. (sec2-high-energy). Fix `0 < κ, η, τ < 1/4`, `C_1 ≥ 1`, `0 < B < 1`. There are
`v_high` and `C` (depending on `κ, η, τ, C_1, B`) and a threshold `U₀` such that for `U ≥ U₀`: if `f` is a
subdensity with `βf ≤ e^a`, `0 < β ≤ 1`, `a ≤ C_1 U`, and `q` satisfies (sec2-sift-state) at a regular chordal
Bohr set `V = V(Γ, r)` of rank `d ≥ 1` with support index `j ≤ U/2` and point cost `U ≤ m ≤ U^6`, and
`v = log(β‖f*q‖_2^2) ≥ κ a`, `v ≥ v_high`, then there is a regular chordal Bohr set `C` of radius `r(C) ≤ r(V)`
with frequency set `Γ ∪ Γ_new` such that `β‖f*μ_C‖_2^2 ≥ exp((1-η)v)`, `|Γ_new| ≤ C m a^B U^τ`,
`log(r(V)/r(C)) ≤ C log U log(2dU)`. -/
def Lemma_2_4_main : Prop :=
  ∀ κ η τ C₁ B : ℝ, 0 < κ → κ < 1 / 4 → 0 < η → η < 1 / 4 → 0 < τ → τ < 1 / 4 → 1 ≤ C₁ →
    0 < B → B < 1 →
  ∃ vHigh Cst U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U →
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ (β a : ℝ) (f : G → ℝ), IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → 0 < β → β ≤ 1 → a ≤ C₁ * U →
  ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
  ∀ (q : G → ℝ) (m : ℝ) (j : ℕ), IsDensity q → HasPointCost q Γ r U m j → 1 ≤ m →
    (j : ℝ) ≤ U / 2 → U ≤ m → m ≤ U ^ 6 →
    κ * a ≤ Real.log (β * l2sq (conv f q)) → vHigh ≤ Real.log (β * l2sq (conv f q)) →
  ∃ (Γnew : Finset (AddChar G ℂ)) (r' : ℝ),
    IsBohrPresentation (Γ ∪ Γnew) r' ∧ IsRegular (Γ ∪ Γnew) r' ∧ r' ≤ r ∧
    Real.exp ((1 - η) * Real.log (β * l2sq (conv f q))) ≤
      β * l2sq (conv f (mu (bohr (Γ ∪ Γnew) r'))) ∧
    (Γnew.card : ℝ) ≤ Cst * m * a ^ B * U ^ τ ∧
    Real.log (r / r') ≤ Cst * Real.log U * Real.log (2 * (Γ.card : ℝ) * U)

/-- The final assertion of Lemma 2.4 (line 477): "In particular, taking `B = τ/2` and ambient exponent
`τ/2` (using `a ≤ C_1 U`), the added rank satisfies `|Γ_new| ≤ C'(κ, η, τ, C_1) m U^τ`." Same hypotheses as
`Lemma_2_4_main` without `B`, with constants depending on `κ, η, τ, C_1`. Theorem 2.6 uses this form. -/
def Lemma_2_4_final : Prop :=
  ∀ κ η τ C₁ : ℝ, 0 < κ → κ < 1 / 4 → 0 < η → η < 1 / 4 → 0 < τ → τ < 1 / 4 → 1 ≤ C₁ →
  ∃ vHigh Cst U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U →
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ (β a : ℝ) (f : G → ℝ), IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → 0 < β → β ≤ 1 → a ≤ C₁ * U →
  ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
  ∀ (q : G → ℝ) (m : ℝ) (j : ℕ), IsDensity q → HasPointCost q Γ r U m j → 1 ≤ m →
    (j : ℝ) ≤ U / 2 → U ≤ m → m ≤ U ^ 6 →
    κ * a ≤ Real.log (β * l2sq (conv f q)) → vHigh ≤ Real.log (β * l2sq (conv f q)) →
  ∃ (Γnew : Finset (AddChar G ℂ)) (r' : ℝ),
    IsBohrPresentation (Γ ∪ Γnew) r' ∧ IsRegular (Γ ∪ Γnew) r' ∧ r' ≤ r ∧
    Real.exp ((1 - η) * Real.log (β * l2sq (conv f q))) ≤
      β * l2sq (conv f (mu (bohr (Γ ∪ Γnew) r'))) ∧
    (Γnew.card : ℝ) ≤ Cst * m * U ^ τ ∧
    Real.log (r / r') ≤ Cst * Real.log U * Real.log (2 * (Γ.card : ℝ) * U)

/-- Lemma 2.4 (`lem:high-moment-transfer`, page 8, lines 465-477): the main assertion and the final assertion. -/
def Lemma_2_4 : Prop := Lemma_2_4_main ∧ Lemma_2_4_final

/-- Theorem 2.6 (`thm:high-power-increment`, high-power localized second-moment density increment, page 16,
lines 710-725). Fix `0 < τ < 1/10`, `0 < ξ < 1/100`. There are `c(τ, ξ) > 0`, `C(τ, ξ) > 0` and a threshold
`U₀(τ, ξ)` such that for `U ≥ U₀`: `G` of odd order, `V = V(Γ, r)` a regular chordal Bohr set of rank `d ≥ 1` and
radius `r ∈ (0, 1]`, `0 < β ≤ 1`, `f_0` a subdensity with `βf_0 ≤ e^U`, `q_0` a probability density supported on
`V` with `q_0(x)/|G| ≤ e^{m_0}/|V|`, `U ≤ m_0 ≤ U^3`, and `v_0 = log(β‖f_0*q_0‖_2^2) ≥ log(1 + ξ)`. Then there are a
regular chordal Bohr set `C` of radius `r(C) ≤ r(V)` and `R > 0` with (i) `log(β‖f_0*μ_C‖_∞) ≥ R`,
`R ≥ (1/4) log(1+ξ)`, `R ≥ c v_0 U^{-τ}`; (ii) `C` uses the axes `Γ` of `V` and `r_*` further characters,
`r_* ≤ C R m_0 U^{4τ}/(1 + v_0)`; (iii) `log(r(V)/r(C)) ≤ C log U log(2dU)`. -/
def Theorem_2_6 : Prop :=
  ∀ τ ξ : ℝ, 0 < τ → τ < 1 / 10 → 0 < ξ → ξ < 1 / 100 →
  ∃ c Cst U₀ : ℝ, 0 < c ∧ 0 < Cst ∧ ∀ U : ℝ, U₀ ≤ U →
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
  ∀ (β : ℝ) (f₀ q₀ : G → ℝ) (m₀ : ℝ), 0 < β → β ≤ 1 → IsSubdensity f₀ → (∀ x, β * f₀ x ≤ Real.exp U) →
    IsDensity q₀ → (∀ x, q₀ x ≠ 0 → x ∈ bohr Γ r) →
    (∀ x, q₀ x / (Fintype.card G : ℝ) ≤ Real.exp m₀ / ((bohr Γ r).card : ℝ)) →
    U ≤ m₀ → m₀ ≤ U ^ 3 →
    Real.log (1 + ξ) ≤ Real.log (β * l2sq (conv f₀ q₀)) →
  ∃ (Γ₁ : Finset (AddChar G ℂ)) (r' R : ℝ),
    IsBohrPresentation (Γ ∪ Γ₁) r' ∧ IsRegular (Γ ∪ Γ₁) r' ∧ r' ≤ r ∧ 0 < R ∧
    -- (i)
    R ≤ Real.log (β * supNorm (conv f₀ (mu (bohr (Γ ∪ Γ₁) r')))) ∧
    (1 / 4) * Real.log (1 + ξ) ≤ R ∧
    c * Real.log (β * l2sq (conv f₀ q₀)) * U ^ (-τ) ≤ R ∧
    -- (ii)
    (Γ₁.card : ℝ) ≤ Cst * R * m₀ * U ^ (4 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀))) ∧
    -- (iii)
    Real.log (r / r') ≤ Cst * Real.log U * Real.log (2 * (Γ.card : ℝ) * U)

end LeanProofs.E142.ReplicaPermutation
