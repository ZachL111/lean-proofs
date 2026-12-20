import LeanProofs.Common.BohrAnalysis


namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis
open scoped BigOperators

/-- Lemma 2.5 (`lem:sec2-bounded-energy`, bounded-energy `L^p` sampling, page 15). Fix `B₀ > 1` and
`0 < η₀ < 1/100`. Let `f` be a subdensity with `βf ≤ e^a`, `0 < β ≤ 1`, `0 < a ≤ U`, and let `q` satisfy
(sec2-sift-state) at a regular chordal Bohr set `V = V(Γ, r)` of rank `d = |Γ| ≥ 1` with `j ≤ U` and
`1 ≤ m ≤ U^6`. Set `g = f * q` and `Q₀ = β‖g‖_2^2 ≥ 1`. If `E[g (βg) 1_{βg ≥ e^{B₀}}] < η₀ Q₀`, then there
exists a regular chordal Bohr set `C` whose frequency set is `Γ ∪ Γ_new` with
`|Γ_new| ≤ C(B₀, η₀) m (1 + a)` and whose radius satisfies `r(V)/(2dU)^{C(B₀, η₀)} ≤ r(C) ≤ r(V)`, such that
`β‖f * μ_C * q‖_2^2 ≥ (1 - 2η₀)^2 Q₀`. -/
def Lemma_2_5 : Prop :=
  ∀ B₀ η₀ : ℝ, 1 < B₀ → 0 < η₀ → η₀ < 1 / 100 →
  ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (β a : ℝ) (f : G → ℝ), IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → 0 < β → β ≤ 1 →
      0 < a → a ≤ U →
    ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
    ∀ (q : G → ℝ) (m : ℝ) (j : ℕ), IsDensity q → HasPointCost q Γ r U m j → (j : ℝ) ≤ U →
      1 ≤ m → m ≤ U ^ 6 →
      1 ≤ β * l2sq (conv f q) →
      (𝔼 x, conv f q x * (β * conv f q x) *
          (if Real.exp B₀ ≤ β * conv f q x then (1 : ℝ) else 0)) < η₀ * (β * l2sq (conv f q)) →
    ∃ (Γnew : Finset (AddChar G ℂ)) (r' : ℝ),
      IsBohrPresentation (Γ ∪ Γnew) r' ∧ IsRegular (Γ ∪ Γnew) r' ∧
      (Γnew.card : ℝ) ≤ C * (m * (1 + a)) ∧
      r / (2 * (Γ.card : ℝ) * U) ^ C ≤ r' ∧ r' ≤ r ∧
      (1 - 2 * η₀) ^ 2 * (β * l2sq (conv f q)) ≤
        β * l2sq (conv (conv f (mu (bohr (Γ ∪ Γnew) r'))) q)

end LeanProofs.E142.ReplicaPermutation
