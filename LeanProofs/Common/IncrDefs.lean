import LeanProofs.Common.IncrRSProp6Run
import LeanProofs.Common.IncrRPIncrementScalar

/-!
# Theorem 2.6 of `replica-permutation` and `coupled-skipping`: the called lemmas per group, the goal, the cap test

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 710-794 (`coupled-skipping/main.tex`
has the same text).

The proof of Theorem 2.6 calls the final assertion of Lemma 2.4 twice with fixed parameters and Lemma 2.5
once, each many times along the iteration but always in one group and with one `U`.

* `HighAt`, `BddAt`: the bodies of the statements `Lemma_2_4_final`, `Lemma_2_5` (of both papers) for one
  group, one `U` and given constants; `HighAt.mono` (the constant may be raised).
* `IncGoal`: the conclusion of Theorem 2.6 with `R ≥ v_*/4`, `R ≥ cc·v₀U^{-τ}` and rank
  `≤ K R m₀ U^{3τ}/(1+v₀)` (the proof gives `U^{3τ}`, "with room").
* `inc_cap_test`: the cap test of lines 745-749 for a candidate `C` with frequency set `Γ ∪ Γ₁`.
* `energy_after`, `log_energy_le_cap'`, `bdd_energy_le` (line 754: in the bounded branch
  `e^v ≤ e^{B₀}/(1-η₀)`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IncrRS

/-- The body of `Lemma_2_4_final` for one group, one `U` and given constants. -/
def HighAt (G : Type) [AddCommGroup G] [Fintype G] (κ η τ C₁ vhigh K U : ℝ) : Prop :=
  ∀ (β a : ℝ) (f : G → ℝ), IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → 0 < β → β ≤ 1 →
    a ≤ C₁ * U →
  ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
  ∀ (q : G → ℝ) (m : ℝ) (j : ℕ), IsDensity q → HasPointCost q Γ r U m j → 1 ≤ m →
    (j : ℝ) ≤ U / 2 → U ≤ m → m ≤ U ^ 6 →
    κ * a ≤ Real.log (β * l2sq (conv f q)) → vhigh ≤ Real.log (β * l2sq (conv f q)) →
  ∃ (Γnew : Finset (AddChar G ℂ)) (r' : ℝ),
    IsBohrPresentation (Γ ∪ Γnew) r' ∧ IsRegular (Γ ∪ Γnew) r' ∧ r' ≤ r ∧
    Real.exp ((1 - η) * Real.log (β * l2sq (conv f q))) ≤
      β * l2sq (conv f (mu (bohr (Γ ∪ Γnew) r'))) ∧
    (Γnew.card : ℝ) ≤ K * m * U ^ τ ∧
    Real.log (r / r') ≤ K * Real.log U * Real.log (2 * (Γ.card : ℝ) * U)

/-- The constant of `HighAt` may be raised (for `U ≥ 1`). -/
theorem HighAt.mono {G : Type} [AddCommGroup G] [Fintype G] {κ η τ C₁ vhigh K K₂ U : ℝ}
    (h : HighAt G κ η τ C₁ vhigh K U) (hK : K ≤ K₂) (hU : 1 ≤ U) : HighAt G κ η τ C₁ vhigh K₂ U := by
  intro β a f hf hfa hβ hβ1 ha Γ r hV hreg q m j hq hc hm1 hj hUm hm6 hκ hvh
  obtain ⟨Γn, r', h1, h2, h3, h4, h5, h6⟩ :=
    h β a f hf hfa hβ hβ1 ha Γ r hV hreg q m j hq hc hm1 hj hUm hm6 hκ hvh
  have hd : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hV.1.card_pos
  have hU0 : 0 < U := by linarith
  have hX : 0 ≤ m * U ^ τ := mul_nonneg (by linarith) (Real.rpow_nonneg hU0.le _)
  have hL : 0 ≤ Real.log U * Real.log (2 * (Γ.card : ℝ) * U) :=
    mul_nonneg (Real.log_nonneg hU) (Real.log_nonneg (by nlinarith))
  refine ⟨Γn, r', h1, h2, h3, h4, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hK hX
    have e1 : K * m * U ^ τ = K * (m * U ^ τ) := by ring
    have e2 : K₂ * m * U ^ τ = K₂ * (m * U ^ τ) := by ring
    linarith
  · have := mul_le_mul_of_nonneg_right hK hL
    have e1 : K * Real.log U * Real.log (2 * (Γ.card : ℝ) * U)
        = K * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U)) := by ring
    have e2 : K₂ * Real.log U * Real.log (2 * (Γ.card : ℝ) * U)
        = K₂ * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U)) := by ring
    linarith

/-- The body of `Lemma_2_5` for one group, one `U` and a given constant. -/
def BddAt (G : Type) [AddCommGroup G] [Fintype G] (B₀ η₀ C U : ℝ) : Prop :=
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

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The conclusion of Theorem 2.6 for given data and constants (`R = a_{k+1}` at the winning test). -/
def IncGoal (f₀ : G → ℝ) (Γ : Finset (AddChar G ℂ)) (ρ β U τ vstar cc v0 m0 K K' : ℝ) : Prop :=
  ∃ (Γ₁ : Finset (AddChar G ℂ)) (ρ' R : ℝ), IsBohrPresentation (Γ ∪ Γ₁) ρ' ∧
    IsRegular (Γ ∪ Γ₁) ρ' ∧ ρ' ≤ ρ ∧ vstar / 4 ≤ R ∧ cc * v0 * U ^ (-τ) ≤ R ∧
    R ≤ Real.log (β * supNorm (conv f₀ (mu (bohr (Γ ∪ Γ₁) ρ')))) ∧
    (Γ₁.card : ℝ) ≤ K * (R * m0 * U ^ (3 * τ) / (1 + v0)) ∧
    Real.log (ρ / ρ') ≤ K' * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U))

/-- **The cap test** (lines 745-749) for a candidate `C = V(Γ ∪ Γ₁, ρ')` whose rank and radius are within
the bounds of the theorem for `R = a'`: either the conclusion holds, or `a'` is a cap for every smoothing of
`f₀` by `μ_C`. -/
theorem inc_cap_test {f₀ : G → ℝ} {Γ Γ₁ : Finset (AddChar G ℂ)}
    {ρ ρ' β U τ vstar cc v0 m0 K K' a' : ℝ} (hβ : 0 < β)
    (hV : IsBohrPresentation (Γ ∪ Γ₁) ρ') (hreg : IsRegular (Γ ∪ Γ₁) ρ') (hρ : ρ' ≤ ρ)
    (ha : vstar / 4 ≤ a') (hcc : cc * v0 * U ^ (-τ) ≤ a')
    (hrank : (Γ₁.card : ℝ) ≤ K * (a' * m0 * U ^ (3 * τ) / (1 + v0)))
    (hrad : Real.log (ρ / ρ') ≤ K' * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U))) :
    IncGoal f₀ Γ ρ β U τ vstar cc v0 m0 K K' ∨
      ∀ θ : G → ℝ, IsDensity θ →
        ∀ x, β * conv (conv f₀ θ) (mu (bohr (Γ ∪ Γ₁) ρ')) x ≤ Real.exp a' := by
  by_cases htest : a' ≤ Real.log (β * supNorm (conv f₀ (mu (bohr (Γ ∪ Γ₁) ρ'))))
  · exact Or.inl ⟨Γ₁, ρ', a', hV, hreg, hρ, ha, hcc, htest, hrank, hrad⟩
  · right
    rw [not_le] at htest
    have hfail : β * supNorm (conv f₀ (mu (bohr (Γ ∪ Γ₁) ρ'))) < Real.exp a' := by
      by_cases hpos : 0 < β * supNorm (conv f₀ (mu (bohr (Γ ∪ Γ₁) ρ')))
      · rwa [Real.log_lt_iff_lt_exp hpos] at htest
      · exact lt_of_le_of_lt (not_lt.1 hpos) (Real.exp_pos _)
    exact fun θ hθ x => cap_of_failed_test hβ.le hθ hfail x

/-- After a failed test: if `0 ≤ u ≤ f*q` pointwise and `β‖u*μ‖₂² ≥ e^t`, then the state `(f*μ, q)` has
log energy at least `t` (lines 767, 786). No positivity of the energy of `f*q` is assumed. -/
theorem energy_after {β t : ℝ} (hβ : 0 < β) {f q u μ : G → ℝ} (hμ : IsDensity μ)
    (hu0 : ∀ x, 0 ≤ u x) (hu : ∀ x, u x ≤ conv f q x)
    (h : Real.exp t ≤ β * l2sq (conv u μ)) : t ≤ Real.log (β * l2sq (conv (conv f μ) q)) := by
  have e : conv (conv f μ) q = conv (conv f q) μ := funext fun x => conv_right_comm f μ q x
  have hle : l2sq (conv u μ) ≤ l2sq (conv (conv f q) μ) := by
    have := l4_l2sq_conv_le_of_le (c := 1) (u := u) (v := conv f q) (θ := μ) hu0 hμ.1
      (fun x => by rw [one_mul]; exact hu x)
    simpa using this
  have hfin := h.trans (mul_le_mul_of_nonneg_left hle hβ.le)
  rw [e, Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos t) hfin)]
  exact hfin

/-- `log(β‖f*q‖₂²) ≤ a` when `βf ≤ e^a` and `a ≥ 0` (with Lean's `log 0 = 0`). -/
theorem log_energy_le_cap' {β a : ℝ} {f q : G → ℝ} (hβ : 0 ≤ β) (hf : IsSubdensity f)
    (hcap : ∀ x, β * f x ≤ Real.exp a) (hq : IsDensity q) (ha : 0 ≤ a) :
    Real.log (β * l2sq (conv f q)) ≤ a := by
  have h0 : 0 ≤ β * l2sq (conv f q) := mul_nonneg hβ (l2sq_nonneg _)
  rcases h0.lt_or_eq with h | h
  · exact l4_log_energy_le_cap hf hcap hq h
  · rw [← h, Real.log_zero]; exact ha

omit [AddCommGroup G] in
/-- Line 754: if the part of the energy above `e^{B₀}` is less than `η₀ e^v`, then
`e^v ≤ e^{B₀}/(1-η₀)`, i.e. `v ≤ B₀ + log(1/(1-η₀))`. -/
theorem bdd_energy_le {β B₀ η₀ : ℝ} {g : G → ℝ} (hβ : 0 ≤ β) (hg : IsSubdensity g) (hη : η₀ < 1)
    (hE : 0 < β * l2sq g)
    (hA : (𝔼 x, g x * (β * g x) * (if Real.exp B₀ ≤ β * g x then (1 : ℝ) else 0))
      < η₀ * (β * l2sq g)) :
    Real.log (β * l2sq g) ≤ B₀ - Real.log (1 - η₀) := by
  have h1 : ∀ x, g x * (β * g x) ≤
      g x * (β * g x) * (if Real.exp B₀ ≤ β * g x then (1 : ℝ) else 0) + Real.exp B₀ * g x := by
    intro x
    have hgx := hg.1 x
    split_ifs with hx
    · nlinarith [Real.exp_pos B₀]
    · rw [not_le] at hx; nlinarith
  have h2 := Finset.expect_le_expect (s := univ) fun x _ => h1 x
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, l4_expect_mul_mul_self] at h2
  have h4 : Real.exp B₀ * 𝔼 x, g x ≤ Real.exp B₀ := by
    have := mul_le_mul_of_nonneg_left hg.2 (Real.exp_pos B₀).le; linarith
  have h5 : (1 - η₀) * (β * l2sq g) ≤ Real.exp B₀ := by nlinarith
  have h6 := Real.log_le_log (mul_pos (by linarith) hE) h5
  rw [Real.log_mul (by linarith) hE.ne', Real.log_exp] at h6
  linarith

end LeanProofs.Incr
