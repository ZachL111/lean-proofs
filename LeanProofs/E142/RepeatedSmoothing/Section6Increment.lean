import LeanProofs.E142.RepeatedSmoothing.Statements
import LeanProofs.E142.RepeatedSmoothing.Section6TwoScale

/-!
# repeated-smoothing, Section 6, node T1g: the increment (28) from Proposition 6 (lines 956-964)

"This proves (17) for `f_0 = μ_P`, `q_0 = μ_X`, since `1/α_P ≤ e^L`. ... Apply Proposition 6. The maximal
relative density of a translate of `P` on the output `C` equals `α_P β‖μ_P*μ_C‖_∞`, so the log gain over `α`
is at least `R + log(1-2^{-11}) ≥ R/3`."

`P6Body τ C₀ K K' L G` is the body of `Proposition_6` (Statements.lean) for fixed parameters, threshold
already passed, and a fixed group; `p6Body_of_proposition_6` unfolds the statement into it.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- The conclusion of Proposition 6 for fixed `τ, C₀`, constants `K, K'`, a fixed `L` and a fixed group. -/
def P6Body (τ C₀ K K' L : ℝ) (G : Type) [AddCommGroup G] [Fintype G] : Prop :=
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

theorem p6Body_of_proposition_6 (h : Proposition_6) {τ C₀ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 10)
    (hC : 1 ≤ C₀) :
    ∃ L₀ K K' : ℝ, 0 < K ∧ 0 < K' ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → P6Body τ C₀ K K' L G := by
  obtain ⟨L₀, K, K', hK, hK', hL⟩ := h τ C₀ hτ hτ' hC
  exact ⟨L₀, K, K', hK, hK', fun L hL₀ G _ _ hG => fun f₀ q₀ Γ ρ β => hL L hL₀ G hG f₀ q₀ Γ ρ β⟩

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `‖f‖_∞` is attained. -/
theorem exists_supNorm_eq (f : G → ℝ) : ∃ x, supNorm f = |f x| := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := G)) (fun x => |f x|)
  exact ⟨x, hx⟩

/-- **Node T1g** (lines 956-964). Proposition 6 (in the form `P6Body τ 401 K K' L G`, for `L ≥ 3`) applied
to `f₀ = μ_P`, `q₀ = μ_X` at the host `V = V(Γ₂, r_V)` with `β = β_T` (`T = B_end ⊇ P`). The hypotheses are
(17): `|V| ≤ e^{401 L²}|X|` (the point cost), `1/α_P ≤ e^L`, `β‖μ_P*μ_X‖₂² ≥ 1 + 2^{-7}`. The output is a
regular `C` and a translate of `A⁺ ⊇ P` whose relative density on `C` is at least `e^R α_P`, `R ≥ 2^{-10}`,
with the rank and radius bounds of Proposition 6. -/
theorem increment_28 {G' : Type} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    {τ K₆ K₆' L : ℝ} (h6 : P6Body τ 401 K₆ K₆' L G')
    {Ap P T : Finset G'} (hPA : P ⊆ Ap) (hPne : P.Nonempty) (hPT : P ⊆ T)
    {Γ₂ : Finset (AddChar G' ℂ)} {rV : ℝ} (hV : IsBohrPresentation Γ₂ rV) (hVreg : IsRegular Γ₂ rV)
    {X : Finset G'} (hXV : X ⊆ bohr Γ₂ rV) (hXne : X.Nonempty)
    (hXcard : ((bohr Γ₂ rV).card : ℝ) ≤ Real.exp (401 * L ^ 2) * X.card)
    (hαP : (T.card : ℝ) / P.card ≤ Real.exp L)
    (henergy : 1 + (2 : ℝ)⁻¹ ^ 7 ≤ beta T * l2sq (conv (mu P) (mu X))) :
    ∃ (Γ' : Finset (AddChar G' ℂ)) (r' R : ℝ) (u : G'), IsBohrPresentation Γ' r' ∧ IsRegular Γ' r' ∧
      r' ≤ rV ∧ (2 : ℝ)⁻¹ ^ 10 ≤ R ∧
      Real.exp R * ((P.card : ℝ) / T.card) * (bohr Γ' r').card ≤ ((Ap.image (· + u)) ∩ bohr Γ' r').card ∧
      (Γ'.card : ℝ) ≤ (Γ₂.card : ℝ) + K₆ * (R * L ^ (2 + 4 * τ)) ∧
      Real.log (rV / r') ≤ K₆' * (Real.log L * Real.log (2 * (Γ₂.card : ℝ) * L)) := by
  have hTne : T.Nonempty := hPne.mono hPT
  have hM : (0 : ℝ) < Fintype.card G' := card_pos_real
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  have hβ : 0 < beta T := beta_pos hTne
  have hβ1 : beta T ≤ 1 := by
    unfold beta; rw [div_le_one hM]; exact_mod_cast card_le_univ T
  -- the hypotheses of Proposition 6
  have hpc : HasPointCost (mu X) Γ₂ rV L (401 * L ^ 2) 0 := by
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · have hxX : x ∈ X := by
        by_contra h; apply hx; rw [mu_apply, if_neg h]
      simpa using hXV hxX
    · have hVc : (0 : ℝ) < (bohr Γ₂ rV).card := by
        exact_mod_cast card_bohr_pos' Γ₂ hV.2.1.le
      calc mu X x / (Fintype.card G' : ℝ) ≤ (beta X)⁻¹ / (Fintype.card G' : ℝ) :=
            div_le_div_of_nonneg_right (mu_le X x) hM.le
        _ = 1 / X.card := by unfold beta; field_simp
        _ ≤ Real.exp (401 * L ^ 2) / (bohr Γ₂ rV).card := by
            rw [div_le_div_iff₀ hXc hVc]; linarith
  have hf : ∀ x, beta T * mu P x ≤ Real.exp L := by
    intro x
    calc beta T * mu P x ≤ beta T * (beta P)⁻¹ := mul_le_mul_of_nonneg_left (mu_le P x) hβ.le
      _ = (T.card : ℝ) / P.card := by unfold beta; field_simp
      _ ≤ _ := hαP
  obtain ⟨Γ', r', R, hC, hCreg, hr', hR, hRle, hrank, hrad⟩ :=
    h6 (mu P) (mu X) Γ₂ rV (beta T) (isDensity_mu hPne) (isDensity_mu hXne) hV hVreg hβ hβ1 hpc hf henergy
  set C' := bohr Γ' r' with hC'
  have hC'ne : C'.Nonempty := bohr_nonempty Γ' hC.2.1.le
  have hC'c : (0 : ℝ) < C'.card := by exact_mod_cast hC'ne.card_pos
  obtain ⟨x, hx⟩ := exists_supNorm_eq (conv (mu P) (mu C'))
  have hc0 : 0 ≤ conv (mu P) (mu C') x := conv_nonneg (mu_nonneg _) (mu_nonneg _) x
  rw [hx, abs_of_nonneg hc0] at hRle
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hy : 0 < beta T * conv (mu P) (mu C') x := by
    by_contra hneg
    push Not at hneg
    have : Real.log (beta T * conv (mu P) (mu C') x) ≤ 0 :=
      Real.log_nonpos (mul_nonneg hβ.le hc0) (by linarith)
    linarith
  have hexp : Real.exp R ≤ beta T * conv (mu P) (mu C') x := by
    calc Real.exp R ≤ Real.exp (Real.log (beta T * conv (mu P) (mu C') x)) := Real.exp_le_exp.2 hRle
      _ = _ := Real.exp_log hy
  rw [beta_mul_conv_mu_mu P T C' hPne hC'ne x, le_div_iff₀ (by positivity)] at hexp
  refine ⟨Γ', r', R, -x, hC, hCreg, hr', hR, ?_, hrank, hrad⟩
  rw [card_image_add_inter, mul_assoc]
  refine le_trans hexp ?_
  have hsub : (P.filter fun a => x - a ∈ C') ⊆ (Ap.filter fun a => a + -x ∈ C') := by
    intro a ha
    rw [mem_filter] at ha ⊢
    refine ⟨hPA ha.1, ?_⟩
    have := neg_mem_bohr ha.2
    rwa [neg_sub, sub_eq_add_neg] at this
  exact_mod_cast card_le_card hsub

end LeanProofs.E142.RepeatedSmoothing
