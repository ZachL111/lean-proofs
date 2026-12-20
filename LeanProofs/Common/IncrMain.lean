import LeanProofs.Common.IncrRun
import LeanProofs.Common.IncrRSProp6Large
import LeanProofs.Common.CapReductionConstants

/-!
# Theorem 2.6 of `replica-permutation` and `coupled-skipping` (the high-power increment): the constants

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 710-794 (`coupled-skipping/main.tex`
has the same text).

`increment : HighFinal → BddAll → (body of Theorem_2_6)`. `HighFinal` and `BddAll` are, by unfolding, the
statements `Lemma_2_4_final` and `Lemma_2_5` of both papers. The constants are chosen in the paper's order
("Choice of fixed constants", line 752), through `capCond_exists`: `v_* = log(1+ξ)`; `J`; `δ0`, `ζ`; `s₀`;
`K`; `B₀`; then `U₀`. With `η₀ = p6Eta δ0` (so `2|log(1-2η₀)| = δ0`), `vA = B₀ - log(1-η₀)`, the constants of
the called lemmas as functions of their fixed parameters (`choose!`), `Cm = F^J v_*^{-τ}`,
`c(τ, ξ) = (s₀/8)^J/2`, and `C(τ, ξ) = max(K6, K6')`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IncrRS

/-- The final assertion of Lemma 2.4 (the statement `Lemma_2_4_final` of both papers, by unfolding). -/
def HighFinal : Prop :=
  ∀ κ η τ C₁ : ℝ, 0 < κ → κ < 1 / 4 → 0 < η → η < 1 / 4 → 0 < τ → τ < 1 / 4 → 1 ≤ C₁ →
  ∃ vHigh Cst U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U →
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → HighAt G κ η τ C₁ vHigh Cst U

/-- Lemma 2.5 (the statement `Lemma_2_5` of both papers, by unfolding). -/
def BddAll : Prop :=
  ∀ B₀ η₀ : ℝ, 1 < B₀ → 0 < η₀ → η₀ < 1 / 100 →
  ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → BddAt G B₀ η₀ C U

theorem inc_eta {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 400) :
    0 < p6Eta δ ∧ p6Eta δ < 1 / 100 ∧ 1 - 2 * p6Eta δ = Real.exp (-(δ / 2)) := by
  unfold p6Eta
  have h1 : Real.exp (-(δ / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 := Real.add_one_le_exp (-(δ / 2))
  refine ⟨by linarith, by linarith, by ring⟩

theorem inc_six {C τ U : ℝ} (hτ1 : τ ≤ 1) (hU1 : 1 ≤ U) (_hC0 : 0 ≤ C) (hC : C ≤ U) :
    C * (U ^ 3 * U ^ τ) * U ≤ U ^ 6 := by
  have hU0 : 0 < U := by linarith
  have h1 : U ^ τ ≤ U := by
    have := Real.rpow_le_rpow_of_exponent_le hU1 hτ1
    rwa [Real.rpow_one] at this
  have h3 : 0 ≤ U ^ 3 := pow_nonneg hU0.le 3
  have h2 : U ^ 3 * U ^ τ ≤ U ^ 3 * U := mul_le_mul_of_nonneg_left h1 h3
  have h4 : 0 ≤ U ^ 3 * U ^ τ := mul_nonneg h3 (Real.rpow_nonneg hU0.le τ)
  calc C * (U ^ 3 * U ^ τ) * U ≤ U * (U ^ 3 * U) * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul hC h2 h4 hU0.le) hU0.le
    _ = U ^ 6 := by ring

set_option maxHeartbeats 1600000 in
/-- **Theorem 2.6** (high-power localized second-moment density increment), from the final assertion of
Lemma 2.4 and Lemma 2.5. The conclusion is, word for word, the body of `Theorem_2_6` of both papers. -/
theorem increment (h4 : HighFinal) (h5 : BddAll) :
    ∀ τ ξ : ℝ, 0 < τ → τ < 1 / 10 → 0 < ξ → ξ < 1 / 100 →
    ∃ c Cst U₀ : ℝ, 0 < c ∧ 0 < Cst ∧ ∀ U : ℝ, U₀ ≤ U →
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
    ∀ (β : ℝ) (f₀ q₀ : G → ℝ) (m₀ : ℝ), 0 < β → β ≤ 1 → IsSubdensity f₀ →
      (∀ x, β * f₀ x ≤ Real.exp U) →
      IsDensity q₀ → (∀ x, q₀ x ≠ 0 → x ∈ bohr Γ r) →
      (∀ x, q₀ x / (Fintype.card G : ℝ) ≤ Real.exp m₀ / ((bohr Γ r).card : ℝ)) →
      U ≤ m₀ → m₀ ≤ U ^ 3 →
      Real.log (1 + ξ) ≤ Real.log (β * l2sq (conv f₀ q₀)) →
    ∃ (Γ₁ : Finset (AddChar G ℂ)) (r' R : ℝ),
      IsBohrPresentation (Γ ∪ Γ₁) r' ∧ IsRegular (Γ ∪ Γ₁) r' ∧ r' ≤ r ∧ 0 < R ∧
      R ≤ Real.log (β * supNorm (conv f₀ (mu (bohr (Γ ∪ Γ₁) r')))) ∧
      (1 / 4) * Real.log (1 + ξ) ≤ R ∧
      c * Real.log (β * l2sq (conv f₀ q₀)) * U ^ (-τ) ≤ R ∧
      (Γ₁.card : ℝ) ≤ Cst * R * m₀ * U ^ (4 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀))) ∧
      Real.log (r / r') ≤ Cst * Real.log U * Real.log (2 * (Γ.card : ℝ) * U) := by
  intro τ ξ hτ hτ10 hξ hξ100
  have hτ1 : τ ≤ 1 := by linarith
  have hτ4 : τ < 1 / 4 := by linarith
  have hvs0 : 0 < Real.log (1 + ξ) := Real.log_pos (by linarith)
  have hvsξ : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ξ); linarith
  have hvs1 : Real.log (1 + ξ) ≤ 1 := by linarith
  -- the constants of the called results, as functions of their fixed parameters
  choose! K9f K9'f h9a h9b using
    fun (η₀ : ℝ) (hη : 0 < η₀) => eq9At_of_equation_9 equation_9 hη
  choose! K5f h5a h5c using
    fun (B₀ η₀ : ℝ) (hB : 1 < B₀) (hη : 0 < η₀) (hη1 : η₀ < 1 / 100) => h5 B₀ η₀ hB hη hη1
  choose! vhf K4f L0f h4c using
    fun (κ η τ' C₁ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1 / 4) (hη : 0 < η) (hη1 : η < 1 / 4)
      (hτ' : 0 < τ') (hτ1' : τ' < 1 / 4) (hC : 1 ≤ C₁) => h4 κ η τ' C₁ hκ hκ1 hη hη1 hτ' hτ1' hC
  -- the fixed constants, in the paper's order
  obtain ⟨J, δ0, ζ, hδ0, hζ, s0, hs0, K, B0, hthr, U0, hU⟩ :=
    capCond_exists τ (Real.log (1 + ξ)) hτ hτ1 hvs0 hvs1
      (fun δ => max (K9f (p6Eta δ)) ((200 * K9'f (p6Eta δ)) ^ 4))
      (fun x => 6 + 200 / |x|) (fun x => 6 + 101 / |x|)
      (fun x => by have : 0 ≤ 200 / |x| := by positivity
                   linarith)
      (fun x => by have : 0 ≤ 101 / |x| := by positivity
                   linarith)
      (fun ζ s0 K => max 2 (max (3 * vhf (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) / s0)
        (max (4 / 3 * vhf (1 / 8) ζ τ 1) (max (10 * Real.log 4 / s0) (s0⁻¹ ^ 4)))))
  have hthr' : max 2 (max (3 * vhf (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) / s0)
      (max (4 / 3 * vhf (1 / 8) ζ τ 1) (max (10 * Real.log 4 / s0) (s0⁻¹ ^ 4)))) ≤ B0 := hthr
  have hC1 := hU (max U0 1) (le_max_left _ _) 0
  have hJ1 : 1 ≤ J := hC1.J_pos
  have hK4 : 4 ≤ K := hC1.K_ge
  have hζ40 : ζ ≤ 1 / 40 := s0_le_aux hC1
  have hs0ζ : 2 * s0 ≤ ζ := hC1.s0_le
  have hδ400 : δ0 ≤ 1 / 400 := by
    have h1 : (J : ℝ) * δ0 ≤ Real.log (1 + ξ) / 4 := hC1.δ0_le
    have hJ : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have h2 : δ0 ≤ J * δ0 := le_mul_of_one_le_left hδ0.le hJ
    linarith
  obtain ⟨hη0, hη100, hηeq⟩ := inc_eta hδ0 hδ400
  have hK9' : 0 < K9'f (p6Eta δ0) := h9a _ hη0
  -- thresholds for `B₀`
  have hB2 : 2 ≤ B0 := (le_max_left _ _).trans hthr'
  have hT1 : 3 * vhf (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) / s0 ≤ B0 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hthr'
  have hT2 : 4 / 3 * vhf (1 / 8) ζ τ 1 ≤ B0 :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hthr'
  have hT3 : 10 * Real.log 4 / s0 ≤ B0 :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hthr'
  have hT4 : s0⁻¹ ^ 4 ≤ B0 :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hthr'
  have hC9b : (200 * K9'f (p6Eta δ0)) ^ 4 ≤ B0 := (le_max_right _ _).trans hC1.C9_le
  have hvha : vhf (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) ≤ s0 * B0 / 3 := by
    rw [div_le_iff₀ hs0] at hT1; linarith
  have hvhb : vhf (1 / 8) ζ τ 1 ≤ 3 / 4 * B0 := by linarith
  have hlog4 : Real.log 4 ≤ s0 * B0 / 10 := by
    rw [div_le_iff₀ hs0] at hT3; linarith
  have hw := p6_w_threshold hK9'.le hs0 (by linarith : (1 : ℝ) ≤ B0) hC9b hT4
  -- Lemma 2.5 and Lemma 2.4 at the fixed parameters
  have hK5 := h5a B0 (p6Eta δ0) (by linarith) hη0 hη100
  have h5' := h5c B0 (p6Eta δ0) (by linarith) hη0 hη100
  have hκ0 : 0 < s0 / (4 * (K + 10)) := by positivity
  have hκ1 : s0 / (4 * (K + 10)) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hKp : (1 : ℝ) ≤ K + 10 := by linarith
  have h4A := h4c _ _ _ _ hκ0 hκ1 (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hτ hτ4 hKp
  have h4B := h4c (1 / 8) ζ τ 1 (by norm_num) (by norm_num) hζ (by linarith) hτ hτ4 le_rfl
  -- the remaining constants
  obtain ⟨φJ, hφJ⟩ : ∃ φJ : ℝ, φJ = (s0 / 8) ^ J := ⟨_, rfl⟩
  have hφJpos : 0 < φJ := by rw [hφJ]; positivity
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℝ, Cm = max 2 ((6 + 101 / |s0|) * (8 / s0) ^ τ) ^ J
      * (1 / Real.log (1 + ξ)) ^ τ := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by
    rw [hCm]
    have : 0 ≤ (1 / Real.log (1 + ξ)) ^ τ := Real.rpow_nonneg (by positivity) _
    have : (0 : ℝ) ≤ max 2 ((6 + 101 / |s0|) * (8 / s0) ^ τ) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, CA = (14 + K + 100 * (K + 10) / s0) * (5 + 100 / s0) := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ CB : ℝ, CB = 6 + 100 / ζ := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ, Ka = max (K4f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10)) 0 := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = max (K4f (1 / 8) ζ τ 1) 0 := ⟨_, rfl⟩
  have hKa0 : 0 ≤ Ka := by rw [hKa]; exact le_max_right _ _
  have hKb0 : 0 ≤ Kb := by rw [hKb]; exact le_max_right _ _
  obtain ⟨K6, hK6⟩ : ∃ K6 : ℝ, K6 = max 1 (max (K5f B0 (p6Eta δ0)
        * ((1 + 4 / Real.log (1 + ξ)) * (1 + (B0 - Real.log (1 - p6Eta δ0)) / φJ)) * Cm)
      (max (Ka * (CA * (1 + 2 / φJ)) * Cm) (Kb * (CB * (1 + 2 / φJ)) * Cm))) := ⟨_, rfl⟩
  have hK61 : 1 ≤ K6 := by rw [hK6]; exact le_max_left _ _
  obtain ⟨L₁, hL₁1, hL₁⟩ := p6_steps_large (2 * J + 2)
    (J * (-(2 * Real.log (Real.log (1 + ξ) / 2)) + 3 * Real.log 2)
      - 2 * Real.log (Real.log (1 + ξ)) + Real.log 2) (by positivity)
  refine ⟨φJ / 2, max K6 (K5f B0 (p6Eta δ0) + Ka + Kb + 6),
    max U0 (max (L0f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10)) (max (L0f (1 / 8) ζ τ 1)
      (max (Real.exp 10) (max (max 1 (max Cm (max (CA * Cm) (CB * Cm)))) L₁)))),
    by positivity, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro U hUge G _ _ hodd Γ ρ hV hreg β f₀ q₀ m₀ hβ hβ1 hf₀ hcap₀ hq₀ hsupp hpt hm0U hm03 hE₀
  -- what "U large" gives
  have hLU0 : U0 ≤ U := (le_max_left _ _).trans hUge
  have hLa : L0f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) ≤ U :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hUge
  have hLb : L0f (1 / 8) ζ τ 1 ≤ U :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hUge
  have hLe : Real.exp 10 ≤ U :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hUge
  have hLc : max 1 (max Cm (max (CA * Cm) (CB * Cm))) ≤ U :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hUge
  have hLs : L₁ ≤ U :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hUge
  have hU1 : 1 ≤ U := (le_max_left _ _).trans hLc
  have hU0 : 0 < U := by linarith
  have hLCm : Cm ≤ U := ((le_max_left _ _).trans (le_max_right _ _)).trans hLc
  have hLCA : CA * Cm ≤ U :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLc
  have hLCB : CB * Cm ≤ U :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLc
  have hlogU : 10 ≤ Real.log U := (Real.le_log_iff_exp_le hU0).2 hLe
  have hX0 : 0 ≤ U ^ 3 * U ^ τ := mul_nonneg (pow_nonneg hU0.le 3) (Real.rpow_nonneg hU0.le τ)
  have hsix : Cm * (U ^ 3 * U ^ τ) ≤ U ^ 6 := by
    have h1 := inc_six hτ1 hU1 hCm0 hLCm
    have h2 : Cm * (U ^ 3 * U ^ τ) ≤ Cm * (U ^ 3 * U ^ τ) * U :=
      le_mul_of_one_le_right (mul_nonneg hCm0 hX0) hU1
    linarith
  have hsixA : CA * (Cm * (U ^ 3 * U ^ τ) * U) ≤ U ^ 6 := by
    have h1 := inc_six hτ1 hU1 (mul_nonneg hCA0 hCm0) hLCA
    have h2 : CA * (Cm * (U ^ 3 * U ^ τ) * U) = CA * Cm * (U ^ 3 * U ^ τ) * U := by ring
    linarith
  have hsixB : CB * (Cm * (U ^ 3 * U ^ τ) * U) ≤ U ^ 6 := by
    have h1 := inc_six hτ1 hU1 (mul_nonneg hCB0 hCm0) hLCB
    have h2 : CB * (Cm * (U ^ 3 * U ^ τ) * U) = CB * Cm * (U ^ 3 * U ^ τ) * U := by ring
    linarith
  have hsteps : (J : ℝ) * (2 * (Real.log U - Real.log (Real.log (1 + ξ) / 2))
        + 3 * Real.log 2) + 2 * (Real.log U - Real.log (Real.log (1 + ξ)))
      + Real.log 2 ≤ U * Real.log 2 := by
    have := hL₁ U hLs
    linarith
  have hCmge : max 2 ((6 + 101 / |s0|) * (8 / s0) ^ τ) ^ J * (U / Real.log (1 + ξ)) ^ τ
      ≤ Cm * U ^ τ := by
    have e1 : (U / Real.log (1 + ξ)) ^ τ = U ^ τ * (1 / Real.log (1 + ξ)) ^ τ := by
      rw [div_eq_mul_one_div, Real.mul_rpow hU0.le (by positivity)]
    rw [e1, hCm]
    apply le_of_eq; ring
  have hCs : 6 + 101 / s0 ≤ 6 + 101 / |s0| := by rw [abs_of_pos hs0]
  have hCζ : 6 + 200 / ζ ≤ 6 + 200 / |ζ| := by rw [abs_of_pos hζ]
  have H : IHyp G ⟨⟨τ, U, J, Real.log (1 + ξ), δ0, ζ, s0, K, B0,
      max (K9f (p6Eta δ0)) ((200 * K9'f (p6Eta δ0)) ^ 4), 6 + 101 / |s0|, 6 + 200 / |ζ|,
      B0 - Real.log (1 - p6Eta δ0)⟩,
      p6Eta δ0, K9'f (p6Eta δ0), K5f B0 (p6Eta δ0),
      vhf (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10), Ka,
      vhf (1 / 8) ζ τ 1, Kb, Cm, K6, K5f B0 (p6Eta δ0) + Ka + Kb + 6⟩ :=
    { capc := hU U hLU0 _
      τ_lt := hτ10
      vA_eq := rfl
      η₀_pos := hη0
      η₀_lt := hη100
      Cs_ge := hCs
      Cζ_ge := hCζ
      η₀_eq := hηeq
      e9 := (h9b _ hη0 B0 (by linarith) G hodd).mono (le_max_left _ _)
      K9'_nonneg := hK9'.le
      l5 := h5' U G hodd
      K5_nonneg := hK5.le
      l4a := by
        have h := h4A U hLa G hodd
        rw [hKa]
        exact HighAt.mono h (le_max_left _ _) hU1
      Ka_nonneg := hKa0
      l4b := by
        have h := h4B U hLb G hodd
        rw [hKb]
        exact HighAt.mono h (le_max_left _ _) hU1
      Kb_nonneg := hKb0
      B0_gt := by show (1 : ℝ) < B0; linarith
      w_le := hw
      log4_le := hlog4
      vha_le := hvha
      vhb_le := hvhb
      logU_ge := hlogU
      Cm_ge := hCmge
      Cm_nonneg := hCm0
      six := hsix
      sixA := by rw [hCA] at hsixA; exact hsixA
      sixB := by rw [hCB] at hsixB; exact hsixB
      steps := hsteps
      K6A := by
        rw [hK6, hφJ]
        exact (le_max_left _ _).trans (le_max_right _ _)
      K6C := by
        rw [hK6, hφJ, hCA]
        exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      K6D := by
        rw [hK6, hφJ, hCB]
        exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      K6'A := by show K5f B0 (p6Eta δ0) ≤ K5f B0 (p6Eta δ0) + Ka + Kb + 6; linarith
      K6'C := by show Ka + 6 ≤ K5f B0 (p6Eta δ0) + Ka + Kb + 6; linarith
      K6'D := by show Kb + 3 ≤ K5f B0 (p6Eta δ0) + Ka + Kb + 6; linarith }
  have hc₀ : HasPointCost q₀ Γ ρ U m₀ 0 := ⟨fun x hx => by simpa using hsupp x hx, hpt⟩
  obtain ⟨Γ₁, ρ', R, hV', hreg', hρ', hR4, hcc, hsup, hrank, hrad⟩ :=
    inc_run H hodd hf₀ hq₀ hV hreg hβ hβ1 hc₀ hm0U hm03 hcap₀ hE₀
  have hR4' : Real.log (1 + ξ) / 4 ≤ R := hR4
  have hR0 : 0 < R := by linarith
  have hm0 : 0 < m₀ := lt_of_lt_of_le hU0 hm0U
  have hv0 : 0 < Real.log (β * l2sq (conv f₀ q₀)) := lt_of_lt_of_le hvs0 hE₀
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hV.1.card_pos
  refine ⟨Γ₁, ρ', R, hV', hreg', hρ', hR0, hsup, by linarith, ?_, ?_, ?_⟩
  · rw [hφJ]; exact hcc
  · have hrank' : (Γ₁.card : ℝ)
        ≤ K6 * (R * m₀ * U ^ (3 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀)))) := hrank
    have h3τ : U ^ (3 * τ) ≤ U ^ (4 * τ) := Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
    have hRm : 0 ≤ R * m₀ := mul_nonneg hR0.le hm0.le
    have hA : R * m₀ * U ^ (3 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀)))
        ≤ R * m₀ * U ^ (4 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3τ hRm) (by linarith)
    have hB : 0 ≤ R * m₀ * U ^ (4 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀))) :=
      div_nonneg (mul_nonneg hRm (Real.rpow_nonneg hU0.le _)) (by linarith)
    calc (Γ₁.card : ℝ)
        ≤ K6 * (R * m₀ * U ^ (3 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀)))) := hrank'
      _ ≤ K6 * (R * m₀ * U ^ (4 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀)))) :=
          mul_le_mul_of_nonneg_left hA (by linarith)
      _ ≤ max K6 (K5f B0 (p6Eta δ0) + Ka + Kb + 6)
            * (R * m₀ * U ^ (4 * τ) / (1 + Real.log (β * l2sq (conv f₀ q₀)))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hB
      _ = _ := by ring
  · have hrad' : Real.log (ρ / ρ') ≤ (K5f B0 (p6Eta δ0) + Ka + Kb + 6)
        * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U)) := hrad
    have hLL : 0 ≤ Real.log U * Real.log (2 * (Γ.card : ℝ) * U) :=
      mul_nonneg (Real.log_nonneg hU1) (Real.log_nonneg (by nlinarith))
    have h1 := mul_le_mul_of_nonneg_right
      (le_max_right K6 (K5f B0 (p6Eta δ0) + Ka + Kb + 6)) hLL
    rw [mul_assoc]; linarith

end LeanProofs.Incr
