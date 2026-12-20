import LeanProofs.E142.RepeatedSmoothing.Prop6Run
import LeanProofs.E142.RepeatedSmoothing.Prop6Large
import LeanProofs.E142.RepeatedSmoothing.Lemma4Assembly
import LeanProofs.E142.RepeatedSmoothing.Lemma5
import LeanProofs.Common.CapReductionConstants

/-!
# repeated-smoothing: Proposition 6 (the increment)

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 647-863.

`proposition_6_of_lemma_4 : Lemma_4 → Proposition_6` chooses the constants in the paper's order and
applies `p6_run`; `proposition_6 : Proposition_6` feeds it `lemma_4`.

Order of the constants ("Choice of fixed constants", lines 705-713), all depending on `τ, C₀` only:
`v_* = log(1+2⁻⁷)`; then through `CapReduction.capCond_exists`: `J`; `δ0` and `ζ`; `s₀`; `K`; `B₀`; and the
threshold `U₀` for `L`. Here `η₀ = (1 - e^{-δ0/2})/2`, so that `2|log(1-2η₀)| = δ0`; `C_ζ = 6 + 200/ζ`,
`C_{s₀} = 6 + 101/s₀`; the constants `K₉, K₉'` of eq. (9) are those of `equation_9` at `η₀`; the lower
thresholds for `B₀` are: `2`; `3 v_high/s₀` and `(4/3) v_high'` with the thresholds of `lemma_4` at
`(κ, η, τ, C₁) = (s₀/(4(K+10)), 1/8, τ, K+10)` and `(1/8, ζ, τ, 1)`; `10 log 4/s₀`; `s₀⁻⁴`; and
`max(K₉, (200K₉')⁴)`, which depends on `η₀` only and is passed to `capCond_exists` in the place of the
constant of `v ≤ b + O(1)` (the scalar machine only needs that constant to be at most `B₀`). After the
fixed constants: `K₅, K₅'` of `lemma_5` at `(B₀, η₀)`; `K₄, K₄'` of `lemma_4` at the two parameter sets;
`Cm = F^J C₀ v_*^{-τ}` (eq. (20)); `K₆`, `K₆'`; and the threshold for `L`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.CapReduction

set_option maxHeartbeats 1000000 in
theorem proposition_6_of_lemma_4 (h4 : Lemma_4) : Proposition_6 := by
  intro τ C₀ hτ hτ10 hC₀
  have hτ1 : τ ≤ 1 := by linarith
  have hτ4 : τ < 1 / 4 := by linarith
  obtain ⟨hvs0, hvs7⟩ := p6_vstar
  have hvs1 : Real.log (1 + (2 : ℝ)⁻¹ ^ 7) ≤ 1 := by
    have : (2 : ℝ)⁻¹ ^ 7 ≤ 1 := by norm_num
    linarith
  -- the constants of the called results, as functions of their fixed parameters
  choose! K9f K9'f h9a h9b using
    fun (η₀ : ℝ) (hη : 0 < η₀) => eq9At_of_equation_9 equation_9 hη
  choose! K5f K5'f h5a h5b h5c using
    fun (B₀ η₀ : ℝ) (hB : 1 < B₀) (hη : 0 < η₀) (hη1 : η₀ < 1 / 100) =>
      lemma5At_of_lemma_5 lemma_5 hB hη hη1
  choose! vhf L0f K4f K4'f h4a h4b h4c using
    fun (κ η τ' C₁ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1 / 4) (hη : 0 < η) (hη1 : η < 1 / 4)
      (hτ' : 0 < τ') (hτ1' : τ' < 1 / 4) (hC : 1 ≤ C₁) =>
      lemma4At_of_lemma_4 h4 hκ hκ1 hη hη1 hτ' hτ1' hC
  -- the fixed constants, in the paper's order
  obtain ⟨J, δ0, ζ, hδ0, hζ, s0, hs0, K, B0, hthr, U0, hU⟩ :=
    capCond_exists τ (Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) hτ hτ1 hvs0 hvs1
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
  have hδ512 : δ0 ≤ 1 / 512 := by
    have h1 : (J : ℝ) * δ0 ≤ Real.log (1 + (2 : ℝ)⁻¹ ^ 7) / 4 := hC1.δ0_le
    have hJ : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have h2 : δ0 ≤ J * δ0 := le_mul_of_one_le_left hδ0.le hJ
    have h3 : (2 : ℝ)⁻¹ ^ 7 = 1 / 128 := by norm_num
    linarith
  obtain ⟨hη0, hη100, hηeq⟩ := p6_eta hδ0 hδ512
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
  -- Lemma 5 and Lemma 4 at the fixed parameters
  have hK5 := h5a B0 (p6Eta δ0) (by linarith) hη0 hη100
  have hK5' := h5b B0 (p6Eta δ0) (by linarith) hη0 hη100
  have h5 := h5c B0 (p6Eta δ0) (by linarith) hη0 hη100
  have hκ0 : 0 < s0 / (4 * (K + 10)) := by positivity
  have hκ1 : s0 / (4 * (K + 10)) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hKp : (1 : ℝ) ≤ K + 10 := by linarith
  have hKa := h4a _ _ _ _ hκ0 hκ1 (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hτ hτ4 hKp
  have hKa' := h4b _ _ _ _ hκ0 hκ1 (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hτ hτ4 hKp
  have h4A := h4c _ _ _ _ hκ0 hκ1 (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hτ hτ4 hKp
  have hKb := h4a (1 / 8) ζ τ 1 (by norm_num) (by norm_num) hζ (by linarith) hτ hτ4 le_rfl
  have hKb' := h4b (1 / 8) ζ τ 1 (by norm_num) (by norm_num) hζ (by linarith) hτ hτ4 le_rfl
  have h4B := h4c (1 / 8) ζ τ 1 (by norm_num) (by norm_num) hζ (by linarith) hτ hτ4 le_rfl
  -- the remaining constants
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℝ, Cm = max 2 ((6 + 101 / |s0|) * (8 / s0) ^ τ) ^ J * C₀
      * (1 / Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) ^ τ := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by
    rw [hCm]
    have : 0 ≤ (1 / Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) ^ τ := Real.rpow_nonneg (by positivity) _
    have : (0 : ℝ) ≤ max 2 ((6 + 101 / |s0|) * (8 / s0) ^ τ) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, CA = (14 + K + 100 * (K + 10) / s0) * (5 + 100 / s0) := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ CB : ℝ, CB = 6 + 100 / ζ := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  obtain ⟨L₁, hL₁1, hL₁⟩ := p6_steps_large (2 * J + 2)
    (J * (-(2 * Real.log (Real.log (1 + (2 : ℝ)⁻¹ ^ 7) / 2)) + 3 * Real.log 2)
      - 2 * Real.log (Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) + Real.log 2) (by positivity)
  refine ⟨max U0 (max (L0f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10)) (max (L0f (1 / 8) ζ τ 1)
      (max (Real.exp 10) (max (max 1 (max Cm (max (CA * Cm) (CB * Cm)))) L₁)))),
    max 1 (max (K5f B0 (p6Eta δ0) * (1 + 4 / Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) * Cm)
      (max (K4f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) * (CA * (K + 10) ^ (1 + τ)) * Cm)
        (K4f (1 / 8) ζ τ 1 * CB * Cm))),
    K5'f B0 (p6Eta δ0) + K4'f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) + K4'f (1 / 8) ζ τ 1 + 6,
    lt_of_lt_of_le one_pos (le_max_left _ _), by linarith, ?_⟩
  intro L hL G _ _ hodd f₀ q₀ Γ ρ β hf₀ hq₀ hV hreg hβ hβ1 hc₀ hcap₀ hE₀
  -- what "L large" gives
  have hLU0 : U0 ≤ L := (le_max_left _ _).trans hL
  have hLa : L0f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLb : L0f (1 / 8) ζ τ 1 ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hLe : Real.exp 10 ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
  have hLc : max 1 (max Cm (max (CA * Cm) (CB * Cm))) ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hL
  have hLs : L₁ ≤ L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLc
  have hL0 : 0 < L := by linarith
  have hLCm : Cm ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hLc
  have hLCA : CA * Cm ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLc
  have hLCB : CB * Cm ≤ L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hLc
  have hlogL : 10 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hLe
  have h46 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have h56 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hsix : Cm * L ^ (2 + τ) ≤ L ^ 6 := (p6_six hτ1 hL1 hLCm).trans h46
  have hsixA : CA * (Cm * L ^ (2 + τ) * L) ≤ L ^ 6 := by
    have h1 := p6_six hτ1 hL1 hLCA
    have h2 : CA * (Cm * L ^ (2 + τ) * L) = CA * Cm * L ^ (2 + τ) * L := by ring
    have h3 : CA * Cm * L ^ (2 + τ) * L ≤ L ^ 4 * L := mul_le_mul_of_nonneg_right h1 hL0.le
    have h4 : L ^ 4 * L = L ^ 5 := by ring
    linarith
  have hsixB : CB * (Cm * L ^ (2 + τ) * L) ≤ L ^ 6 := by
    have h1 := p6_six hτ1 hL1 hLCB
    have h2 : CB * (Cm * L ^ (2 + τ) * L) = CB * Cm * L ^ (2 + τ) * L := by ring
    have h3 : CB * Cm * L ^ (2 + τ) * L ≤ L ^ 4 * L := mul_le_mul_of_nonneg_right h1 hL0.le
    have h4 : L ^ 4 * L = L ^ 5 := by ring
    linarith
  have hsteps : (J : ℝ) * (2 * (Real.log L - Real.log (Real.log (1 + (2 : ℝ)⁻¹ ^ 7) / 2))
        + 3 * Real.log 2) + 2 * (Real.log L - Real.log (Real.log (1 + (2 : ℝ)⁻¹ ^ 7)))
      + Real.log 2 ≤ L * Real.log 2 := by
    have := hL₁ L hLs
    linarith
  have hCmge : max 2 ((6 + 101 / |s0|) * (8 / s0) ^ τ) ^ J * (C₀ * L ^ 2)
      * (L / Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) ^ τ ≤ Cm * L ^ (2 + τ) := by
    have e1 : (L / Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) ^ τ
        = L ^ τ * (1 / Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) ^ τ := by
      rw [div_eq_mul_one_div, Real.mul_rpow hL0.le (by positivity)]
    have e2 : L ^ (2 + τ) = L ^ 2 * L ^ τ := by
      rw [Real.rpow_add hL0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1, e2, hCm]
    apply le_of_eq; ring
  have hCs : 6 + 101 / s0 ≤ 6 + 101 / |s0| := by rw [abs_of_pos hs0]
  have hCζ : 6 + 200 / ζ ≤ 6 + 200 / |ζ| := by rw [abs_of_pos hζ]
  have H : P6Hyp G ⟨⟨τ, L, J, Real.log (1 + (2 : ℝ)⁻¹ ^ 7), δ0, ζ, s0, K, B0,
      max (K9f (p6Eta δ0)) ((200 * K9'f (p6Eta δ0)) ^ 4), 6 + 101 / |s0|, 6 + 200 / |ζ|, L⟩,
      C₀, p6Eta δ0, K9'f (p6Eta δ0), K5f B0 (p6Eta δ0), K5'f B0 (p6Eta δ0),
      vhf (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10), K4f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10),
      K4'f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10),
      vhf (1 / 8) ζ τ 1, K4f (1 / 8) ζ τ 1, K4'f (1 / 8) ζ τ 1, Cm,
      max 1 (max (K5f B0 (p6Eta δ0) * (1 + 4 / Real.log (1 + (2 : ℝ)⁻¹ ^ 7)) * Cm)
        (max (K4f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) * (CA * (K + 10) ^ (1 + τ)) * Cm)
          (K4f (1 / 8) ζ τ 1 * CB * Cm))),
      K5'f B0 (p6Eta δ0) + K4'f (s0 / (4 * (K + 10))) (1 / 8) τ (K + 10) + K4'f (1 / 8) ζ τ 1 + 6⟩ :=
    { capc := hU L hLU0 L
      τ_lt := hτ10
      vA_ge := le_rfl
      vstar_eq := rfl
      C₀_ge := hC₀
      Cs_ge := hCs
      Cζ_ge := hCζ
      η₀_eq := hηeq
      e9 := (h9b _ hη0 B0 (by linarith) G hodd).mono (le_max_left _ _)
      K9'_nonneg := hK9'.le
      l5 := h5 L G hodd
      K5_nonneg := hK5.le
      K5'_nonneg := hK5'.le
      l4a := h4A L hLa G hodd
      Ka_nonneg := hKa.le
      Ka'_nonneg := hKa'.le
      l4b := h4B L hLb G hodd
      Kb_nonneg := hKb.le
      Kb'_nonneg := hKb'.le
      B0_gt := by linarith
      w_le := hw
      log4_le := hlog4
      vha_le := hvha
      vhb_le := hvhb
      logU_ge := hlogL
      Cm_ge := hCmge
      Cm_nonneg := hCm0
      six := hsix
      sixA := by rw [hCA] at hsixA; exact hsixA
      sixB := by rw [hCB] at hsixB; exact hsixB
      steps := hsteps
      K6A := (le_max_left _ _).trans (le_max_right _ _)
      K6C := by
        rw [hCA]
        exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      K6D := by
        rw [hCB]
        exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      K6'A := by linarith
      K6'C := by linarith
      K6'D := by linarith }
  exact p6_run H hodd hf₀ hq₀ hV hreg hβ hβ1 hc₀ hcap₀ hE₀

/-- **Proposition 6** of repeated-smoothing ("the increment", page 9). -/
theorem proposition_6 : Proposition_6 := proposition_6_of_lemma_4 lemma_4

end LeanProofs.E142.RepeatedSmoothing
