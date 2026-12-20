import LeanProofs.Common.IncrRPStatementsLocalContraction
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.Compact


namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis

/-- The first step of the proof of the claim (line 547): if the claim fails for `B`, there is a counterexample
sequence. -/
theorem claimAt_of_not_seq {B : ℝ} (h : ¬ LCCounterexampleSeq B) : LocalContractionClaimAt B := by
  by_contra hc
  apply h
  intro n
  by_contra hn
  apply hc
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨n + 1, 1 / ((n : ℝ) + 1), 1 / (20 * ((n : ℝ) + 1) ^ 2), (n : ℝ) + 2, by omega, by positivity,
    by positivity, by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith, ?_, ?_⟩
  · push_cast
    rw [show ((n : ℝ) + 1) * (1 / (20 * ((n : ℝ) + 1) ^ 2)) = 1 / (20 * ((n : ℝ) + 1)) by
      field_simp]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · intro U Gg hU hKU G _ _ hG s hs
    by_contra hcon
    exact hn ⟨U, Gg, hU, hKU, G, inferInstance, inferInstance, hG, s, hs, hcon⟩

/-- Step 4 (line 641): `α_1 X + α_2 X^{-p} ≥ (p+1) p^{-q_*} α_1^{q_*} α_2^{ν_*}` for `X > 0`, where
`q_* = p/(p+1)`, `ν_* = 1/(p+1)` (weighted AM-GM with weights `q_*`, `ν_*`). -/
theorem min_rpow {p α₁ α₂ X : ℝ} (hp : 0 < p) (h1 : 0 < α₁) (h2 : 0 < α₂) (hX : 0 < X) :
    (p + 1) * p ^ (-(p / (p + 1))) * α₁ ^ (p / (p + 1)) * α₂ ^ (1 / (p + 1)) ≤
      α₁ * X + α₂ * X ^ (-p) := by
  have hp1 : 0 < p + 1 := by linarith
  set w₁ := p / (p + 1) with hw₁
  set w₂ := 1 / (p + 1) with hw₂
  have hw : w₁ + w₂ = 1 := by rw [hw₁, hw₂]; field_simp
  have hw0 : w₁ - p * w₂ = 0 := by rw [hw₁, hw₂]; field_simp; ring
  set A := (p + 1) / p * α₁ * X with hA
  set Bv := (p + 1) * α₂ * X ^ (-p) with hBv
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < Bv := by positivity
  have key := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁) (by positivity : 0 ≤ w₂)
    hA0.le hB0.le hw
  have hrhs : w₁ * A + w₂ * Bv = α₁ * X + α₂ * X ^ (-p) := by
    rw [hw₁, hw₂, hA, hBv]; field_simp
  have hlhs : A ^ w₁ * Bv ^ w₂ = (p + 1) * p ^ (-w₁) * α₁ ^ w₁ * α₂ ^ w₂ := by
    rw [hA, hBv, Real.mul_rpow (by positivity) hX.le, Real.mul_rpow (by positivity) h1.le,
      Real.div_rpow hp1.le hp.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hp1.le h2.le, ← Real.rpow_mul hX.le]
    have hXX : X ^ w₁ * X ^ (-p * w₂) = 1 := by
      rw [← Real.rpow_add hX, show w₁ + -p * w₂ = 0 by linarith, Real.rpow_zero]
    have hPP : (p + 1) ^ w₁ * (p + 1) ^ w₂ = p + 1 := by
      rw [← Real.rpow_add hp1, hw, Real.rpow_one]
    rw [Real.rpow_neg hp.le]
    have hpw : 0 < p ^ w₁ := Real.rpow_pos_of_pos hp _
    calc (p + 1) ^ w₁ / p ^ w₁ * α₁ ^ w₁ * X ^ w₁ * ((p + 1) ^ w₂ * α₂ ^ w₂ * X ^ (-p * w₂))
        = ((p + 1) ^ w₁ * (p + 1) ^ w₂) * (X ^ w₁ * X ^ (-p * w₂)) * (p ^ w₁)⁻¹ * α₁ ^ w₁ * α₂ ^ w₂ := by
          field_simp
      _ = (p + 1) * (p ^ w₁)⁻¹ * α₁ ^ w₁ * α₂ ^ w₂ := by rw [hXX, hPP]; ring
  rw [← hlhs, ← hrhs]; exact key

/-- Step 4 (lines 645-650): if `1 + λ + sY ≥ A_p s^{ν_*} W` for every `s > 0`, with `A_p = (p+1) p^{-q_*}`,
then `Y ≥ W^{p+1}/(1+λ)^p` (sec2-dual-ineq); the text substitutes `s = (1+λ)^{p+1}/(p W^{p+1})`. -/
theorem dual_of_forall_s {p lam Y W : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam) (hW : 0 < W)
    (h : ∀ s : ℝ, 0 < s →
      (p + 1) * p ^ (-(p / (p + 1))) * s ^ (1 / (p + 1)) * W ≤ 1 + lam + s * Y) :
    W ^ (p + 1) / (1 + lam) ^ p ≤ Y := by
  have hp1 : 0 < p + 1 := by linarith
  have hl : 0 < 1 + lam := by linarith
  set s₀ := (1 + lam) ^ (p + 1) / (p * W ^ (p + 1)) with hs₀
  have hWp : 0 < W ^ (p + 1) := Real.rpow_pos_of_pos hW _
  have hlp : 0 < (1 + lam) ^ (p + 1) := Real.rpow_pos_of_pos hl _
  have hs0 : 0 < s₀ := by positivity
  have hroot : ∀ z : ℝ, 0 < z → (z ^ (p + 1)) ^ (1 / (p + 1)) = z := fun z hz => by
    rw [← Real.rpow_mul hz.le, show (p + 1) * (1 / (p + 1)) = 1 by field_simp, Real.rpow_one]
  have hs₀r : s₀ ^ (1 / (p + 1)) = (1 + lam) / (p ^ (1 / (p + 1)) * W) := by
    rw [hs₀, Real.div_rpow hlp.le (by positivity), Real.mul_rpow hp.le hWp.le, hroot _ hl, hroot _ hW]
  have hpp : p ^ (-(p / (p + 1))) * (p ^ (1 / (p + 1)))⁻¹ = p⁻¹ := by
    rw [← Real.rpow_neg hp.le, ← Real.rpow_add hp, show -(p / (p + 1)) + -(1 / (p + 1)) = -1 by
      field_simp; ring, Real.rpow_neg_one]
  have h1 := h s₀ hs0
  rw [hs₀r] at h1
  have hlhs : (p + 1) * p ^ (-(p / (p + 1))) * ((1 + lam) / (p ^ (1 / (p + 1)) * W)) * W =
      (p + 1) * (1 + lam) * (p ^ (-(p / (p + 1))) * (p ^ (1 / (p + 1)))⁻¹) := by
    have : 0 < p ^ (1 / (p + 1)) := Real.rpow_pos_of_pos hp _
    field_simp
  rw [hlhs, hpp] at h1
  -- `s₀ Y ≥ (1+λ)/p`
  have h2 : (1 + lam) / p ≤ s₀ * Y := by
    have : (p + 1) * (1 + lam) * p⁻¹ = (1 + lam) + (1 + lam) / p := by field_simp
    linarith
  have hsplit : (1 + lam) ^ (p + 1) = (1 + lam) ^ p * (1 + lam) := by
    rw [Real.rpow_add hl, Real.rpow_one]
  have hlp' : 0 < (1 + lam) ^ p := Real.rpow_pos_of_pos hl _
  rw [hs₀, hsplit] at h2
  rw [div_le_iff₀ hlp']
  have h3 : (1 + lam) / p * (p * W ^ (p + 1)) ≤
      (1 + lam) ^ p * (1 + lam) / (p * W ^ (p + 1)) * Y * (p * W ^ (p + 1)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have e1 : (1 + lam) / p * (p * W ^ (p + 1)) = (1 + lam) * W ^ (p + 1) := by field_simp
  have e2 : (1 + lam) ^ p * (1 + lam) / (p * W ^ (p + 1)) * Y * (p * W ^ (p + 1)) =
      (1 + lam) * (Y * (1 + lam) ^ p) := by field_simp
  rw [e1, e2] at h3
  exact le_of_mul_le_mul_left h3 hl

/-- Step 5 (lines 654-658), the closing argument. Let `ℛ` be a set of pairs `(D, E)` of nonnegative reals and
`C > 0` the infimum of `D/(1-r) + E/r` over `(D, E) ∈ ℛ`, `r ∈ (0, 1)` (only "`C` is approached" is used). If
(sec2-R-bound) `D/(1-r) + E/r ≥ C R(r)` holds on `ℛ × (0,1)` for a function `R` continuous on `(0,1)` with
`R > 1` there, and `(1 - r_0) R(r_0) > 1`, `R(1 - r_0) = R(r_0)` for some `r_0 ∈ (0, 1/2)`, then there is a
contradiction. (The text argues with a minimising sequence and its limit `r_*`; here the three ranges
`r < r_0`, `r ∈ [r_0, 1-r_0]`, `r > 1 - r_0` give a uniform margin directly.) -/
theorem step5_close {Rset : Set (ℝ × ℝ)} {C : ℝ} {Rf : ℝ → ℝ} {r₀ : ℝ} (hC : 0 < C)
    (hR0 : ∀ z ∈ Rset, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ z ∈ Rset, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z.1 / (1 - r) + z.2 / r < C + ε)
    (hbd : ∀ z ∈ Rset, ∀ r : ℝ, 0 < r → r < 1 → C * Rf r ≤ z.1 / (1 - r) + z.2 / r)
    (hcont : ContinuousOn Rf (Set.Ioo 0 1)) (hgt : ∀ r : ℝ, 0 < r → r < 1 → 1 < Rf r)
    (hr0 : 0 < r₀) (hr0' : r₀ < 1 / 2) (hr0R : 1 < (1 - r₀) * Rf r₀) (hsym : Rf (1 - r₀) = Rf r₀) :
    False := by
  -- minimum of `R` on `[r₀, 1 - r₀]`
  have hsub : Set.Icc r₀ (1 - r₀) ⊆ Set.Ioo 0 1 := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨r₁, hr₁, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc r₀ (1 - r₀))).exists_isMinOn
    ⟨r₀, le_rfl, by linarith⟩ (hcont.mono hsub)
  have hR1 : 1 < Rf r₁ := hgt r₁ (hsub hr₁).1 (hsub hr₁).2
  set δ := min (Rf r₁) ((1 - r₀) * Rf r₀) with hδ
  have hδ1 : 1 < δ := lt_min hR1 hr0R
  -- the uniform bound `D/(1-r) + E/r ≥ C δ`
  have hall : ∀ z ∈ Rset, ∀ r : ℝ, 0 < r → r < 1 → C * δ ≤ z.1 / (1 - r) + z.2 / r := by
    intro z hz r hr hr1
    obtain ⟨hD, hE⟩ := hR0 z hz
    by_cases hlo : r < r₀
    · have hb := hbd z hz r₀ hr0 (by linarith)
      have h1 : z.1 ≤ z.1 / (1 - r) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      have h2 : z.2 / r₀ ≤ z.2 / r := div_le_div_of_nonneg_left hE hr hlo.le
      have h3 : (1 - r₀) * (z.1 / (1 - r₀) + z.2 / r₀) ≤ z.1 / (1 - r) + z.2 / r := by
        have hne : (1 - r₀) ≠ 0 := ne_of_gt (by linarith)
        have e : (1 - r₀) * (z.1 / (1 - r₀) + z.2 / r₀) = z.1 + (1 - r₀) * (z.2 / r₀) := by
          rw [mul_add, mul_div_cancel₀ _ hne]
        rw [e]
        have : (1 - r₀) * (z.2 / r₀) ≤ z.2 / r₀ := by
          have : 0 ≤ z.2 / r₀ := div_nonneg hE hr0.le
          nlinarith
        linarith
      calc C * δ ≤ C * ((1 - r₀) * Rf r₀) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
        _ = (1 - r₀) * (C * Rf r₀) := by ring
        _ ≤ (1 - r₀) * (z.1 / (1 - r₀) + z.2 / r₀) := mul_le_mul_of_nonneg_left hb (by linarith)
        _ ≤ _ := h3
    by_cases hhi : 1 - r₀ < r
    · have hb := hbd z hz (1 - r₀) (by linarith) (by linarith)
      rw [hsym, show 1 - (1 - r₀) = r₀ by ring] at hb
      have h1 : z.2 ≤ z.2 / r := by
        rw [le_div_iff₀ hr]; nlinarith
      have h2 : z.1 / r₀ ≤ z.1 / (1 - r) := div_le_div_of_nonneg_left hD (by linarith) (by linarith)
      have h3 : (1 - r₀) * (z.1 / r₀ + z.2 / (1 - r₀)) ≤ z.1 / (1 - r) + z.2 / r := by
        have hne : (1 - r₀) ≠ 0 := ne_of_gt (by linarith)
        have e : (1 - r₀) * (z.1 / r₀ + z.2 / (1 - r₀)) = (1 - r₀) * (z.1 / r₀) + z.2 := by
          rw [mul_add, mul_div_cancel₀ _ hne]
        rw [e]
        have : (1 - r₀) * (z.1 / r₀) ≤ z.1 / r₀ := by
          have : 0 ≤ z.1 / r₀ := div_nonneg hD hr0.le
          nlinarith
        linarith
      calc C * δ ≤ C * ((1 - r₀) * Rf r₀) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
        _ = (1 - r₀) * (C * Rf r₀) := by ring
        _ ≤ (1 - r₀) * (z.1 / r₀ + z.2 / (1 - r₀)) := mul_le_mul_of_nonneg_left hb (by linarith)
        _ ≤ _ := h3
    · push Not at hlo hhi
      have hmem : r ∈ Set.Icc r₀ (1 - r₀) := ⟨hlo, hhi⟩
      calc C * δ ≤ C * Rf r₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
        _ ≤ C * Rf r := mul_le_mul_of_nonneg_left (hmin hmem) hC.le
        _ ≤ _ := hbd z hz r hr hr1
  obtain ⟨z, hz, r, hr, hr1, hlt⟩ := hinf (C * (δ - 1)) (by have := mul_pos hC (sub_pos.2 hδ1); exact this)
  have := hall z hz r hr hr1
  nlinarith

end LeanProofs.IncrRP
