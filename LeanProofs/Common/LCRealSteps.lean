import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.Compact


namespace LeanProofs.FinAnalysis.LC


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


/-- (sec2-fail-lb), first inequality (lines 553-559). -/
theorem fail_lb {B Gg lam lam' x c Kf a a' m : ℝ} (hB : 0 < B) (hlam : 0 < lam) (hlamG : lam < Gg)
    (hlam' : 0 < lam') (ha : 0 < a) (ha' : (1 - Kf * Gg) * a ≤ a') (hKG : 0 ≤ 1 - Kf * Gg)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hx : 0 ≤ x) (hm : 0 < m)
    (hfail : Gg ≤ lam' ∨ (lam' < Gg ∧
      (1 - c) * (m / (lam ^ (-B) - Gg ^ (-B))) < x * m / (lam' ^ (-B) - Gg ^ (-B)))) :
    (1 - Kf * Gg) * ((lam / Gg) ^ B + (1 - (lam / Gg) ^ B) * x / (1 - c)) ^ (-(1 / B)) ≤
      (lam' * a') / (lam * a) := by
  have hG : 0 < Gg := by linarith
  set b := (lam / Gg) ^ B with hbdef
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hb1 : b < 1 := Real.rpow_lt_one (by positivity) ((div_lt_one hG).2 hlamG) hB
  set Wc := b + (1 - b) * x / (1 - c) with hWdef
  have hbW : b ≤ Wc := by
    have : 0 ≤ (1 - b) * x / (1 - c) := div_nonneg (mul_nonneg (by linarith) hx) (by linarith)
    linarith
  have hW0 : 0 < Wc := lt_of_lt_of_le hb0 hbW
  have hB1 : (1 / B) ≠ 0 := by positivity
  -- the key: `(λ/λ')^B ≤ W`
  have hkey : (lam / lam') ^ B ≤ Wc := by
    rcases hfail with hge | ⟨hlt, hf⟩
    · calc (lam / lam') ^ B ≤ (lam / Gg) ^ B :=
            Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hlam.le hG hge) hB.le
        _ = b := rfl
        _ ≤ Wc := hbW
    · set P := lam ^ B with hP
      set P' := lam' ^ B with hP'
      set Q := Gg ^ B with hQ
      have hP0 : 0 < P := Real.rpow_pos_of_pos hlam _
      have hP'0 : 0 < P' := Real.rpow_pos_of_pos hlam' _
      have hQ0 : 0 < Q := Real.rpow_pos_of_pos hG _
      have hPQ : P < Q := Real.rpow_lt_rpow hlam.le hlamG hB
      have hP'Q : P' < Q := Real.rpow_lt_rpow hlam'.le hlt hB
      have hbPQ : b = P / Q := Real.div_rpow hlam.le hG.le B
      rw [Real.rpow_neg hlam.le, Real.rpow_neg hG.le, ← hP, ← hQ] at hf
      rw [Real.rpow_neg hlam'.le, ← hP'] at hf
      have hD1 : 0 < P⁻¹ - Q⁻¹ := sub_pos.2 (inv_strictAnti₀ hP0 hPQ)
      have hD2 : 0 < P'⁻¹ - Q⁻¹ := sub_pos.2 (inv_strictAnti₀ hP'0 hP'Q)
      rw [mul_div_assoc', div_lt_div_iff₀ hD1 hD2] at hf
      have hf' : (1 - c) * (P'⁻¹ - Q⁻¹) < x * (P⁻¹ - Q⁻¹) := by
        have h1 : (1 - c) * m * (P'⁻¹ - Q⁻¹) < x * m * (P⁻¹ - Q⁻¹) := hf
        nlinarith
      rw [Real.div_rpow hlam.le hlam'.le, ← hP, ← hP', hWdef, hbPQ]
      have hc' : 0 < 1 - c := by linarith
      rw [show P / Q + (1 - P / Q) * x / (1 - c) = P / Q + P * (x * (P⁻¹ - Q⁻¹)) / (1 - c) by
        field_simp]
      have h2 : P * ((1 - c) * (P'⁻¹ - Q⁻¹)) / (1 - c) ≤ P * (x * (P⁻¹ - Q⁻¹)) / (1 - c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf'.le hP0.le) hc'.le
      have h3 : P * ((1 - c) * (P'⁻¹ - Q⁻¹)) / (1 - c) = P / P' - P / Q := by field_simp
      linarith
  -- invert: `λ'/λ ≥ W^{-1/B}`
  have hroot : lam / lam' ≤ Wc ^ (1 / B) := by
    have := Real.rpow_le_rpow (by positivity) hkey (by positivity : (0 : ℝ) ≤ 1 / B)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hB.ne', Real.rpow_one] at this
  have hinv : Wc ^ (-(1 / B)) ≤ lam' / lam := by
    rw [Real.rpow_neg hW0.le]
    have : (lam / lam')⁻¹ = lam' / lam := inv_div lam lam'
    rw [← this]
    exact inv_anti₀ (by positivity) hroot
  have haa : 1 - Kf * Gg ≤ a' / a := by rw [le_div_iff₀ ha]; exact ha'
  calc (1 - Kf * Gg) * Wc ^ (-(1 / B)) ≤ a' / a * (lam' / lam) :=
        mul_le_mul haa hinv (Real.rpow_nonneg hW0.le _) (le_trans hKG haa)
    _ = lam' * a' / (lam * a) := by field_simp

/-- (sec2-fail-lb), second inequality: `(b + σx/(1-c))^{-p} ≥ (1-c)^p (b + σx)^{-p}` for `0 ≤ c < 1`,
`0 < b`, `0 ≤ σ`, `0 ≤ x`, `p > 0`. -/
theorem fail_lb_weak {b σ x c p : ℝ} (hb : 0 < b) (hσ : 0 ≤ σ) (hx : 0 ≤ x) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hp : 0 < p) : (1 - c) ^ p * (b + σ * x) ^ (-p) ≤ (b + σ * x / (1 - c)) ^ (-p) := by
  have hc' : 0 < 1 - c := by linarith
  have hw : 0 < b + σ * x := by positivity
  have hle : b + σ * x / (1 - c) ≤ (b + σ * x) / (1 - c) := by
    rw [le_div_iff₀ hc', add_mul, div_mul_cancel₀ _ hc'.ne']
    nlinarith [mul_nonneg hσ hx]
  have h1 : ((b + σ * x) / (1 - c)) ^ (-p) ≤ (b + σ * x / (1 - c)) ^ (-p) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hle hp.le)
  calc (1 - c) ^ p * (b + σ * x) ^ (-p) = ((b + σ * x) / (1 - c)) ^ (-p) := by
        rw [Real.div_rpow hw.le hc'.le, Real.rpow_neg hc'.le, div_inv_eq_mul, mul_comm]
    _ ≤ _ := h1

/-- Summation by parts: `∑_{i<k} z_{i+1}(X_{i+1} - X_i) = z_k X_k - z_0 X_0 - ∑_{i<k} (z_{i+1} - z_i) X_i`. -/
theorem sum_by_parts (z X : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, z (i + 1) * (X (i + 1) - X i) =
      z k * X k - z 0 * X 0 - ∑ i ∈ Finset.range k, (z (i + 1) - z i) * X i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- The summation of Step 4 (lines 636-645). Let `n ≥ 1`, `X̃_i > 0`, deterministic weights `0 = z_0 < z_1 < ...
< z_n = λ`, values `K_i = K(z_i) > 0`, and suppose (sec2-path-step) with error `e`:
`z_{i+1}(X̃_{i+1} - X̃_i) + (U_{i+1} - U_i) ≥ Δ(K_{i+1} X̃_i^{-p} - e)`, and `(z_{i+1} - z_i) K_{i+1}^{1/p} ≥ A/n`
(this is `A(z_{i+1}) - A(z_i) = A(λ)/n` with `K` increasing, `B = 1/p`). Then
`λ X̃_n + U_n - U_0 ≥ (p+1) p^{-q_*} (nΔ)^{ν_*} A^{q_*} - nΔe`. -/
theorem path_sum {n : ℕ} (hn : 1 ≤ n) {p Δ e lam A : ℝ} (hp : 0 < p) (hΔ : 0 < Δ) (hA : 0 < A)
    {Xt Uq z Kz : ℕ → ℝ} (hX : ∀ i, 0 < Xt i) (hz0 : z 0 = 0) (hzn : z n = lam)
    (hzmono : ∀ i < n, z i < z (i + 1)) (hK : ∀ i < n, 0 < Kz (i + 1))
    (hstep : ∀ i < n, Δ * (Kz (i + 1) * Xt i ^ (-p) - e) ≤ z (i + 1) * (Xt (i + 1) - Xt i) + (Uq (i + 1) - Uq i))
    (hinc : ∀ i < n, A / n ≤ (z (i + 1) - z i) * Kz (i + 1) ^ (1 / p)) :
    (p + 1) * p ^ (-(p / (p + 1))) * ((n : ℝ) * Δ) ^ (1 / (p + 1)) * A ^ (p / (p + 1)) - n * Δ * e ≤
      lam * Xt n + Uq n - Uq 0 := by
  have hp1 : 0 < p + 1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Ap := (p + 1) * p ^ (-(p / (p + 1))) with hApdef
  have hAp0 : 0 < Ap := by positivity
  -- each summand
  have hterm : ∀ i < n, Ap * Δ ^ (1 / (p + 1)) * (A / n) ^ (p / (p + 1)) ≤
      (z (i + 1) - z i) * Xt i + Δ * Kz (i + 1) * Xt i ^ (-p) := by
    intro i hi
    have hdz : 0 < z (i + 1) - z i := sub_pos.2 (hzmono i hi)
    have hKi := hK i hi
    have hmin := min_rpow hp hdz (mul_pos hΔ hKi) (hX i)
    -- `(z_{i+1}-z_i)^{q_*} (ΔK)^{ν_*} = Δ^{ν_*} ((z_{i+1}-z_i) K^{1/p})^{q_*}`
    have hrw : (z (i + 1) - z i) ^ (p / (p + 1)) * (Δ * Kz (i + 1)) ^ (1 / (p + 1)) =
        Δ ^ (1 / (p + 1)) * ((z (i + 1) - z i) * Kz (i + 1) ^ (1 / p)) ^ (p / (p + 1)) := by
      rw [Real.mul_rpow hΔ.le hKi.le, Real.mul_rpow hdz.le (Real.rpow_nonneg hKi.le _),
        ← Real.rpow_mul hKi.le, show 1 / p * (p / (p + 1)) = 1 / (p + 1) by field_simp]
      ring
    have hmono : (A / n) ^ (p / (p + 1)) ≤ ((z (i + 1) - z i) * Kz (i + 1) ^ (1 / p)) ^ (p / (p + 1)) :=
      Real.rpow_le_rpow (by positivity) (hinc i hi) (by positivity)
    calc Ap * Δ ^ (1 / (p + 1)) * (A / n) ^ (p / (p + 1))
        ≤ Ap * Δ ^ (1 / (p + 1)) * ((z (i + 1) - z i) * Kz (i + 1) ^ (1 / p)) ^ (p / (p + 1)) := by
          gcongr
      _ = Ap * ((z (i + 1) - z i) ^ (p / (p + 1)) * (Δ * Kz (i + 1)) ^ (1 / (p + 1))) := by
          rw [hrw]; ring
      _ ≤ (z (i + 1) - z i) * Xt i + Δ * Kz (i + 1) * Xt i ^ (-p) := by
          rw [hApdef]; linarith [hmin]
  -- sum the steps
  have hsum_step : ∑ i ∈ Finset.range n, Δ * (Kz (i + 1) * Xt i ^ (-p) - e) ≤
      ∑ i ∈ Finset.range n, (z (i + 1) * (Xt (i + 1) - Xt i) + (Uq (i + 1) - Uq i)) :=
    Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.1 hi)
  rw [Finset.sum_add_distrib, sum_by_parts, Finset.sum_range_sub (fun i => Uq i), hz0, hzn] at hsum_step
  have hsum_term : ∑ i ∈ Finset.range n, Ap * Δ ^ (1 / (p + 1)) * (A / n) ^ (p / (p + 1)) ≤
      ∑ i ∈ Finset.range n, ((z (i + 1) - z i) * Xt i + Δ * Kz (i + 1) * Xt i ^ (-p)) :=
    Finset.sum_le_sum fun i hi => hterm i (Finset.mem_range.1 hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hsum_term
  have hexp : ∑ i ∈ Finset.range n, Δ * (Kz (i + 1) * Xt i ^ (-p) - e) =
      ∑ i ∈ Finset.range n, Δ * Kz (i + 1) * Xt i ^ (-p) - n * Δ * e := by
    rw [show (fun i => Δ * (Kz (i + 1) * Xt i ^ (-p) - e)) =
      fun i => Δ * Kz (i + 1) * Xt i ^ (-p) - Δ * e by funext i; ring, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hexp] at hsum_step
  -- `n (A/n)^{q_*} Δ^{ν_*} = (nΔ)^{ν_*} A^{q_*}`
  have hnn : (n : ℝ) * (Ap * Δ ^ (1 / (p + 1)) * (A / n) ^ (p / (p + 1))) =
      Ap * ((n : ℝ) * Δ) ^ (1 / (p + 1)) * A ^ (p / (p + 1)) := by
    rw [Real.div_rpow hA.le hn0.le, Real.mul_rpow hn0.le hΔ.le]
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 / (p + 1)) * (n : ℝ) ^ (p / (p + 1)) := by
      rw [← Real.rpow_add hn0, show 1 / (p + 1) + p / (p + 1) = 1 by field_simp; ring, Real.rpow_one]
    have hpos : 0 < (n : ℝ) ^ (p / (p + 1)) := Real.rpow_pos_of_pos hn0 _
    calc (n : ℝ) * (Ap * Δ ^ (1 / (p + 1)) * (A ^ (p / (p + 1)) / (n : ℝ) ^ (p / (p + 1))))
        = ((n : ℝ) ^ (1 / (p + 1)) * (n : ℝ) ^ (p / (p + 1))) *
            (Ap * Δ ^ (1 / (p + 1)) * (A ^ (p / (p + 1)) / (n : ℝ) ^ (p / (p + 1)))) := by
          rw [← hsplit]
      _ = Ap * ((n : ℝ) ^ (1 / (p + 1)) * Δ ^ (1 / (p + 1))) * A ^ (p / (p + 1)) := by
          field_simp
  rw [← hnn]
  linarith


/-- `W^{p+1}/(1+λ)^p = C r ((r I_1)^{q_*} + ((1-r) I_2)^{q_*})^{p+1}` for `λ = r/(1-r)`. -/
theorem dual_rhs_eq {p C r I₁ I₂ : ℝ} (hp : 0 < p) (hC : 0 < C) (hr : 0 < r) (hr1 : r < 1)
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) :
    ((r / (1 - r) * (C * r) ^ (1 / p) * I₁) ^ (p / (p + 1)) +
        r / (1 - r) * ((r / (1 - r))⁻¹ * (C * (1 - r)) ^ (1 / p) * I₂) ^ (p / (p + 1))) ^ (p + 1) /
      (1 + r / (1 - r)) ^ p =
    C * r * ((r * I₁) ^ (p / (p + 1)) + ((1 - r) * I₂) ^ (p / (p + 1))) ^ (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  set q := p / (p + 1) with hq
  set ν := 1 / (p + 1) with hν
  have hBq : 1 / p * q = ν := by rw [hq, hν]; field_simp
  have hqν : q + ν = 1 := by rw [hq, hν]; field_simp
  set S := (r * I₁) ^ q + ((1 - r) * I₂) ^ q with hS
  have hS0 : 0 < S := by positivity
  -- first term
  have hT1 : (r / (1 - r) * (C * r) ^ (1 / p) * I₁) ^ q =
      C ^ ν * r ^ ν * ((1 - r) ^ q)⁻¹ * (r * I₁) ^ q := by
    rw [Real.mul_rpow (by positivity) hI₁.le, Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow hr.le h1r.le, ← Real.rpow_mul (by positivity), hBq, Real.mul_rpow hC.le hr.le,
      Real.mul_rpow hr.le hI₁.le]
    field_simp
  -- second term
  have hT2 : r / (1 - r) * ((r / (1 - r))⁻¹ * (C * (1 - r)) ^ (1 / p) * I₂) ^ q =
      C ^ ν * r ^ ν * ((1 - r) ^ q)⁻¹ * ((1 - r) * I₂) ^ q := by
    rw [Real.mul_rpow (by positivity) hI₂.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), hBq, Real.mul_rpow hC.le h1r.le, Real.mul_rpow h1r.le hI₂.le,
      Real.inv_rpow (by positivity), Real.div_rpow hr.le h1r.le]
    have hlam : r / (1 - r) = r ^ q * r ^ ν / ((1 - r) ^ q * (1 - r) ^ ν) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add h1r, hqν, Real.rpow_one, Real.rpow_one]
    rw [hlam]
    have : 0 < r ^ q := Real.rpow_pos_of_pos hr _
    have : 0 < (1 - r) ^ q := Real.rpow_pos_of_pos h1r _
    have : 0 < (1 - r) ^ ν := Real.rpow_pos_of_pos h1r _
    field_simp
  have hW : (r / (1 - r) * (C * r) ^ (1 / p) * I₁) ^ q +
      r / (1 - r) * ((r / (1 - r))⁻¹ * (C * (1 - r)) ^ (1 / p) * I₂) ^ q =
      C ^ ν * r ^ ν * ((1 - r) ^ q)⁻¹ * S := by
    rw [hT1, hT2, hS]; ring
  rw [hW]
  have hpow : (C ^ ν * r ^ ν * ((1 - r) ^ q)⁻¹ * S) ^ (p + 1) =
      C * r * ((1 - r) ^ p)⁻¹ * S ^ (p + 1) := by
    have e1 : (C ^ ν) ^ (p + 1) = C := by
      rw [← Real.rpow_mul hC.le, hν, show 1 / (p + 1) * (p + 1) = 1 by field_simp, Real.rpow_one]
    have e2 : (r ^ ν) ^ (p + 1) = r := by
      rw [← Real.rpow_mul hr.le, hν, show 1 / (p + 1) * (p + 1) = 1 by field_simp, Real.rpow_one]
    have e3 : (((1 - r) ^ q)⁻¹) ^ (p + 1) = ((1 - r) ^ p)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul h1r.le, hq,
        show p / (p + 1) * (p + 1) = p by field_simp]
    rw [Real.mul_rpow (by positivity) hS0.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), e1, e2, e3]
  have hden : (1 + r / (1 - r)) ^ p = ((1 - r) ^ p)⁻¹ := by
    rw [show 1 + r / (1 - r) = (1 - r)⁻¹ by field_simp; ring, Real.inv_rpow h1r.le]
  rw [hpow, hden]
  have : 0 < (1 - r) ^ p := Real.rpow_pos_of_pos h1r _
  field_simp

/-- (sec2-dual-ineq) implies (sec2-R-bound): if `λD + E ≥ W^{p+1}/(1+λ)^p` with `λ = r/(1-r)` and the forms of
`A(λ)`, `A(1/λ)` above, then `D/(1-r) + E/r ≥ C R(r)`. -/
theorem rbound_of_dual {p C r I₁ I₂ D E : ℝ} (hp : 0 < p) (hC : 0 < C) (hr : 0 < r) (hr1 : r < 1)
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂)
    (hdual : ((r / (1 - r) * (C * r) ^ (1 / p) * I₁) ^ (p / (p + 1)) +
        r / (1 - r) * ((r / (1 - r))⁻¹ * (C * (1 - r)) ^ (1 / p) * I₂) ^ (p / (p + 1))) ^ (p + 1) /
      (1 + r / (1 - r)) ^ p ≤ r / (1 - r) * D + E) :
    C * ((r * I₁) ^ (p / (p + 1)) + ((1 - r) * I₂) ^ (p / (p + 1))) ^ (p + 1) ≤ D / (1 - r) + E / r := by
  rw [dual_rhs_eq hp hC hr hr1 hI₁ hI₂] at hdual
  have h1r : 0 < 1 - r := by linarith
  have e : r / (1 - r) * D + E = r * (D / (1 - r) + E / r) := by field_simp
  rw [e] at hdual
  refine le_of_mul_le_mul_left ?_ hr
  calc r * (C * ((r * I₁) ^ (p / (p + 1)) + ((1 - r) * I₂) ^ (p / (p + 1))) ^ (p + 1))
      = C * r * ((r * I₁) ^ (p / (p + 1)) + ((1 - r) * I₂) ^ (p / (p + 1))) ^ (p + 1) := by ring
    _ ≤ _ := hdual


end LeanProofs.FinAnalysis.LC
