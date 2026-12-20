import LeanProofs.Common.CapReductionRun


namespace LeanProofs.CapReduction

theorem rpow_inv_rpow_ge {x τ : ℝ} (hx : 1 ≤ x) (hτ : 0 < τ) : x ≤ (max 2 (x ^ (1 / τ))) ^ τ := by
  have h1 : x ^ (1 / τ) ≤ max 2 (x ^ (1 / τ)) := le_max_right _ _
  have h2 := Real.rpow_le_rpow (by positivity) h1 hτ.le
  rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hτ.ne', Real.rpow_one] at h2

theorem capCond_exists (τ vstar : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hv0 : 0 < vstar) (hv1 : vstar ≤ 1)
    (C9of Cζof Csof : ℝ → ℝ) (hCζ : ∀ x, 1 ≤ Cζof x) (hCs : ∀ x, 1 ≤ Csof x) (thr : ℝ → ℝ → ℝ → ℝ) :
    ∃ (J : ℕ) (δ0 ζ : ℝ), 0 < δ0 ∧ 0 < ζ ∧ ∃ s0 : ℝ, 0 < s0 ∧ ∃ K : ℝ, ∃ B0 : ℝ, thr ζ s0 K ≤ B0 ∧
      ∃ U0 : ℝ, ∀ U : ℝ, U0 ≤ U → ∀ vA : ℝ,
        CapCond ⟨τ, U, J, vstar, δ0, ζ, s0, K, B0, C9of δ0, Csof s0, Cζof ζ, vA⟩ := by
  -- J
  set J : ℕ := ⌊1 / τ⌋₊ + 1 with hJ
  have hJ1 : 1 ≤ J := by omega
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hJτ : 1 < (J : ℝ) * τ := by
    have h := Nat.lt_floor_add_one (1 / τ)
    have : (1 : ℝ) / τ < J := by rw [hJ]; push_cast; exact h
    rwa [div_lt_iff₀ hτ0] at this
  -- δ0, ζ
  set δ0 : ℝ := vstar / (4 * J) with hδ0
  have hδ0pos : 0 < δ0 := by positivity
  set ζ : ℝ := 1 / (40 * 2 ^ J) with hζ
  have hζpos : 0 < ζ := by positivity
  -- s0
  set r : ℝ := max 2 (Cζof ζ ^ (1 / τ)) with hr
  have hr2 : 2 ≤ r := le_max_left _ _
  set s0 : ℝ := ζ / r with hs0
  have hs0pos : 0 < s0 := by positivity
  -- K
  set q : ℝ := max 2 (Csof s0 ^ (1 / τ)) with hq
  have hq2 : 2 ≤ q := le_max_left _ _
  set B0 : ℝ := max (max 1 (C9of δ0)) (max (4 * vstar / s0) (max (vstar / ζ) (thr ζ s0 (2 * q))))
    with hB0
  have hB1 : 1 ≤ B0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : C9of δ0 ≤ B0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB3 : 4 * vstar / s0 ≤ B0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB4 : vstar / ζ ≤ B0 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hB5 : thr ζ s0 (2 * q) ≤ B0 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have he : 0 < (J : ℝ) * τ - 1 := by linarith
  refine ⟨J, δ0, ζ, hδ0pos, hζpos, s0, hs0pos, 2 * q, B0, hB5,
    max 1 ((4 / vstar) ^ (1 / ((J : ℝ) * τ - 1))), ?_⟩
  intro U hU vA
  have hU1 : 1 ≤ U := le_trans (le_max_left _ _) hU
  have hU0 : 0 < U := by linarith
  refine ⟨hτ0, hτ1, hU1, hJ1, hv0, hv1, ?_, hδ0pos.le, ?_, hζpos, ?_, hs0pos, ?_, ?_, by linarith,
    hCs s0, ?_, hB1, hB2, ?_, ?_⟩
  · -- U^(1 - Jτ) ≤ v_*/4
    show U ^ (1 - (J : ℝ) * τ) ≤ vstar / 4
    have h1 : (4 / vstar) ^ (1 / ((J : ℝ) * τ - 1)) ≤ U := le_trans (le_max_right _ _) hU
    have h2 := Real.rpow_le_rpow (by positivity) h1 he.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at h2
    have h3 : U ^ (1 - (J : ℝ) * τ) = (U ^ ((J : ℝ) * τ - 1))⁻¹ := by
      rw [← Real.rpow_neg hU0.le]; congr 1; ring
    rw [h3]
    have h4 : (U ^ ((J : ℝ) * τ - 1))⁻¹ ≤ (4 / vstar)⁻¹ := inv_anti₀ (by positivity) h2
    have h5 : (4 / vstar)⁻¹ = vstar / 4 := by rw [inv_div]
    linarith
  · show (J : ℝ) * δ0 ≤ vstar / 4
    rw [hδ0]; apply le_of_eq; field_simp
  · show 4 * ζ * (2 ^ J - 1) ≤ 1 / 10
    have h2J : (0 : ℝ) < 2 ^ J := by positivity
    have e : 4 * ζ * 2 ^ J = 1 / 10 := by rw [hζ]; field_simp; ring
    nlinarith
  · show 2 * s0 ≤ ζ
    rw [hs0, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  · show Cζof ζ ≤ (ζ / s0) ^ τ
    have e : ζ / s0 = r := by rw [hs0]; field_simp
    rw [e]; exact rpow_inv_rpow_ge (hCζ ζ) hτ0
  · show Csof s0 ≤ (2 * q / 2) ^ τ
    have e : 2 * q / 2 = q := by ring
    rw [e]; exact rpow_inv_rpow_ge (hCs s0) hτ0
  · show vstar ≤ s0 * B0 / 4
    rw [div_le_iff₀ hs0pos] at hB3; linarith
  · show vstar ≤ ζ * B0
    rw [div_le_iff₀ hζpos] at hB4; linarith

end LeanProofs.CapReduction
