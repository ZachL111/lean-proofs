import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarInvariants

/-!
# repeated-smoothing, Lemma 4: the accounting along every run (l.547-564)

`l4_account`: for every run consisting of steps of Part 1 followed (from a state with `t/a ≤ G/2`) by steps
of Part 2, from an admissible input: the cap never increases, the energy keeps the stated fraction, the
budget stays within the stated product, the index and the number of host changes grow by one per step at
most, and the numbers of steps satisfy the two geometric constraints that bound them.
`l4_exit_energy`: the two exits give energy at least `(1-η)v_in`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.IterScalar

theorem l4_account {P : L4Par} (hC : L4Cond P) {κ Ca : ℝ} (hκ0 : 0 < κ)
    (hμκ : muC P.ξ ≤ P.η * κ / 10) {s0 : L4State} (h0 : L4Start κ Ca s0) {n1 n2 : ℕ}
    {s1 s : L4State} (r1 : Run (Coarse P) n1 s0 s1) (hsw : n2 = 0 ∨ s1.t ≤ P.G / 2 * s1.a)
    (r2 : Run (Fine P) n2 s1 s) :
    s.a ≤ s0.a ∧ s.v ≤ s.a ∧
    (1 - 2 * P.G) ^ n2 * ((1 - P.G) * ((1 - P.η / 10) * s0.v)) ≤ s.v ∧
    1 ≤ s.m ∧ s.m ≤ K2c P * (K1c P Ca ^ n1 * s0.m) * max 1 ((s0.a / P.T) ^ P.ϑ) ∧
    s.idx ≤ s0.idx + n1 + n2 ∧ s.host ≤ s0.host + n1 + n2 ∧
    (1 ≤ n1 → P.G / 2 * ((1 - P.η / 10) * κ * s0.a) ≤ (1 - P.ξ) ^ (n1 - 1) * s0.a) ∧
    (1 ≤ n2 → ((s0.a / P.T) ^ P.ϑ)⁻¹ ≤ (1 - cStar P.ϑ) ^ (n2 - 1) * (K1c P Ca ^ n1 * s0.m)) ∧
    (1 ≤ n2 → s.t < P.G * s.a) := by
  obtain ⟨⟨ha1, ht1, htt1, hQ1, hm1⟩, hn1, hmK, hidx1, hhost1⟩ := coarse_run hC.coarse hκ0 h0 r1
  obtain ⟨hμ0, _⟩ := muC_spec hC.ξ_pos hC.ξ_le
  have hϑ := hC.ϑ_gt
  have hϑ0 : 0 < P.ϑ := by linarith
  have hG := hC.G_pos
  have hG1 : P.G < 1 / 48 := lt_of_le_of_lt hC.G_le (GStar_lt hϑ)
  have hη := hC.η_pos
  have hη1 := hC.η_le
  have hT0 : 0 < P.T := by linarith [hC.T_ge]
  have ha0 := h0.a_pos
  have hv0 : 0 < s0.v := lt_of_lt_of_le (mul_pos hκ0 ha0) h0.v_ge
  have ht0 : 0 ≤ s0.t := by unfold L4State.t; linarith [h0.v_le]
  have ht0a : s0.t ≤ s0.a := by unfold L4State.t; linarith
  have hm0 : 0 < s0.m := by linarith [h0.m_ge]
  have hCa0 : 0 ≤ Ca := by
    by_contra hneg; push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hm0
    linarith [h0.a_le]
  have hK1 := K1c_ge hC.coarse hCa0
  have hK2 := K2c_ge hC
  -- energy after Part 1
  have hμa : muC P.ξ * s0.t ≤ P.η / 10 * s0.v := by
    have e1 : muC P.ξ * s0.t ≤ muC P.ξ * s0.a := mul_le_mul_of_nonneg_left ht0a hμ0
    have e2 : muC P.ξ * s0.a ≤ P.η * κ / 10 * s0.a := mul_le_mul_of_nonneg_right hμκ ha0.le
    have e3 : P.η / 10 * (κ * s0.a) ≤ P.η / 10 * s0.v :=
      mul_le_mul_of_nonneg_left h0.v_ge (by positivity)
    have e4 : P.η * κ / 10 * s0.a = P.η / 10 * (κ * s0.a) := by ring
    linarith
  have hE : (1 - P.η / 10) * s0.v ≤ s1.v := by
    have : 0 ≤ muC P.ξ * s1.t := mul_nonneg hμ0 ht1
    linarith
  have hEpos : 0 < (1 - P.η / 10) * s0.v := mul_pos (by linarith) hv0
  have hv1a : s1.v ≤ s1.a := by unfold L4State.t at ht1; linarith
  have ha1pos : 0 < s1.a := by linarith
  have hM1 : 0 ≤ K1c P Ca ^ n1 * s0.m := by positivity
  have hmax1 : (1 : ℝ) ≤ max 1 ((s0.a / P.T) ^ P.ϑ) := le_max_left _ _
  have hm1' : 1 ≤ s1.m := h0.m_ge.trans hm1
  -- bound on n1
  have hn1' : 1 ≤ n1 → P.G / 2 * ((1 - P.η / 10) * κ * s0.a) ≤ (1 - P.ξ) ^ (n1 - 1) * s0.a := by
    intro h
    have e1 := hn1 h
    have e2 : (1 - P.η / 10) * κ * s0.a ≤ s0.v - muC P.ξ * s0.t := by
      have : (1 - P.η / 10) * (κ * s0.a) ≤ (1 - P.η / 10) * s0.v :=
        mul_le_mul_of_nonneg_left h0.v_ge (by linarith)
      linarith
    have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ P.G / 2)
    have e4 : (1 - P.ξ) ^ (n1 - 1) * s0.t ≤ (1 - P.ξ) ^ (n1 - 1) * s0.a :=
      mul_le_mul_of_nonneg_left ht0a (pow_nonneg (by linarith [hC.ξ_le]) _)
    linarith
  rcases hsw with hz | hsw
  · subst hz
    have hs : s = s1 := r2.zero_eq
    subst hs
    refine ⟨ha1, hv1a, ?_, hm1', ?_, by omega, by omega, hn1', by intro h; omega, by intro h; omega⟩
    · simp only [pow_zero, one_mul]
      nlinarith
    · calc s.m ≤ K1c P Ca ^ n1 * s0.m := hmK
        _ ≤ K2c P * (K1c P Ca ^ n1 * s0.m) := le_mul_of_one_le_left hM1 hK2
        _ ≤ K2c P * (K1c P Ca ^ n1 * s0.m) * max 1 ((s0.a / P.T) ^ P.ϑ) :=
            le_mul_of_one_le_right (by positivity) hmax1
  · have htG1 : s1.t < P.G * s1.a := by
      have : 0 < P.G / 2 * s1.a := by positivity
      linarith
    obtain ⟨⟨hsa, hsa1, hst, hstG, hsm, hΨ, hsmax⟩, hmin, hlow, hidx2, hhost2⟩ :=
      fine_run hC ha1pos ht1 htG1 hm1' r2
    have hΨ1 : psiPot P.ϑ P.G s1.m s1.a s1.t ≤ s1.m :=
      psiPot_entry hϑ0 hG (by linarith) (by linarith) ht1 hsw
    have hΨ1nn : 0 ≤ psiPot P.ϑ P.G s1.m s1.a s1.t := psiPot_nonneg hG (by linarith) ht1 htG1.le
    have hZ1pos : 0 < (s1.a / P.T) ^ P.ϑ := Real.rpow_pos_of_pos (by positivity) _
    have hZ10 : (s1.a / P.T) ^ P.ϑ ≤ (s0.a / P.T) ^ P.ϑ :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ha1 hT0.le) hϑ0.le
    have hZmax : (s1.a / P.T) ^ P.ϑ ≤ max 1 ((s0.a / P.T) ^ P.ϑ) := hZ10.trans (le_max_right _ _)
    have hpow : 0 ≤ (1 - 2 * P.G) ^ n2 := pow_nonneg (by linarith) _
    refine ⟨hsa1.trans ha1, by unfold L4State.t at hst; linarith, ?_, hsm, ?_, by omega, by omega,
      hn1', ?_, fun _ => hstG⟩
    · -- energy
      have e1 : (1 - P.G) * s.a ≤ s.v := by unfold L4State.t at hstG; linarith
      have e2 : (1 - P.G) * ((1 - 2 * P.G) ^ n2 * s1.a) ≤ (1 - P.G) * s.a :=
        mul_le_mul_of_nonneg_left hlow (by linarith)
      have e3 : (1 - 2 * P.G) ^ n2 * ((1 - P.G) * ((1 - P.η / 10) * s0.v))
          ≤ (1 - 2 * P.G) ^ n2 * ((1 - P.G) * s1.a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE.trans hv1a) (by linarith)) hpow
      have e4 : (1 - 2 * P.G) ^ n2 * ((1 - P.G) * s1.a) = (1 - P.G) * ((1 - 2 * P.G) ^ n2 * s1.a) := by
        ring
      linarith
    · -- budget
      have hs1M : s1.m ≤ K1c P Ca ^ n1 * s0.m := hmK
      have b1 : s1.m ≤ K2c P * (K1c P Ca ^ n1 * s0.m) * max 1 ((s0.a / P.T) ^ P.ϑ) :=
        calc s1.m ≤ K1c P Ca ^ n1 * s0.m := hmK
          _ ≤ K2c P * (K1c P Ca ^ n1 * s0.m) := le_mul_of_one_le_left hM1 hK2
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hmax1
      have b2 : K2c P * (psiPot P.ϑ P.G s1.m s1.a s1.t * (s1.a / P.T) ^ P.ϑ)
          ≤ K2c P * (K1c P Ca ^ n1 * s0.m) * max 1 ((s0.a / P.T) ^ P.ϑ) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul (hΨ1.trans hs1M) hZmax hZ1pos.le hM1
      exact hsmax.trans (max_le b1 b2)
    · -- bound on n2
      intro h
      have e1 := hmin h
      have e2 : ((s0.a / P.T) ^ P.ϑ)⁻¹ ≤ ((s1.a / P.T) ^ P.ϑ)⁻¹ := inv_anti₀ hZ1pos hZ10
      have e3 : (1 - cStar P.ϑ) ^ (n2 - 1) * psiPot P.ϑ P.G s1.m s1.a s1.t
          ≤ (1 - cStar P.ϑ) ^ (n2 - 1) * (K1c P Ca ^ n1 * s0.m) :=
        mul_le_mul_of_nonneg_left (hΨ1.trans hmK)
          (pow_nonneg (by linarith [cStar_lt hϑ]) _)
      linarith

/-- The two exits (l.392-408): at `t ≤ T` the output energy is at least `v - log 2`; at the second exit
(`v ≥ a/2`, `m ≤ ηa/100`) it is at least `v - 2m - log 4`. If `v ≥ (1 - η/2) v_in` and `v_in ≥ 4/η`, both are
at least `(1-η) v_in`. -/
theorem l4_exit_energy {η vin a v m : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hvin : 4 / η ≤ vin)
    (hv : (1 - η / 2) * vin ≤ v) :
    (1 - η) * vin ≤ v - Real.log 2 ∧
    (a / 2 ≤ v → m ≤ η * a / 100 → (1 - η) * vin ≤ v - 2 * m - Real.log 4) := by
  have h3 : 4 ≤ η * vin := by rwa [div_le_iff₀ hη0, mul_comm] at hvin
  have h2 := l4_log_two_le_one
  have hvin0 : 0 < vin := by
    by_contra hneg; push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hη0.le hneg
    linarith
  refine ⟨by nlinarith, ?_⟩
  intro hav hm
  have h4 : Real.log 4 ≤ 1.4 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have e1 : η * a ≤ η * (2 * v) := mul_le_mul_of_nonneg_left (by linarith) hη0.le
  have e2 : (1 - η / 25) * ((1 - η / 2) * vin) ≤ (1 - η / 25) * v :=
    mul_le_mul_of_nonneg_left hv (by linarith)
  have e3 : 0 ≤ η * η * vin := by positivity
  nlinarith

end LeanProofs.E142.RepeatedSmoothing
