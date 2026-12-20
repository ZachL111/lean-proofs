import LeanProofs.Common.IncrRPIncrementHighScalar


/-!
# replica-permutation, Lemma 2.4, Step 6: the accounting along every run (l.660-665)

`rp_account`: for every run consisting of steps of Step 2 (`RepeatedSmoothing.Coarse`, with the same `G`
and threshold `T`) followed, from a state with `t/a ≤ G/2`, by groups of the contraction phase: the cap never
increases, the energy keeps the stated fraction, every boundary budget stays within the stated product, the
index and the host counter grow by at most `K` per group, and the numbers of steps and groups satisfy the
two geometric constraints that bound them.
-/

namespace LeanProofs.IncrRP

open LeanProofs.IterScalar
open LeanProofs.IncrRS

theorem rp_account {PC : L4Par} (hCC : CoarseCond PC) {P : RPPar} (hC : RPCond P)
    (hGeq : PC.G = P.G) (hTeq : PC.T = P.T) {κ Ca : ℝ} (hκ0 : 0 < κ)
    (hμκ : muC PC.ξ ≤ P.η * κ / 10) {s0 : L4State} (h0 : L4Start κ Ca s0) {n1 n2 : ℕ}
    {s1 s : L4State} (r1 : Run (Coarse PC) n1 s0 s1) (hsw : n2 = 0 ∨ s1.t ≤ P.G / 2 * s1.a)
    (r2 : Run (Group P) n2 s1 s) :
    s.a ≤ s0.a ∧ s.v ≤ s.a ∧
    (1 - P.K * P.G) ^ n2 * ((1 - P.G) * ((1 - P.η / 10) * s0.v)) ≤ s.v ∧
    1 ≤ s.m ∧
    s.m ≤ P.K * (K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1)) * max 1 ((s0.a / P.T) ^ P.B) ∧
    s.idx ≤ s0.idx + n1 + n2 * P.K ∧ s.host ≤ s0.host + n1 + n2 * P.K ∧
    (1 ≤ n1 → P.G / 2 * ((1 - P.η / 10) * κ * s0.a) ≤ (1 - PC.ξ) ^ (n1 - 1) * s0.a) ∧
    (1 ≤ n2 → ((s0.a / P.T) ^ P.B)⁻¹
      ≤ (1 - P.c) ^ (n2 - 1) * (K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1))) := by
  obtain ⟨⟨ha1, ht1, htt1, hQ1, hm1⟩, hn1, hmK, hidx1, hhost1⟩ := coarse_run hCC hκ0 h0 r1
  obtain ⟨hμ0, _⟩ := muC_spec hCC.ξ_pos hCC.ξ_le
  have hB := hC.B_pos
  have hG := hC.G_pos
  have hη := hC.η_pos
  have hη1 := hC.η_le
  have hT0 : 0 < P.T := by linarith [hC.T0_gt, hC.T_ge]
  have hK1r : (1 : ℝ) ≤ P.K := by exact_mod_cast hC.K_pos
  have hKG : (P.K : ℝ) * P.G < 1 / 10 := by
    have := mul_le_mul_of_nonneg_left hC.G_le (by linarith : (0 : ℝ) ≤ P.K)
    linarith [hC.KG0]
  have hG1 : P.G < 1 / 10 := by nlinarith
  have h2B : 1 < (2 : ℝ) ^ P.B := Real.one_lt_rpow (by norm_num) hB
  have h2B2 : (2 : ℝ) ^ P.B ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hC.B_lt.le
    rwa [Real.rpow_one] at this
  have ha0 := h0.a_pos
  have hv0 : 0 < s0.v := lt_of_lt_of_le (mul_pos hκ0 ha0) h0.v_ge
  have ht0 : 0 ≤ s0.t := by unfold L4State.t; linarith [h0.v_le]
  have ht0a : s0.t ≤ s0.a := by unfold L4State.t; linarith
  have hm0 : 0 < s0.m := by linarith [h0.m_ge]
  have hCa0 : 0 ≤ Ca := by
    by_contra hneg; push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hm0
    linarith [h0.a_le]
  have hK1 := K1c_ge hCC hCa0
  have hμa : muC PC.ξ * s0.t ≤ P.η / 10 * s0.v := by
    have e1 : muC PC.ξ * s0.t ≤ muC PC.ξ * s0.a := mul_le_mul_of_nonneg_left ht0a hμ0
    have e2 : muC PC.ξ * s0.a ≤ P.η * κ / 10 * s0.a := mul_le_mul_of_nonneg_right hμκ ha0.le
    have e3 : P.η / 10 * (κ * s0.a) ≤ P.η / 10 * s0.v :=
      mul_le_mul_of_nonneg_left h0.v_ge (by positivity)
    have e4 : P.η * κ / 10 * s0.a = P.η / 10 * (κ * s0.a) := by ring
    linarith
  have hE : (1 - P.η / 10) * s0.v ≤ s1.v := by
    have : 0 ≤ muC PC.ξ * s1.t := mul_nonneg hμ0 ht1
    linarith
  have hEpos : 0 < (1 - P.η / 10) * s0.v := mul_pos (by linarith) hv0
  have hv1a : s1.v ≤ s1.a := by unfold L4State.t at ht1; linarith
  have ha1pos : 0 < s1.a := by linarith
  have hM1 : 0 ≤ K1c PC Ca ^ n1 * s0.m := by positivity
  have hM1' : K1c PC Ca ^ n1 * s0.m ≤ K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hM2 : 0 ≤ K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1) := le_trans hM1 hM1'
  have hmax1 : (1 : ℝ) ≤ max 1 ((s0.a / P.T) ^ P.B) := le_max_left _ _
  have hm1' : 1 ≤ s1.m := h0.m_ge.trans hm1
  have hn1' : 1 ≤ n1 → P.G / 2 * ((1 - P.η / 10) * κ * s0.a) ≤ (1 - PC.ξ) ^ (n1 - 1) * s0.a := by
    intro h
    have e1 := hn1 h
    rw [hGeq] at e1
    have e2 : (1 - P.η / 10) * κ * s0.a ≤ s0.v - muC PC.ξ * s0.t := by
      have : (1 - P.η / 10) * (κ * s0.a) ≤ (1 - P.η / 10) * s0.v :=
        mul_le_mul_of_nonneg_left h0.v_ge (by linarith)
      linarith
    have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ P.G / 2)
    have e4 : (1 - PC.ξ) ^ (n1 - 1) * s0.t ≤ (1 - PC.ξ) ^ (n1 - 1) * s0.a :=
      mul_le_mul_of_nonneg_left ht0a (pow_nonneg (by linarith [hCC.ξ_le]) _)
    linarith
  have hb1 : s1.m ≤ P.K * (K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1))
      * max 1 ((s0.a / P.T) ^ P.B) :=
    calc s1.m ≤ K1c PC Ca ^ n1 * s0.m := hmK
      _ ≤ K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1) := hM1'
      _ ≤ P.K * (K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1)) := le_mul_of_one_le_left hM2 hK1r
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hmax1
  rcases hsw with hz | hsw
  · subst hz
    have hs : s = s1 := r2.zero_eq
    subst hs
    refine ⟨ha1, hv1a, ?_, hm1', hb1, by omega, by omega, hn1', by intro h; omega⟩
    simp only [pow_zero, one_mul]
    nlinarith
  · have htG1 : s1.t < P.G * s1.a := by nlinarith
    obtain ⟨⟨hsa, hsa1, hst, hstG, hsm, hΨ, hsmax⟩, hmin, hlow, hidx2, hhost2⟩ :=
      group_run hC ha1pos ht1 htG1 hm1' r2
    have hΨ1 : psiB P.B P.G s1.m s1.a s1.t ≤ s1.m / ((2 : ℝ) ^ P.B - 1) :=
      psiB_entry hB hG (by linarith) (by linarith) ht1 hsw
    have hΨ1' : psiB P.B P.G s1.m s1.a s1.t ≤ K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1) :=
      hΨ1.trans (div_le_div_of_nonneg_right hmK (by linarith))
    have hZ1pos : 0 < (s1.a / P.T) ^ P.B := Real.rpow_pos_of_pos (by positivity) _
    have hZ10 : (s1.a / P.T) ^ P.B ≤ (s0.a / P.T) ^ P.B :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ha1 hT0.le) hB.le
    have hZmax : (s1.a / P.T) ^ P.B ≤ max 1 ((s0.a / P.T) ^ P.B) := hZ10.trans (le_max_right _ _)
    have hpow : 0 ≤ (1 - P.K * P.G) ^ n2 := pow_nonneg (by linarith) _
    refine ⟨hsa1.trans ha1, by unfold L4State.t at hst; linarith, ?_, hsm, ?_, by omega, by omega,
      hn1', ?_⟩
    · have e1 : (1 - P.G) * s.a ≤ s.v := by unfold L4State.t at hstG; linarith
      have e2 : (1 - P.G) * ((1 - P.K * P.G) ^ n2 * s1.a) ≤ (1 - P.G) * s.a :=
        mul_le_mul_of_nonneg_left hlow (by linarith)
      have e3 : (1 - P.K * P.G) ^ n2 * ((1 - P.G) * ((1 - P.η / 10) * s0.v))
          ≤ (1 - P.K * P.G) ^ n2 * ((1 - P.G) * s1.a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE.trans hv1a) (by linarith)) hpow
      have e4 : (1 - P.K * P.G) ^ n2 * ((1 - P.G) * s1.a)
          = (1 - P.G) * ((1 - P.K * P.G) ^ n2 * s1.a) := by ring
      linarith
    · have b2 : P.K * (psiB P.B P.G s1.m s1.a s1.t * (s1.a / P.T) ^ P.B)
          ≤ P.K * (K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1)) * max 1 ((s0.a / P.T) ^ P.B) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul hΨ1' hZmax hZ1pos.le hM2
      exact hsmax.trans (max_le hb1 b2)
    · intro h
      have e1 := hmin h
      have e2 : ((s0.a / P.T) ^ P.B)⁻¹ ≤ ((s1.a / P.T) ^ P.B)⁻¹ := inv_anti₀ hZ1pos hZ10
      have e3 : (1 - P.c) ^ (n2 - 1) * psiB P.B P.G s1.m s1.a s1.t
          ≤ (1 - P.c) ^ (n2 - 1) * (K1c PC Ca ^ n1 * s0.m / ((2 : ℝ) ^ P.B - 1)) :=
        mul_le_mul_of_nonneg_left hΨ1' (pow_nonneg (by linarith [hC.c_lt]) _)
      linarith

end LeanProofs.IncrRP
