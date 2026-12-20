import LeanProofs.Common.IncrHighScalar

/-!
# Lemma 2.4 of `replica-permutation` and `coupled-skipping`: the scalar half, constants in the order of the statement

`rp_scalar`: see the header of `IncrHighScalar.lean`. The constants: `ξ = ηκ/10⁵`; `T = max(T_w, T₀)` with
`T_w` from `exists_T_log` (so `w ≤ ξt` for `t > T`, and `T ≥ T₀` of the local contraction claim);
`v_high = max(1, 4/η)`; `K_s = max(K/(2^B - 1), K(2 + 9/(-log(1-c))))`; `U₀` from `eventually_rpLarge`.
`G_gap = (log U)^{-2}` must be at most `min(G₀, ηG₀/100)` (line 661: "`t/m ≤ 100 G_gap/η ≤ G₀` for large `U`").
-/

namespace LeanProofs.Incr

open LeanProofs.IterScalar Filter
open LeanProofs.IncrRS LeanProofs.IncrRP

set_option maxHeartbeats 1000000 in
/-- **The scalar half of Lemma 2.4** (Steps 2 and 6), constants in the order of the statement. -/
theorem rp_scalar (C9 Cw : ℝ) (hC9 : 0 ≤ C9) (hCw : 0 ≤ Cw) (κ η τ C₁ B : ℝ) (hκ0 : 0 < κ)
    (hκ1 : κ < 1 / 4) (hη0 : 0 < η) (hη1 : η < 1 / 4) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (hC₁ : 1 ≤ C₁)
    (hB0 : 0 < B) (hB1 : B < 1) (K : ℕ) (c G0 T0 : ℝ) (hK : 1 ≤ K) (hc0 : 0 < c) (hc1 : c < 1)
    (hG0 : 0 < G0) (hT0 : 1 < T0) (hKG0 : (K : ℝ) * G0 < 1 / 10) :
    ∃ ξ T vhigh Ks U₀ : ℝ, 0 < ξ ∧ 1 ≤ T ∧ 0 < Ks ∧ 10 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      CoarseCond ⟨C9, Cw, η, ξ, T, 1 + τ, (Real.log U)⁻¹ ^ 2⟩ ∧
      RPCond ⟨B, K, c, G0, T0, T, η, (Real.log U)⁻¹ ^ 2⟩ ∧ (K : ℝ) ≤ U ∧
      ∀ s0 : L4State, s0.a ≤ C₁ * U → U ≤ s0.m → s0.m ≤ U ^ 6 → κ * s0.a ≤ s0.v →
        s0.v ≤ s0.a → vhigh ≤ s0.v →
      ∀ (n1 n2 : ℕ) (s1 s : L4State),
        Run (Coarse ⟨C9, Cw, η, ξ, T, 1 + τ, (Real.log U)⁻¹ ^ 2⟩) n1 s0 s1 →
        (n2 = 0 ∨ s1.t ≤ (Real.log U)⁻¹ ^ 2 / 2 * s1.a) →
        Run (Group ⟨B, K, c, G0, T0, T, η, (Real.log U)⁻¹ ^ 2⟩) n2 s1 s →
        (n1 : ℝ) + n2 ≤ Ks * Real.log U ∧ (1 - η / 2) * s0.v ≤ s.v ∧ s.v ≤ s.a ∧ s.a ≤ s0.a ∧
        1 ≤ s.m ∧ s.m ≤ Ks * (s0.m * s0.a ^ B * U ^ τ) ∧
        (s.idx : ℝ) + K ≤ s0.idx + U / 2 ∧ (s.host : ℝ) ≤ s0.host + Ks * Real.log U ∧
        (s.t ≤ T → (1 - η) * s0.v ≤ s.v - Real.log 2) ∧
        (s.a / 2 ≤ s.v → s.m ≤ η * s.a / 100 → (1 - η) * s0.v ≤ s.v - 2 * s.m - Real.log 4) ∧
        (T < s.t → ¬ (s.a / 2 ≤ s.v ∧ s.m ≤ η * s.a / 100) →
          (1 ≤ n2 ∨ s.t ≤ (Real.log U)⁻¹ ^ 2 / 2 * s.a) →
          s.t < (Real.log U)⁻¹ ^ 2 * s.a ∧ η * s.a / 100 < s.m ∧ T0 < s.t ∧ s.t ≤ G0 * s.m) := by
  have hξ0 : 0 < η * κ / 100000 := by positivity
  have hξ1 : η * κ / 100000 ≤ 1 / 20 := by nlinarith
  have hμ : muC (η * κ / 100000) ≤ η * κ / 10 := by
    unfold muC
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hη0 hκ0]
  obtain ⟨Tw, hTw1, hTw⟩ := exists_T_log Cw _ hCw hξ0
  have hT1 : 1 ≤ max Tw T0 := hTw1.trans (le_max_left _ _)
  have hcc : ∀ G : ℝ, 0 < G → CoarseCond ⟨C9, Cw, η, η * κ / 100000, max Tw T0, 1 + τ, G⟩ :=
    fun G hG => ⟨hC9, hCw, hξ0, hξ1, hT1,
      fun x hx => hTw x (lt_of_le_of_lt (le_max_left _ _) hx), hG⟩
  have hGm : 0 < min G0 (η * G0 / 100) := lt_min hG0 (by positivity)
  have hrc : ∀ G : ℝ, 0 < G → G ≤ min G0 (η * G0 / 100) →
      RPCond ⟨B, K, c, G0, T0, max Tw T0, η, G⟩ := fun G hG hGle =>
    ⟨hB0, hB1, hK, hc0, hc1, hG, hGle.trans (min_le_left _ _), hKG0, hT0, le_max_right _ _, hη0,
      by show η ≤ 1; linarith, by
        show 100 * G / η ≤ G0
        rw [div_le_iff₀ hη0]
        have := hGle.trans (min_le_right _ _)
        linarith⟩
  have hlξ : 0 < -Real.log (1 - η * κ / 100000) := by
    have := Real.log_neg (by linarith : 0 < 1 - η * κ / 100000) (by linarith); linarith
  have hlc : 0 < -Real.log (1 - c) := by
    have := Real.log_neg (by linarith : 0 < 1 - c) (by linarith); linarith
  have hK1 : 1 ≤ K1c ⟨C9, Cw, η, η * κ / 100000, max Tw T0, 1 + τ, 0⟩ C₁ :=
    K1c_ge (P := ⟨C9, Cw, η, η * κ / 100000, max Tw T0, 1 + τ, 1⟩) (hcc 1 one_pos) (by linarith)
  have hev := eventually_rpLarge C₁ η τ ((1 - η / 10) * κ) (-Real.log (1 - η * κ / 100000))
    (-Real.log (1 - c)) (Real.log (K1c ⟨C9, Cw, η, η * κ / 100000, max Tw T0, 1 + τ, 0⟩ C₁))
    (min G0 (η * G0 / 100)) (Real.log (1 / ((2 : ℝ) ^ B - 1))) K hη0 hτ0 hlξ hlc
    (Real.log_nonneg hK1) hGm hK
  obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually hev)
  have h2B : 0 < (2 : ℝ) ^ B - 1 := by
    have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hB0; linarith
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKA : 0 < 2 + 9 / (-Real.log (1 - c)) := by positivity
  have hKs2 : 0 < (K : ℝ) * (2 + 9 / (-Real.log (1 - c))) := by positivity
  refine ⟨η * κ / 100000, max Tw T0, max 1 (4 / η),
    max (K / ((2 : ℝ) ^ B - 1)) (K * (2 + 9 / (-Real.log (1 - c)))), max U₁ 10, hξ0, hT1,
    lt_of_lt_of_le hKs2 (le_max_right _ _), le_max_right _ _, ?_⟩
  intro U hU
  have hlarge := hU₁ U (le_trans (le_max_left _ _) hU)
  have hU10 : 10 ≤ U := le_trans (le_max_right _ _) hU
  have hU0 : 0 < U := by linarith
  have hexp : Real.exp (Real.log U) = U := Real.exp_log hU0
  have hℓ1 : 1 ≤ Real.log U := hlarge.1.1
  have hG0' : 0 < (Real.log U)⁻¹ ^ 2 := by positivity
  have hCC := hcc _ hG0'
  have hRC := hrc _ hG0' hlarge.1.2.2.1
  have hKU : (K : ℝ) ≤ U := by
    have h1 := hlarge.2.2.1
    rw [hexp] at h1
    have h2 : 0 ≤ 9 * Real.log U / (-Real.log (1 - c)) := by positivity
    have h3 : (K : ℝ) * (2 + 9 * Real.log U / (-Real.log (1 - c)))
        = 2 * K + K * (9 * Real.log U / (-Real.log (1 - c))) := by ring
    have h4 : 0 ≤ (K : ℝ) * (9 * Real.log U / (-Real.log (1 - c))) :=
      mul_nonneg (by linarith) h2
    linarith
  refine ⟨hCC, hRC, hKU, ?_⟩
  intro s0 haU hm0 hm0' hκ hva hvh n1 n2 s1 s r1 hsw r2
  have hv1 : 1 ≤ s0.v := le_trans (le_max_left _ _) hvh
  have hv4 : 4 / η ≤ s0.v := le_trans (le_max_right _ _) hvh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := rp_scalar_of_large hκ0 hη0 hη1 hτ0 hτ1 hC₁ hμ
    hcc hrc hexp hlarge (by linarith) haU hm0 hm0' hκ hva r1 hsw r2
  obtain ⟨e1, e2⟩ := l4_exit_energy (a := s.a) (m := s.m) hη0 (by linarith) hv4 c2
  have hX : 0 ≤ s0.m * s0.a ^ B * U ^ τ := by
    have h1 : 0 ≤ s0.m := le_trans hU0.le hm0
    have h2 : 0 ≤ s0.a ^ B := Real.rpow_nonneg (by linarith) _
    have h3 : 0 ≤ U ^ τ := Real.rpow_nonneg hU0.le _
    positivity
  have hsa : 0 < s.a := by
    have : 0 < (1 - η / 2) * s0.v := mul_pos (by linarith) (by linarith)
    linarith
  have hG10 : (Real.log U)⁻¹ ^ 2 < 1 / 10 := by
    have h1 : (Real.log U)⁻¹ ^ 2 ≤ G0 := hRC.G_le
    have h2 : G0 ≤ K * G0 := le_mul_of_one_le_left hG0.le hKr
    linarith
  have hle1 : (2 + 9 / (-Real.log (1 - c))) * Real.log U
      ≤ max (K / ((2 : ℝ) ^ B - 1)) (K * (2 + 9 / (-Real.log (1 - c)))) * Real.log U := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact le_trans (le_mul_of_one_le_left hKA.le hKr) (le_max_right _ _)
  have hle2 : (K : ℝ) * (2 + 9 / (-Real.log (1 - c))) * Real.log U
      ≤ max (K / ((2 : ℝ) ^ B - 1)) (K * (2 + 9 / (-Real.log (1 - c)))) * Real.log U :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  refine ⟨c1.trans hle1, c2, c3, c4, c5,
    c6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX), c7, by linarith, fun _ => e1, e2, ?_⟩
  intro hT hne h
  have hGa : s.t < (Real.log U)⁻¹ ^ 2 * s.a := by
    rcases h with h | h
    · exact group_end_lam r2 h
    · have : 0 < (Real.log U)⁻¹ ^ 2 / 2 * s.a := by positivity
      linarith
  have hE : η * s.a / 100 < s.m := by
    by_contra hle
    push_neg at hle
    apply hne
    refine ⟨?_, hle⟩
    have h1 : (Real.log U)⁻¹ ^ 2 * s.a ≤ 1 / 10 * s.a := mul_le_mul_of_nonneg_right hG10.le hsa.le
    unfold L4State.t at hGa
    linarith
  obtain ⟨l1, l2⟩ := local_hyp hRC hsa hT hGa hE
  exact ⟨hGa, hE, l1, l2⟩

end LeanProofs.Incr
