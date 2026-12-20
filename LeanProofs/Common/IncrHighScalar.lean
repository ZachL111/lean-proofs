import LeanProofs.Common.IncrRPIncrementHighAccountScalar
import LeanProofs.Common.IncrRSLemma4ScalarFinal

/-!
# Lemma 2.4 of `replica-permutation` and `coupled-skipping`: the scalar half for all large `U`

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, Step 6 of the proof of Lemma 2.4 (lines
660-663); `coupled-skipping/main.tex` has the same text. This file turns the accounting `rp_account` (two
geometric constraints on the numbers of steps) into the bounds the lemma needs, for every `U ≥ U₀`, with the
constants chosen in the order of the statement.

* `steps_groups`: the number of groups of the contraction phase is at most `1 + 9 log U / (-log(1-c))`.
* `RPLarge`, `eventually_rpLarge`: what "`U` sufficiently large" means, as inequalities in `ℓ = log U`.
* `rp_scalar_of_large`: the accounting for one such `U`.
* `rp_scalar`: for the absolute constants `C9, Cw` of the shell display, the fixed `κ, η, τ, C₁, B` and the
  constants `K, c, G₀, T₀` of the local contraction claim there are `ξ, T, v_high, K_s, U₀` such that for all
  `U ≥ U₀` and every run (Step 2, then groups): at most `K_s log U` transitions, index growth at most
  `U/2 - K`, at most `K_s log U` host changes, `v ≥ (1-η/2) v_in`, `v ≤ a ≤ a_in`,
  `1 ≤ m ≤ K_s m_in a_in^B U^τ`, both exits give energy `≥ (1-η) v_in`, and at a boundary that is not an exit
  the hypotheses (sec2-local-hyp) of the claim hold.
-/

namespace LeanProofs.Incr

open LeanProofs.IterScalar Filter
open LeanProofs.IncrRS LeanProofs.IncrRP

/-- The end of a nonempty run of groups has `λ < G` (the claim's conclusion at the last group). -/
theorem group_end_lam {P : RPPar} {n : ℕ} {s1 s : L4State} (h : Run (Group P) n s1 s) (hn : 1 ≤ n) :
    s.t < P.G * s.a := by
  cases h with
  | refl => omega
  | tail _ hR =>
    cases hR with
    | mk hT hG hE ha ha' ht hlam hΨ hm1 hm hidx hhost => exact hlam

/-- The number of groups, from the geometric constraint of `rp_account`. -/
theorem steps_groups {ℓ U c a0 m0 K1 τ T C₁ B : ℝ} {n1 n2 : ℕ} (hℓ : 1 ≤ ℓ) (hU0 : 0 < U)
    (hlogU : Real.log U = ℓ) (hc0 : 0 < c) (hc1 : c < 1) (ha0 : 0 < a0) (hm0 : 0 < m0)
    (hm0' : m0 ≤ U ^ 6) (hK1 : 1 ≤ K1) (hτ1 : τ < 1 / 4) (hT1 : 1 ≤ T) (hC₁ : 1 ≤ C₁)
    (hB0 : 0 < B) (hB1 : B < 1) (haU : a0 ≤ C₁ * U)
    (l6 : Real.log C₁ + Real.log (1 / ((2 : ℝ) ^ B - 1)) ≤ ℓ)
    (hn1 : (n1 : ℝ) * Real.log K1 ≤ τ / 2 * ℓ)
    (h : 1 ≤ n2 → ((a0 / T) ^ B)⁻¹ ≤ (1 - c) ^ (n2 - 1) * (K1 ^ n1 * m0 / ((2 : ℝ) ^ B - 1))) :
    (n2 : ℝ) ≤ 1 + 9 * ℓ / (-Real.log (1 - c)) := by
  have hℓpos : 0 < ℓ := by linarith
  have hlc : 0 < -Real.log (1 - c) := by
    have := Real.log_neg (by linarith : 0 < 1 - c) (by linarith); linarith
  have hK1pos : 0 < K1 := by linarith
  have h2B : 0 < (2 : ℝ) ^ B - 1 := by
    have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hB0; linarith
  rcases Nat.eq_zero_or_pos n2 with h0 | h0
  · subst h0; simp; positivity
  · have e := h h0
    have hZpos : 0 < (a0 / T) ^ B := Real.rpow_pos_of_pos (by positivity) _
    have hMpos : 0 < K1 ^ n1 * m0 / ((2 : ℝ) ^ B - 1) := by positivity
    have hst := steps_le_of_geometric (by linarith : 0 < 1 - c) (by linarith) (inv_pos.2 hZpos) h0 e
    have hlogle : Real.log (K1 ^ n1 * m0 / ((2 : ℝ) ^ B - 1) / ((a0 / T) ^ B)⁻¹) ≤ 9 * ℓ := by
      rw [div_inv_eq_mul, Real.log_mul hMpos.ne' hZpos.ne', Real.log_div (by positivity) h2B.ne',
        Real.log_mul (pow_pos hK1pos _).ne' hm0.ne', Real.log_pow, Real.log_rpow (by positivity)]
      have e1 : Real.log m0 ≤ 6 * ℓ := by
        have := Real.log_le_log hm0 hm0'
        rw [Real.log_pow, hlogU] at this; exact_mod_cast this
      have e2 : Real.log (a0 / T) ≤ Real.log C₁ + ℓ := by
        have h1 : a0 / T ≤ C₁ * U := (div_le_self ha0.le hT1).trans haU
        have := Real.log_le_log (by positivity) h1
        rwa [Real.log_mul (by linarith) hU0.ne', hlogU] at this
      have hC0 : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
      have e3 : B * Real.log (a0 / T) ≤ Real.log C₁ + ℓ := by
        rcases le_total (Real.log (a0 / T)) 0 with hneg | hpos
        · have := mul_nonpos_of_nonneg_of_nonpos hB0.le hneg; linarith
        · have : B * Real.log (a0 / T) ≤ 1 * Real.log (a0 / T) :=
            mul_le_mul_of_nonneg_right hB1.le hpos
          linarith
      have e4 : Real.log (1 / ((2 : ℝ) ^ B - 1)) = -Real.log ((2 : ℝ) ^ B - 1) := by
        rw [one_div, Real.log_inv]
      have e5 : τ / 2 * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓpos.le
      linarith
    have := div_le_div_of_nonneg_right hlogle hlc.le
    linarith

/-- The requirements on `ℓ = log U`. `Large` is the list of repeated-smoothing (with `η/K` for `η`),
`DB = log(1/(2^B - 1))`. -/
def RPLarge (C₁ η τ κ2 lξ lc k1 Gm DB : ℝ) (K : ℕ) (ℓ : ℝ) : Prop :=
  Large C₁ (η / K) τ κ2 lξ lc k1 Gm ℓ ∧ Real.log C₁ + DB ≤ ℓ ∧
  ℓ + K * (2 + 9 * ℓ / lc) ≤ Real.exp ℓ / 2 ∧ Real.log 10 ≤ ℓ

theorem eventually_rpLarge (C₁ η τ κ2 lξ lc k1 Gm DB : ℝ) (K : ℕ) (hη : 0 < η) (hτ : 0 < τ)
    (hlξ : 0 < lξ) (hlc : 0 < lc) (hk1 : 0 ≤ k1) (hGm : 0 < Gm) (hK : 1 ≤ K) :
    ∀ᶠ ℓ : ℝ in atTop, RPLarge C₁ η τ κ2 lξ lc k1 Gm DB K ℓ := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  filter_upwards [eventually_large C₁ (η / K) τ κ2 lξ lc k1 Gm (by positivity) hτ hlξ hlc hk1 hGm,
    eventually_ge_atTop (Real.log C₁ + DB), eventually_ge_atTop (4 * (K * (3 + 9 / lc))),
    eventually_ge_atTop (Real.log 10)] with ℓ h1 h2 h3 h4
  refine ⟨h1, h2, ?_, h4⟩
  have hℓ1 : 1 ≤ ℓ := h1.1
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ ℓ)
  have hA : 0 < (K : ℝ) * (3 + 9 / lc) := by positivity
  have e1 : (K : ℝ) * (2 + 9 * ℓ / lc) = 2 * K + K * (9 / lc) * ℓ := by ring
  have e2 : (K : ℝ) * (3 + 9 / lc) * ℓ = 3 * (K * ℓ) + K * (9 / lc) * ℓ := by ring
  have e3 : ℓ ≤ K * ℓ := le_mul_of_one_le_left (by linarith) hKr
  have e4 : (K : ℝ) ≤ K * ℓ := le_mul_of_one_le_right (by linarith) hℓ1
  have e5 : (K : ℝ) * (3 + 9 / lc) * ℓ ≤ ℓ ^ 2 / 4 := by nlinarith
  linarith

set_option maxHeartbeats 1000000 in
theorem rp_scalar_of_large {C9 Cw η ξ T τ κ C₁ B c G0 T0 Gm U ℓ : ℝ} {K : ℕ}
    (hκ0 : 0 < κ) (hη0 : 0 < η) (hη1 : η < 1 / 4) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (hC₁ : 1 ≤ C₁)
    (hμκ : muC ξ ≤ η * κ / 10)
    (hcc : ∀ G : ℝ, 0 < G → CoarseCond ⟨C9, Cw, η, ξ, T, 1 + τ, G⟩)
    (hrc : ∀ G : ℝ, 0 < G → G ≤ Gm → RPCond ⟨B, K, c, G0, T0, T, η, G⟩)
    (hU : Real.exp ℓ = U)
    (hlarge : RPLarge C₁ η τ ((1 - η / 10) * κ) (-Real.log (1 - ξ)) (-Real.log (1 - c))
        (Real.log (K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ C₁)) Gm (Real.log (1 / ((2 : ℝ) ^ B - 1))) K ℓ)
    {s0 : L4State} (ha1 : 1 ≤ s0.a) (haU : s0.a ≤ C₁ * U) (hm0 : U ≤ s0.m) (hm0' : s0.m ≤ U ^ 6)
    (hκ : κ * s0.a ≤ s0.v) (hva : s0.v ≤ s0.a)
    {n1 n2 : ℕ} {s1 s : L4State}
    (r1 : Run (Coarse ⟨C9, Cw, η, ξ, T, 1 + τ, (ℓ⁻¹) ^ 2⟩) n1 s0 s1)
    (hsw : n2 = 0 ∨ s1.t ≤ (ℓ⁻¹) ^ 2 / 2 * s1.a)
    (r2 : Run (Group ⟨B, K, c, G0, T0, T, η, (ℓ⁻¹) ^ 2⟩) n2 s1 s) :
    (n1 : ℝ) + n2 ≤ (2 + 9 / (-Real.log (1 - c))) * ℓ ∧
    (1 - η / 2) * s0.v ≤ s.v ∧ s.v ≤ s.a ∧ s.a ≤ s0.a ∧ 1 ≤ s.m ∧
    s.m ≤ K / ((2 : ℝ) ^ B - 1) * (s0.m * s0.a ^ B * U ^ τ) ∧
    (s.idx : ℝ) + K ≤ s0.idx + U / 2 ∧
    (s.host : ℝ) ≤ s0.host + K * (2 + 9 / (-Real.log (1 - c))) * ℓ := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩, m1, m2, m3⟩ := hlarge
  have hℓpos : 0 < ℓ := by linarith
  have hG0 : 0 < (ℓ⁻¹) ^ 2 := by positivity
  have hCC := hcc _ hG0
  have hRC := hrc _ hG0 l3
  have hU0 : 0 < U := by rw [← hU]; exact Real.exp_pos _
  have hlogU : Real.log U = ℓ := by rw [← hU, Real.log_exp]
  have hU1 : 1 ≤ U := by rw [← hU]; exact Real.one_le_exp hℓpos.le
  have hm0pos : 0 < s0.m := lt_of_lt_of_le hU0 hm0
  have h0 : L4Start κ C₁ s0 :=
    ⟨by linarith, hva, hκ, hU1.trans hm0,
      haU.trans (mul_le_mul_of_nonneg_left hm0 (by linarith))⟩
  have hA := rp_account hCC hRC rfl rfl hκ0 hμκ h0 r1 hsw r2
  dsimp only at hA
  have hK1eq : K1c ⟨C9, Cw, η, ξ, T, 1 + τ, (ℓ⁻¹) ^ 2⟩ C₁ = K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ C₁ := rfl
  have hK1 : 1 ≤ K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ C₁ := by
    rw [← hK1eq]; exact K1c_ge hCC (by linarith)
  rw [hK1eq] at hA
  generalize K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ C₁ = K1 at *
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9⟩ := hA
  have hB0 : 0 < B := hRC.B_pos
  have hB1 : B < 1 := hRC.B_lt
  have hc0 : 0 < c := hRC.c_pos
  have hc1 : c < 1 := hRC.c_lt
  have hKn : 1 ≤ K := hRC.K_pos
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hKn
  have hT1 : 1 ≤ T := hCC.T_ge
  have hξ0 : 0 < ξ := hCC.ξ_pos
  have hξ1 : ξ ≤ 1 / 20 := hCC.ξ_le
  have hlc : 0 < -Real.log (1 - c) := by
    have := Real.log_neg (by linarith : 0 < 1 - c) (by linarith); linarith
  have hK1pos : 0 < K1 := by linarith
  have hκ2 : 0 < (1 - η / 10) * κ := mul_pos (by linarith) hκ0
  have ha0 : 0 < s0.a := by linarith
  have h2B : 0 < (2 : ℝ) ^ B - 1 := by
    have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hB0; linarith
  have hKG : (K : ℝ) * (ℓ⁻¹) ^ 2 < 1 / 10 := by
    have := mul_le_mul_of_nonneg_left hRC.G_le (by linarith : (0 : ℝ) ≤ K)
    have h2 := hRC.KG0
    dsimp only at this h2
    linarith
  -- the number of steps of Step 2
  have hn1 : (n1 : ℝ) * Real.log K1 ≤ τ / 2 * ℓ ∧ (n1 : ℝ) ≤ ℓ :=
    steps_part1 l1 hκ2 hξ0 (by linarith) ha0 hK1 hτ0 l4 l5 hA8
  have hKpow : K1 ^ n1 ≤ U ^ τ := by
    have e1 : K1 ^ n1 = Real.exp (n1 * Real.log K1) := by rw [Real.exp_nat_mul, Real.exp_log hK1pos]
    rw [e1, Real.rpow_def_of_pos hU0, hlogU]
    apply Real.exp_le_exp.2
    have : τ / 2 * ℓ ≤ ℓ * τ := by nlinarith
    linarith [hn1.1]
  -- the number of groups
  have hn2 : (n2 : ℝ) ≤ 1 + 9 * ℓ / (-Real.log (1 - c)) :=
    steps_groups l1 hU0 hlogU hc0 hc1 ha0 hm0pos hm0' hK1 hτ1 hT1 hC₁ hB0 hB1 haU m1 hn1.1 hA9
  have hsteps : (n1 : ℝ) + n2 ≤ (2 + 9 / (-Real.log (1 - c))) * ℓ := by
    have e : (2 + 9 / (-Real.log (1 - c))) * ℓ = 2 * ℓ + 9 * ℓ / (-Real.log (1 - c)) := by ring
    rw [e]; linarith [hn1.2]
  have hn2K : (n2 : ℝ) * K ≤ (1 + 9 * ℓ / (-Real.log (1 - c))) * K :=
    mul_le_mul_of_nonneg_right hn2 (by linarith)
  -- energy
  have hX0 : 0 ≤ 1 + 9 * ℓ / (-Real.log (1 - c)) := by positivity
  have hKGX : (K : ℝ) * (ℓ⁻¹) ^ 2 * (1 + 9 * ℓ / (-Real.log (1 - c))) ≤ η / 20 := by
    have e1 := mul_le_mul_of_nonneg_left l7 (by linarith : (0 : ℝ) ≤ K)
    have e2 : (K : ℝ) * (η / K / 10) = η / 10 := by field_simp
    have e3 : (K : ℝ) * (2 * (ℓ⁻¹) ^ 2 * (1 + 9 * ℓ / (-Real.log (1 - c))))
        = 2 * (K * (ℓ⁻¹) ^ 2 * (1 + 9 * ℓ / (-Real.log (1 - c)))) := by ring
    linarith only [e1, e2, e3]
  have hbern : 1 - η / 10 ≤ (1 - K * (ℓ⁻¹) ^ 2) ^ n2 := by
    have hb := one_add_mul_le_pow (a := -(K * (ℓ⁻¹) ^ 2)) (by linarith) n2
    have e1 : (n2 : ℝ) * (K * (ℓ⁻¹) ^ 2)
        ≤ (1 + 9 * ℓ / (-Real.log (1 - c))) * (K * (ℓ⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_right hn2 (by positivity)
    have e2 : (1 : ℝ) + -(K * (ℓ⁻¹) ^ 2) = 1 - K * (ℓ⁻¹) ^ 2 := by ring
    rw [e2] at hb
    have e3 : (1 + 9 * ℓ / (-Real.log (1 - c))) * (K * (ℓ⁻¹) ^ 2)
        = K * (ℓ⁻¹) ^ 2 * (1 + 9 * ℓ / (-Real.log (1 - c))) := by ring
    linarith
  have hGη : (ℓ⁻¹) ^ 2 ≤ η / 10 := by
    have : η / K ≤ η := div_le_self hη0.le hKr
    linarith
  have hv0pos : 0 < s0.v := lt_of_lt_of_le (mul_pos hκ0 ha0) hκ
  have henergy : (1 - η / 2) * s0.v ≤ s.v := by
    have he : 0 ≤ 1 - η / 10 := by linarith
    have hx : 0 ≤ (1 - η / 10) * s0.v := mul_nonneg he hv0pos.le
    have e0 : (1 - η / 10) * ((1 - η / 10) * s0.v) ≤ (1 - (ℓ⁻¹) ^ 2) * ((1 - η / 10) * s0.v) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    have e1 : (1 - η / 10) * ((1 - η / 10) * ((1 - η / 10) * s0.v))
        ≤ (1 - K * (ℓ⁻¹) ^ 2) ^ n2 * ((1 - (ℓ⁻¹) ^ 2) * ((1 - η / 10) * s0.v)) :=
      mul_le_mul hbern e0 (mul_nonneg he hx) (pow_nonneg (by linarith) _)
    have e2 : 1 - η / 2 ≤ (1 - η / 10) * ((1 - η / 10) * (1 - η / 10)) := by
      have := l4_cube_bound (x := η / 10) (by linarith) (by linarith); linarith
    have e3 := mul_le_mul_of_nonneg_right e2 hv0pos.le
    have e4 : (1 - η / 10) * ((1 - η / 10) * (1 - η / 10)) * s0.v
        = (1 - η / 10) * ((1 - η / 10) * ((1 - η / 10) * s0.v)) := by ring
    linarith
  -- budget
  have hbud : s.m ≤ K / ((2 : ℝ) ^ B - 1) * (s0.m * s0.a ^ B * U ^ τ) := by
    have hZ : max 1 ((s0.a / T) ^ B) ≤ s0.a ^ B := by
      apply max_le (Real.one_le_rpow ha1 hB0.le)
      exact Real.rpow_le_rpow (by positivity) (div_le_self ha0.le hT1) hB0.le
    have hUτ : 0 < U ^ τ := Real.rpow_pos_of_pos hU0 _
    calc s.m ≤ K * (K1 ^ n1 * s0.m / ((2 : ℝ) ^ B - 1)) * max 1 ((s0.a / T) ^ B) := hA5
      _ ≤ K * (U ^ τ * s0.m / ((2 : ℝ) ^ B - 1)) * s0.a ^ B := by
          apply mul_le_mul _ hZ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKpow hm0pos.le) h2B.le
      _ = _ := by field_simp
  have hidx : (s.idx : ℝ) + K ≤ s0.idx + U / 2 := by
    have h1 : (s.idx : ℝ) ≤ s0.idx + n1 + n2 * K := by exact_mod_cast hA6
    have e : (K : ℝ) * (2 + 9 * ℓ / (-Real.log (1 - c)))
        = (1 + 9 * ℓ / (-Real.log (1 - c))) * K + K := by ring
    rw [← hU]
    linarith [hn1.2]
  have hhost : (s.host : ℝ) ≤ s0.host + K * (2 + 9 / (-Real.log (1 - c))) * ℓ := by
    have h1 : (s.host : ℝ) ≤ s0.host + n1 + n2 * K := by exact_mod_cast hA7
    have e : (K : ℝ) * (2 + 9 / (-Real.log (1 - c))) * ℓ
        = 2 * (K * ℓ) + (9 * ℓ / (-Real.log (1 - c))) * K := by ring
    have e3 : ℓ ≤ K * ℓ := le_mul_of_one_le_left hℓpos.le hKr
    have e4 : (K : ℝ) ≤ K * ℓ := le_mul_of_one_le_right (by linarith) l1
    have e5 : (1 + 9 * ℓ / (-Real.log (1 - c))) * K = K + (9 * ℓ / (-Real.log (1 - c))) * K := by ring
    linarith [hn1.2]
  exact ⟨hsteps, henergy, hA2, hA1, hA4, hbud, hidx, hhost⟩

end LeanProofs.Incr
