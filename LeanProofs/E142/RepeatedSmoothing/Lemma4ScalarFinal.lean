import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarLarge

/-!
# repeated-smoothing, Lemma 4: the scalar half, with the constants in the order of the statement

`lemma4_scalar_of_large`: the accounting of l.547-564 for one `L = e^ℓ` satisfying `Large`.
`lemma4_scalar`: the final form. For the absolute constants `C9, Cw` of eq. (9) and all fixed
`κ, η, τ ∈ (0,1/4)`, `C₁ ≥ 1` there are `ξ`, `T` (the proof's constants), `v_high`, `K`, `L₀` such that for
every `L ≥ L₀`: the inequalities `L4Cond` between the constants hold, and for every admissible input and
every run of the iteration (Part 1, then Part 2) the claims of the lemma's accounting hold, every state that
is not an exit has a next step whatever the sift returns, and both exits give energy `≥ (1-η) v_in`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.IterScalar Filter

theorem l4_cube_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 - 5 * x ≤ (1 - x) * ((1 - x) * (1 - x)) := by
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

/-- The number of steps of Part 1, from the geometric constraint of `l4_account`. -/
theorem steps_part1 {ℓ κ2 ξ a0 K1 τ : ℝ} {n1 : ℕ} (hℓ : 1 ≤ ℓ) (hκ2 : 0 < κ2) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (ha0 : 0 < a0) (hK1 : 1 ≤ K1) (hτ : 0 < τ)
    (l4 : (1 + (Real.log (2 / κ2) + 2 * Real.log ℓ) / (-Real.log (1 - ξ))) * Real.log K1 ≤ τ / 2 * ℓ)
    (l5 : 1 + (Real.log (2 / κ2) + 2 * Real.log ℓ) / (-Real.log (1 - ξ)) ≤ ℓ)
    (h : 1 ≤ n1 → (ℓ⁻¹) ^ 2 / 2 * (κ2 * a0) ≤ (1 - ξ) ^ (n1 - 1) * a0) :
    (n1 : ℝ) * Real.log K1 ≤ τ / 2 * ℓ ∧ (n1 : ℝ) ≤ ℓ := by
  have hℓpos : 0 < ℓ := by linarith
  have hk1 : 0 ≤ Real.log K1 := Real.log_nonneg hK1
  rcases Nat.eq_zero_or_pos n1 with h0 | h0
  · subst h0
    refine ⟨by simp; positivity, by simp; exact hℓpos.le⟩
  · have e := h h0
    have e' : (ℓ⁻¹) ^ 2 * κ2 / 2 ≤ (1 - ξ) ^ (n1 - 1) * 1 := by
      have e1 : (ℓ⁻¹) ^ 2 / 2 * (κ2 * a0) = (ℓ⁻¹) ^ 2 * κ2 / 2 * a0 := by ring
      rw [e1] at e; rw [mul_one]; exact le_of_mul_le_mul_right e ha0
    have hst := steps_le_of_geometric (by linarith : 0 < 1 - ξ) (by linarith) (by positivity) h0 e'
    have hlogeq : Real.log (1 / ((ℓ⁻¹) ^ 2 * κ2 / 2)) = Real.log (2 / κ2) + 2 * Real.log ℓ := by
      have e2 : 1 / ((ℓ⁻¹) ^ 2 * κ2 / 2) = 2 / κ2 * ℓ ^ 2 := by field_simp
      rw [e2, Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    rw [hlogeq] at hst
    exact ⟨(mul_le_mul_of_nonneg_right hst hk1).trans l4, hst.trans l5⟩

/-- The number of steps of Part 2, from the geometric constraint of `l4_account`. -/
theorem steps_part2 {ℓ L c a0 m0 K1 τ T C₁ : ℝ} {n1 n2 : ℕ} (hℓ : 1 ≤ ℓ) (hL0 : 0 < L)
    (hlogL : Real.log L = ℓ) (hc0 : 0 < c) (hc1 : c < 1) (ha0 : 0 < a0) (hm0 : 0 < m0)
    (hm0' : m0 ≤ L ^ 6) (hK1 : 1 ≤ K1) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (hT1 : 1 ≤ T) (hC₁ : 1 ≤ C₁)
    (haL : a0 ≤ C₁ * L) (l6 : (1 + τ) * Real.log C₁ ≤ ℓ) (hn1 : (n1 : ℝ) * Real.log K1 ≤ τ / 2 * ℓ)
    (h : 1 ≤ n2 → ((a0 / T) ^ (1 + τ))⁻¹ ≤ (1 - c) ^ (n2 - 1) * (K1 ^ n1 * m0)) :
    (n2 : ℝ) ≤ 1 + 9 * ℓ / (-Real.log (1 - c)) := by
  have hℓpos : 0 < ℓ := by linarith
  have hlc : 0 < -Real.log (1 - c) := by
    have := Real.log_neg (by linarith : 0 < 1 - c) (by linarith); linarith
  have hK1pos : 0 < K1 := by linarith
  rcases Nat.eq_zero_or_pos n2 with h0 | h0
  · subst h0; simp; positivity
  · have e := h h0
    have hZpos : 0 < (a0 / T) ^ (1 + τ) := Real.rpow_pos_of_pos (by positivity) _
    have hMpos : 0 < K1 ^ n1 * m0 := by positivity
    have hst := steps_le_of_geometric (by linarith : 0 < 1 - c) (by linarith) (inv_pos.2 hZpos) h0 e
    have hlogle : Real.log (K1 ^ n1 * m0 / ((a0 / T) ^ (1 + τ))⁻¹) ≤ 9 * ℓ := by
      rw [div_inv_eq_mul, Real.log_mul hMpos.ne' hZpos.ne',
        Real.log_mul (pow_pos hK1pos _).ne' hm0.ne', Real.log_pow,
        Real.log_rpow (by positivity)]
      have e1 : Real.log m0 ≤ 6 * ℓ := by
        have := Real.log_le_log hm0 hm0'
        rw [Real.log_pow, hlogL] at this; exact_mod_cast this
      have e2 : Real.log (a0 / T) ≤ Real.log C₁ + ℓ := by
        have h1 : a0 / T ≤ C₁ * L := (div_le_self ha0.le hT1).trans haL
        have := Real.log_le_log (by positivity) h1
        rwa [Real.log_mul (by linarith) hL0.ne', hlogL] at this
      have e3 : (1 + τ) * Real.log (a0 / T) ≤ (1 + τ) * (Real.log C₁ + ℓ) :=
        mul_le_mul_of_nonneg_left e2 (by linarith)
      have e5 : τ * ℓ ≤ 1 / 4 * ℓ := mul_le_mul_of_nonneg_right hτ1.le hℓpos.le
      have e6 : (1 + τ) * (Real.log C₁ + ℓ) = (1 + τ) * Real.log C₁ + ℓ + τ * ℓ := by ring
      linarith
    have := div_le_div_of_nonneg_right hlogle hlc.le
    linarith

theorem lemma4_scalar_of_large {C9 Cw η ξ T τ κ C₁ Gm L ℓ : ℝ}
    (hκ0 : 0 < κ) (hη0 : 0 < η) (hη1 : η < 1 / 4) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (hC₁ : 1 ≤ C₁)
    (hμκ : muC ξ ≤ η * κ / 10)
    (hcond : ∀ G : ℝ, 0 < G → G ≤ Gm → L4Cond ⟨C9, Cw, η, ξ, T, 1 + τ, G⟩)
    (hL : Real.exp ℓ = L)
    (hlarge : Large C₁ η τ ((1 - η / 10) * κ) (-Real.log (1 - ξ)) (-Real.log (1 - cStar (1 + τ)))
        (Real.log (K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ 1)) Gm ℓ)
    {s0 : L4State} (ha1 : 1 ≤ s0.a) (haL : s0.a ≤ C₁ * L) (hm0 : L ^ 2 ≤ s0.m) (hm0' : s0.m ≤ L ^ 6)
    (hκ : κ * s0.a ≤ s0.v) (hva : s0.v ≤ s0.a)
    {n1 n2 : ℕ} {s1 s : L4State}
    (r1 : Run (Coarse ⟨C9, Cw, η, ξ, T, 1 + τ, (ℓ⁻¹) ^ 2⟩) n1 s0 s1)
    (hsw : n2 = 0 ∨ s1.t ≤ (ℓ⁻¹) ^ 2 / 2 * s1.a)
    (r2 : Run (Fine ⟨C9, Cw, η, ξ, T, 1 + τ, (ℓ⁻¹) ^ 2⟩) n2 s1 s) :
    (n1 : ℝ) + n2 ≤ (2 + 9 / (-Real.log (1 - cStar (1 + τ)))) * ℓ ∧
    (1 - η / 2) * s0.v ≤ s.v ∧ s.v ≤ s.a ∧ s.a ≤ s0.a ∧ 1 ≤ s.m ∧
    s.m ≤ K2c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ * (s0.m * s0.a ^ (1 + τ) * L ^ τ) ∧
    (s.idx : ℝ) ≤ s0.idx + L / 2 ∧
    (s.host : ℝ) ≤ s0.host + (2 + 9 / (-Real.log (1 - cStar (1 + τ)))) * ℓ ∧
    (1 ≤ n2 → s.t < (ℓ⁻¹) ^ 2 * s.a) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hlarge
  have hℓpos : 0 < ℓ := by linarith
  have hG0 : 0 < (ℓ⁻¹) ^ 2 := by positivity
  have hC := hcond _ hG0 l3
  have hϑ : 1 < 1 + τ := by linarith
  have hL0 : 0 < L := by rw [← hL]; exact Real.exp_pos _
  have hlogL : Real.log L = ℓ := by rw [← hL, Real.log_exp]
  have hL1 : 1 ≤ L := by rw [← hL]; exact Real.one_le_exp hℓpos.le
  have hC₁L : C₁ ≤ L := by
    rw [← hL, ← Real.exp_log (by linarith : 0 < C₁)]; exact Real.exp_le_exp.2 l2
  have hm0pos : 0 < s0.m := lt_of_lt_of_le (by positivity) hm0
  have h0 : L4Start κ 1 s0 :=
    ⟨by linarith, hva, hκ, le_trans (one_le_pow₀ hL1) hm0, by
      have h1 := mul_le_mul_of_nonneg_right hC₁L hL0.le
      have h2 : L ^ 2 = L * L := sq L
      linarith⟩
  have hA := l4_account hC hκ0 hμκ h0 r1 hsw r2
  dsimp only at hA
  have hK1eq : K1c ⟨C9, Cw, η, ξ, T, 1 + τ, (ℓ⁻¹) ^ 2⟩ 1 = K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ 1 := rfl
  have hK2eq : K2c ⟨C9, Cw, η, ξ, T, 1 + τ, (ℓ⁻¹) ^ 2⟩ = K2c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ := rfl
  have hK1 : 1 ≤ K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ 1 := by
    rw [← hK1eq]; exact K1c_ge hC.coarse (by norm_num)
  have hK2 : 1 ≤ K2c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ := by rw [← hK2eq]; exact K2c_ge hC
  rw [hK1eq, hK2eq] at hA
  generalize K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ 1 = K1 at *
  generalize K2c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ = K2 at *
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩ := hA
  have hξ0 : 0 < ξ := hC.ξ_pos
  have hξ1 : ξ ≤ 1 / 20 := hC.ξ_le
  have hc0 := cStar_pos hϑ
  have hc1 := cStar_lt hϑ
  have hT1 : 1 ≤ T := hC.T_ge
  have hlξ : 0 < -Real.log (1 - ξ) := by
    have := Real.log_neg (by linarith : 0 < 1 - ξ) (by linarith); linarith
  have hlc : 0 < -Real.log (1 - cStar (1 + τ)) := by
    have := Real.log_neg (by linarith : 0 < 1 - cStar (1 + τ)) (by linarith); linarith
  have hK1pos : 0 < K1 := by linarith
  have hk1 : 0 ≤ Real.log K1 := Real.log_nonneg hK1
  have hκ2 : 0 < (1 - η / 10) * κ := mul_pos (by linarith) hκ0
  have ha0 : 0 < s0.a := by linarith
  -- the number of steps of Part 1
  have hn1 : (n1 : ℝ) * Real.log K1 ≤ τ / 2 * ℓ ∧ (n1 : ℝ) ≤ ℓ :=
    steps_part1 l1 hκ2 hξ0 (by linarith) ha0 hK1 hτ0 l4 l5 hA8
  have hKpow : K1 ^ n1 ≤ L ^ (τ / 2) := by
    have e1 : K1 ^ n1 = Real.exp (n1 * Real.log K1) := by rw [Real.exp_nat_mul, Real.exp_log hK1pos]
    rw [e1, Real.rpow_def_of_pos hL0, hlogL]
    apply Real.exp_le_exp.2; linarith [hn1.1]
  have hKpow' : K1 ^ n1 ≤ L ^ τ :=
    hKpow.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  -- the number of steps of Part 2
  have hn2 : (n2 : ℝ) ≤ 1 + 9 * ℓ / (-Real.log (1 - cStar (1 + τ))) :=
    steps_part2 l1 hL0 hlogL hc0 (by linarith) ha0 hm0pos hm0' hK1 hτ0 hτ1 hT1 hC₁ haL l6 hn1.1 hA9
  have hsteps : (n1 : ℝ) + n2 ≤ (2 + 9 / (-Real.log (1 - cStar (1 + τ)))) * ℓ := by
    have e : (2 + 9 / (-Real.log (1 - cStar (1 + τ)))) * ℓ
        = 2 * ℓ + 9 * ℓ / (-Real.log (1 - cStar (1 + τ))) := by ring
    rw [e]; linarith [hn1.2]
  have hcount : (n1 : ℝ) + n2 ≤ L / 2 := by rw [← hL]; exact hsteps.trans l9
  -- energy
  have hbern : 1 - η / 10 ≤ (1 - 2 * (ℓ⁻¹) ^ 2) ^ n2 := by
    have hb := one_add_mul_le_pow (a := -(2 * (ℓ⁻¹) ^ 2)) (by linarith) n2
    have e1 : (n2 : ℝ) * (2 * (ℓ⁻¹) ^ 2)
        ≤ (1 + 9 * ℓ / (-Real.log (1 - cStar (1 + τ)))) * (2 * (ℓ⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_right hn2 (by positivity)
    have e2 : (1 : ℝ) + -(2 * (ℓ⁻¹) ^ 2) = 1 - 2 * (ℓ⁻¹) ^ 2 := by ring
    rw [e2] at hb
    have e3 : (1 + 9 * ℓ / (-Real.log (1 - cStar (1 + τ)))) * (2 * (ℓ⁻¹) ^ 2)
        = 2 * (ℓ⁻¹) ^ 2 * (1 + 9 * ℓ / (-Real.log (1 - cStar (1 + τ)))) := by ring
    linarith
  have hv0pos : 0 < s0.v := lt_of_lt_of_le (mul_pos hκ0 ha0) hκ
  have henergy : (1 - η / 2) * s0.v ≤ s.v := by
    have he : 0 ≤ 1 - η / 10 := by linarith
    have hx : 0 ≤ (1 - η / 10) * s0.v := mul_nonneg he hv0pos.le
    have e0 : (1 - η / 10) * ((1 - η / 10) * s0.v) ≤ (1 - (ℓ⁻¹) ^ 2) * ((1 - η / 10) * s0.v) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    have e1 : (1 - η / 10) * ((1 - η / 10) * ((1 - η / 10) * s0.v))
        ≤ (1 - 2 * (ℓ⁻¹) ^ 2) ^ n2 * ((1 - (ℓ⁻¹) ^ 2) * ((1 - η / 10) * s0.v)) :=
      mul_le_mul hbern e0 (mul_nonneg he hx) (pow_nonneg (by linarith) _)
    have e2 : 1 - η / 2 ≤ (1 - η / 10) * ((1 - η / 10) * (1 - η / 10)) := by
      have := l4_cube_bound (x := η / 10) (by linarith) (by linarith); linarith
    have e3 := mul_le_mul_of_nonneg_right e2 hv0pos.le
    have e4 : (1 - η / 10) * ((1 - η / 10) * (1 - η / 10)) * s0.v
        = (1 - η / 10) * ((1 - η / 10) * ((1 - η / 10) * s0.v)) := by ring
    linarith
  -- budget
  have hbud : s.m ≤ K2 * (s0.m * s0.a ^ (1 + τ) * L ^ τ) := by
    have hZ : max 1 ((s0.a / T) ^ (1 + τ)) ≤ s0.a ^ (1 + τ) := by
      apply max_le (Real.one_le_rpow ha1 (by linarith))
      exact Real.rpow_le_rpow (by positivity) (div_le_self ha0.le hT1) (by linarith)
    have hK20 : 0 ≤ K2 := by linarith
    calc s.m ≤ K2 * (K1 ^ n1 * s0.m) * max 1 ((s0.a / T) ^ (1 + τ)) := hA5
      _ ≤ K2 * (L ^ τ * s0.m) * s0.a ^ (1 + τ) := by
          apply mul_le_mul _ hZ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKpow' hm0pos.le) hK20
      _ = _ := by ring
  have hidx : (s.idx : ℝ) ≤ s0.idx + L / 2 := by
    have : (s.idx : ℝ) ≤ s0.idx + n1 + n2 := by exact_mod_cast hA6
    linarith
  have hhost : (s.host : ℝ) ≤ s0.host + (2 + 9 / (-Real.log (1 - cStar (1 + τ)))) * ℓ := by
    have : (s.host : ℝ) ≤ s0.host + n1 + n2 := by exact_mod_cast hA7
    linarith
  exact ⟨hsteps, henergy, hA2, hA1, hA4, hbud, hidx, hhost, hA10⟩

/-- **The scalar half of Lemma 4 of repeated-smoothing**, constants in the order of the statement.
`C9, Cw` are the absolute constants of eq. (9). The proof's constants `ξ`, `T` (and `c = cStar (1+τ)`), the
threshold `v_high`, the constant `K` and the threshold `L₀` depend only on `C9, Cw, κ, η, τ, C₁`.
For every `L ≥ L₀`, with `G = (log L)^{-2}`: the inequalities between the constants hold (`L4Cond`), and
for every input `(a, v, m)` with `a ≤ C₁L`, `L² ≤ m ≤ L⁶`, `κa ≤ v ≤ a`, `v ≥ v_high`, and every run of the
iteration (`n₁` steps of Part 1, then, from a state with `t/a ≤ G/2`, `n₂` steps of Part 2):
* `n₁ + n₂ ≤ K log L` ("`O(log L)` transitions"), the support index grows by at most `L/2` (so `ι ≤ L`
  from `ι_in ≤ L/2`), at most `K log L` changes of host (radius loss `≪ log L log(2dL)`);
* `v ≥ (1 - η/2) v_in`, `v ≤ a ≤ a_in`, `1 ≤ m ≤ K m_in a_in^{1+τ} L^τ` (the rank bound of (10));
* at either exit the output energy is at least `(1 - η) v_in` (the first line of (10));
* a state that is not an exit has a next step for every outcome of the shell selection and the sift. -/
theorem lemma4_scalar (C9 Cw : ℝ) (hC9 : 0 ≤ C9) (hCw : 0 ≤ Cw) (κ η τ C₁ : ℝ) (hκ0 : 0 < κ)
    (hκ1 : κ < 1 / 4) (hη0 : 0 < η) (hη1 : η < 1 / 4) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (hC₁ : 1 ≤ C₁) :
    ∃ ξ T vhigh K L₀ : ℝ, 0 < ξ ∧ 1 ≤ T ∧ 0 < K ∧ 1 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      L4Cond ⟨C9, Cw, η, ξ, T, 1 + τ, (Real.log L)⁻¹ ^ 2⟩ ∧
      ∀ s0 : L4State, s0.a ≤ C₁ * L → L ^ 2 ≤ s0.m → s0.m ≤ L ^ 6 → κ * s0.a ≤ s0.v →
        s0.v ≤ s0.a → vhigh ≤ s0.v →
      ∀ (n1 n2 : ℕ) (s1 s : L4State),
        Run (Coarse ⟨C9, Cw, η, ξ, T, 1 + τ, (Real.log L)⁻¹ ^ 2⟩) n1 s0 s1 →
        (n2 = 0 ∨ s1.t ≤ (Real.log L)⁻¹ ^ 2 / 2 * s1.a) →
        Run (Fine ⟨C9, Cw, η, ξ, T, 1 + τ, (Real.log L)⁻¹ ^ 2⟩) n2 s1 s →
        (n1 : ℝ) + n2 ≤ K * Real.log L ∧ (1 - η / 2) * s0.v ≤ s.v ∧ s.v ≤ s.a ∧ s.a ≤ s0.a ∧
        1 ≤ s.m ∧ s.m ≤ K * (s0.m * s0.a ^ (1 + τ) * L ^ τ) ∧
        (s.idx : ℝ) ≤ s0.idx + L / 2 ∧ (s.host : ℝ) ≤ s0.host + K * Real.log L ∧
        (s.t ≤ T → (1 - η) * s0.v ≤ s.v - Real.log 2) ∧
        (s.a / 2 ≤ s.v → s.m ≤ η * s.a / 100 → (1 - η) * s0.v ≤ s.v - 2 * s.m - Real.log 4) ∧
        (T < s.t → ¬ (s.a / 2 ≤ s.v ∧ s.m ≤ η * s.a / 100) → ∀ d : SiftData C9 Cw s,
          (n2 = 0 → (Real.log L)⁻¹ ^ 2 / 2 * s.a < s.t →
            ∃ s', Coarse ⟨C9, Cw, η, ξ, T, 1 + τ, (Real.log L)⁻¹ ^ 2⟩ s s') ∧
          ((1 ≤ n2 ∨ s.t ≤ (Real.log L)⁻¹ ^ 2 / 2 * s.a) →
            ∃ s', Fine ⟨C9, Cw, η, ξ, T, 1 + τ, (Real.log L)⁻¹ ^ 2⟩ s s')) := by
  obtain ⟨ξ, hξ0, hμ, T, Gm, hGm, hcond⟩ := l4cond_exists C9 Cw hC9 hCw κ η τ hκ0 hκ1 hη0 hη1 hτ0
  have hϑ : 1 < 1 + τ := by linarith
  have hCm := hcond Gm hGm le_rfl
  have hT1 : 1 ≤ T := hCm.T_ge
  have hξ1 : ξ ≤ 1 / 20 := hCm.ξ_le
  have hc0 := cStar_pos hϑ
  have hc1 := cStar_lt hϑ
  have hlξ : 0 < -Real.log (1 - ξ) := by
    have := Real.log_neg (by linarith : 0 < 1 - ξ) (by linarith); linarith
  have hlc : 0 < -Real.log (1 - cStar (1 + τ)) := by
    have := Real.log_neg (by linarith : 0 < 1 - cStar (1 + τ)) (by linarith); linarith
  have hK1 : 1 ≤ K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ 1 :=
    K1c_ge (P := ⟨C9, Cw, η, ξ, T, 1 + τ, Gm⟩) hCm.coarse (by norm_num)
  have hK2 : 1 ≤ K2c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ := K2c_ge (P := ⟨C9, Cw, η, ξ, T, 1 + τ, Gm⟩) hCm
  have hev := eventually_large C₁ η τ ((1 - η / 10) * κ) (-Real.log (1 - ξ))
    (-Real.log (1 - cStar (1 + τ))) (Real.log (K1c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩ 1)) Gm hη0 hτ0 hlξ hlc
    (Real.log_nonneg hK1) hGm
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually hev)
  have hKA : 0 < 2 + 9 / (-Real.log (1 - cStar (1 + τ))) := by positivity
  refine ⟨ξ, T, max 1 (4 / η),
    max (K2c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩) (2 + 9 / (-Real.log (1 - cStar (1 + τ)))), max L₁ 2,
    hξ0, hT1, lt_of_lt_of_le hKA (le_max_right _ _), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    ?_⟩
  intro L hL
  have hlarge := hL₁ L (le_trans (le_max_left _ _) hL)
  have hL0 : 0 < L := by linarith [le_max_right L₁ 2]
  have hexp : Real.exp (Real.log L) = L := Real.exp_log hL0
  have hℓ1 : 1 ≤ Real.log L := hlarge.1
  have hG0 : 0 < (Real.log L)⁻¹ ^ 2 := by positivity
  have hC := hcond _ hG0 hlarge.2.2.1
  refine ⟨hC, ?_⟩
  intro s0 haL hm0 hm0' hκ hva hvh n1 n2 s1 s r1 hsw r2
  have hv1 : 1 ≤ s0.v := le_trans (le_max_left _ _) hvh
  have hv4 : 4 / η ≤ s0.v := le_trans (le_max_right _ _) hvh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := lemma4_scalar_of_large hκ0 hη0 hη1 hτ0 hτ1 hC₁ hμ
    hcond hexp hlarge (by linarith) haL hm0 hm0' hκ hva r1 hsw r2
  obtain ⟨e1, e2⟩ := l4_exit_energy (a := s.a) (m := s.m) hη0 (by linarith) hv4 c2
  have hX : 0 ≤ s0.m * s0.a ^ (1 + τ) * L ^ τ := by
    have h1 : 0 ≤ s0.m := le_trans (by positivity) hm0
    have h2 : 0 ≤ s0.a ^ (1 + τ) := Real.rpow_nonneg (by linarith) _
    have h3 : 0 ≤ L ^ τ := Real.rpow_nonneg hL0.le _
    positivity
  have hsa : 0 < s.a := by
    have : 0 < (1 - η / 2) * s0.v := mul_pos (by linarith) (by linarith)
    linarith
  have hG48 : (Real.log L)⁻¹ ^ 2 < 1 / 48 := lt_of_le_of_lt hC.G_le (GStar_lt hϑ)
  refine ⟨c1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)), c2, c3, c4, c5,
    c6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX), c7,
    c8.trans (by
      have := mul_le_mul_of_nonneg_right (le_max_right (K2c ⟨C9, Cw, η, ξ, T, 1 + τ, 0⟩)
        (2 + 9 / (-Real.log (1 - cStar (1 + τ))))) (by linarith : (0 : ℝ) ≤ Real.log L)
      linarith), fun _ => e1, e2, ?_⟩
  intro hT hne d
  refine ⟨fun _ hG => coarse_progress hT hG d, ?_⟩
  intro h
  have hGa : s.t < (Real.log L)⁻¹ ^ 2 * s.a := by
    rcases h with h | h
    · exact c9 h
    · have : 0 < (Real.log L)⁻¹ ^ 2 / 2 * s.a := by positivity
      linarith
  have hE : η * s.a / 100 < s.m := by
    by_contra hle; push_neg at hle
    apply hne
    refine ⟨?_, hle⟩
    have h1 : (Real.log L)⁻¹ ^ 2 * s.a ≤ 1 / 48 * s.a := mul_le_mul_of_nonneg_right hG48.le hsa.le
    unfold L4State.t at hGa; linarith
  exact fine_progress hC hsa hT hGa hE d

end LeanProofs.E142.RepeatedSmoothing
