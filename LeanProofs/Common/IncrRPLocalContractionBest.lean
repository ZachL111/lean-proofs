import LeanProofs.Common.IncrRPLocalContractionLimits


/-!
# The local contraction claim: `ℛ`, `C ≥ 1`, and (sec2-best-level) (RP lines 567-579)

* `pair_props`: eventually every pair `(D, E)` at index `n` has `D, E ≥ 0` and `D + E ≥ 1 - ε_n`
  (`d_1, d_2 ≥ 0`, `d_1 + d_2 ≥ t'` and (sec2-fail-lb)).
* `Rset_props` (`D, E ≥ 0`, `D + E ≥ 1` on `ℛ`), `Rset_nonempty`, `one_le_Cval` (`C ≥ 1`), `Cval_le`, `Cval_approx`.
* `best_level`: (sec2-best-level) for fixed `θ > 0` and fixed bounds, uniformly over the states and levels at
  index `n`, `𝒰`-eventually: `θD + E ≥ Cθ/(1+θ) - ε`. The text's proof (line 579): a violating subsequence has
  bounded pairs, hence a limit pair in `ℛ`, which contradicts the definition of `C`.
-/

open scoped BigOperators
open Filter Topology

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis

namespace CxSeq

variable {B : ℝ} (S : CxSeq B)

theorem Reach.valid {n k : ℕ} {X κ : ℝ} {e : LCState (S.G n)} (he : S.Reach n k X κ e) :
    e.Valid (S.U n) ∧ 1 ≤ e.m :=
  let ⟨_, _, hr, _, _⟩ := he
  ⟨(hr.valid (S.U_ge_one n) (S.valid n)).1, (hr.valid (S.U_ge_one n) (S.valid n)).2.2⟩

theorem Reach.ratio_pos {n k : ℕ} {X κ : ℝ} {e : LCState (S.G n)} (he : S.Reach n k X κ e) :
    0 ≤ e.m / S.m n :=
  div_nonneg (by linarith [(Reach.valid S he).2]) (S.m_pos n).le

theorem pair_props (hB : 0 < B) (hB1 : B ≤ 1) {k : ℕ} {X κ : ℝ} (hX : 1 ≤ X) (hκ : 0 ≤ κ) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ S.P n k X κ, 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ 1 - epsn (B := B) n ≤ z.1 + z.2 := by
  filter_upwards [S.fail_reach (k := k) hB hB1 hX hκ] with n hn z hz
  obtain ⟨e, he, T, ℓ, ⟨hT, hℓ⟩, rfl⟩ := hz
  have hv := (Reach.valid S he).1
  have hτ := S.τ_pos hB n (Reach.ratio_pos S he)
  have h1 := level_d1_nonneg hv hT hℓ
  have h2 := level_d2_nonneg hv hT hℓ
  have h3 := level_gap_le hv hT hℓ
  have h4 := hn e he
  unfold pair
  refine ⟨div_nonneg h1 hτ.le, div_nonneg h2 hτ.le, ?_⟩
  rw [← add_div, le_div_iff₀ hτ]
  linarith

theorem Rset_props (hB : 0 < B) (hB1 : B ≤ 1) {z : ℝ × ℝ} (hz : z ∈ S.Rset) :
    0 ≤ z.1 ∧ 0 ≤ z.2 ∧ 1 ≤ z.1 + z.2 := by
  obtain ⟨k, X, κ, hX, hκ, hz⟩ := hz
  have key : ∀ ε : ℝ, 0 < ε → -ε < z.1 ∧ -ε < z.2 ∧ 1 - 3 * ε < z.1 + z.2 := by
    intro ε hε
    obtain ⟨n, ⟨z', hz'P, h1, h2⟩, hprops, heps⟩ :=
      ((hz ε hε).and ((S.pair_props hB hB1 hX hκ).and (epsn_small hB hε))).exists
    obtain ⟨p1, p2, p3⟩ := hprops z' hz'P
    rw [abs_lt] at h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; rw [not_le] at h; have := (key (-z.1) (by linarith)).1; linarith
  · by_contra h; rw [not_le] at h; have := (key (-z.2) (by linarith)).2.1; linarith
  · by_contra h; rw [not_le] at h
    have := (key ((1 - (z.1 + z.2)) / 3) (by linarith)).2.2; linarith

theorem energy_pos (n : ℕ) : 0 < (S.s n).β * l2sq (conv (S.s n).f (S.s n).q) := by
  have hv := S.valid n
  have h0 : 0 ≤ (S.s n).β * l2sq (conv (S.s n).f (S.s n).q) :=
    mul_nonneg hv.2.2.2.2.2.1.le (Finset.expect_nonneg fun x _ => sq_nonneg _)
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have hl := S.lam_lt n
    have hG := S.Gg_le n
    have hlam : S.lam n = 1 := by
      unfold lam lcLam lcGap lcEnergy
      rw [← h, Real.log_zero, sub_zero, div_self (show (S.s n).a ≠ 0 from (S.a_pos n).ne')]
    have : G0 n < 1 := by
      unfold G0; rw [div_lt_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    linarith

theorem Rset_nonempty (hB : 0 < B) : ∃ z, z ∈ S.Rset := by
  classical
  -- the crude level at the initial state
  set T : ∀ n, Finset (S.G n) := fun n => Finset.univ.filter fun x =>
    Real.exp (lcEnergy (S.s n) - Real.log 2) ≤ (S.s n).β * conv (S.s n).f (S.s n).q x with hT
  have hcrude := fun n => crude_level (S.valid n) (S.energy_pos n)
  set E : ℕ → ℝ := fun n => (S.pair n (S.s n) (T n) (lcEnergy (S.s n) - Real.log 2)).2 with hE
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hEb : ∀ n, E n ∈ Set.Icc 0 3 := by
    intro n
    have ht := S.t_pos n
    have hτ : S.τ n ((S.s n).m / S.m n) = S.t n := by
      rw [show (S.s n).m / S.m n = 1 from div_self (S.m_pos n).ne', S.τ_one]
    simp only [hE, pair, hτ]
    have h2 := level_d2_nonneg (S.valid n) (hcrude n).1.1 (hcrude n).1.2
    have h3 := (hcrude n).2
    have htg := S.t_gt n
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨div_nonneg h2 ht.le, ?_⟩
    rw [div_le_iff₀ ht]
    have : lcGap (S.s n) = S.t n := rfl
    linarith
  obtain ⟨E₀, -, hlim⟩ := exists_lim (Filter.Eventually.of_forall hEb)
  refine ⟨(1, E₀), 0, 1, 0, le_rfl, le_rfl, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hEε : ∀ᶠ n in (𝒰 : Filter ℕ), |E n - E₀| < ε := by
    have := (Metric.tendsto_nhds.1 hlim) ε hε
    filter_upwards [this] with n hn; rwa [Real.dist_eq] at hn
  filter_upwards [hEε, eventually_ge N] with n hn hnN
  refine ⟨S.pair n (S.s n) (T n) (lcEnergy (S.s n) - Real.log 2), ⟨S.s n, ⟨0, le_rfl,
    LCReachN.refl _ _ _, by rw [one_mul]; rfl, by rw [zero_mul, sub_zero]; rfl⟩, T n, _, (hcrude n).1, rfl⟩,
    ?_, hn⟩
  -- the first coordinate is `(t + log 2)/t`
  have ht := S.t_pos n
  have hτ : S.τ n ((S.s n).m / S.m n) = S.t n := by
    rw [show (S.s n).m / S.m n = 1 from div_self (S.m_pos n).ne', S.τ_one]
  simp only [pair, hτ]
  have e1 : ((S.s n).a - (lcEnergy (S.s n) - Real.log 2)) / S.t n - 1 = Real.log 2 / S.t n := by
    have : S.t n = (S.s n).a - lcEnergy (S.s n) := rfl
    field_simp; rw [this]; ring
  rw [e1, abs_of_pos (div_pos (Real.log_pos (by norm_num)) ht), div_lt_iff₀ ht]
  have htg := S.t_gt n
  have : (N : ℝ) ≤ n := by exact_mod_cast hnN
  rw [div_lt_iff₀ hε] at hN
  nlinarith

theorem Yset_nonempty (hB : 0 < B) : S.Yset.Nonempty := by
  obtain ⟨z, hz⟩ := S.Rset_nonempty hB
  exact ⟨_, z, hz, 1 / 2, by norm_num, by norm_num, rfl⟩

theorem one_le_Yset (hB : 0 < B) (hB1 : B ≤ 1) : ∀ y ∈ S.Yset, 1 ≤ y := by
  rintro y ⟨z, hz, r, hr0, hr1, rfl⟩
  obtain ⟨h1, h2, h3⟩ := S.Rset_props hB hB1 hz
  have a1 : z.1 ≤ z.1 / (1 - r) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have a2 : z.2 ≤ z.2 / r := by
    rw [le_div_iff₀ hr0]; nlinarith
  linarith

theorem one_le_Cval (hB : 0 < B) (hB1 : B ≤ 1) : 1 ≤ S.Cval :=
  le_csInf (S.Yset_nonempty hB) (S.one_le_Yset hB hB1)

theorem Cval_le (hB : 0 < B) (hB1 : B ≤ 1) {z : ℝ × ℝ} (hz : z ∈ S.Rset) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    S.Cval ≤ z.1 / (1 - r) + z.2 / r :=
  csInf_le ⟨1, S.one_le_Yset hB hB1⟩ ⟨z, hz, r, hr0, hr1, rfl⟩

theorem Cval_approx (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ S.Rset, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z.1 / (1 - r) + z.2 / r < S.Cval + ε := by
  obtain ⟨y, ⟨z, hz, r, hr0, hr1, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt (S.Yset_nonempty hB) (lt_add_of_pos_right S.Cval hε)
  exact ⟨z, hz, r, hr0, hr1, hy⟩

/-- (sec2-best-level), line 577. -/
theorem best_level (hB : 0 < B) (hB1 : B ≤ 1) {k : ℕ} {X κ : ℝ} (hX : 1 ≤ X) (hκ : 0 ≤ κ) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ S.P n k X κ, S.Cval * θ / (1 + θ) - ε ≤ θ * z.1 + z.2 := by
  classical
  by_contra hcon
  have hbad : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ z ∈ S.P n k X κ, θ * z.1 + z.2 < S.Cval * θ / (1 + θ) - ε := by
    rw [← Ultrafilter.eventually_not] at hcon
    filter_upwards [hcon] with n hn
    push Not at hn; exact hn
  set C := S.Cval with hC
  have hC1 : 1 ≤ C := S.one_le_Cval hB hB1
  set zf : ℕ → ℝ × ℝ := fun n =>
    if h : ∃ z ∈ S.P n k X κ, θ * z.1 + z.2 < C * θ / (1 + θ) - ε then h.choose else 0 with hzf
  have hzfP : ∀ᶠ n in (𝒰 : Filter ℕ), zf n ∈ S.P n k X κ ∧ θ * (zf n).1 + (zf n).2 < C * θ / (1 + θ) - ε := by
    filter_upwards [hbad] with n hn
    simp only [hzf, dif_pos hn]
    exact hn.choose_spec
  have hbd : ∀ᶠ n in (𝒰 : Filter ℕ), (zf n).1 ∈ Set.Icc 0 C ∧ (zf n).2 ∈ Set.Icc 0 C := by
    filter_upwards [hzfP, S.pair_props hB hB1 hX hκ] with n hn hp
    obtain ⟨p1, p2, -⟩ := hp _ hn.1
    have h2 := hn.2
    have hθC : C * θ / (1 + θ) ≤ C := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    refine ⟨⟨p1, ?_⟩, ⟨p2, by nlinarith⟩⟩
    by_contra h; rw [not_le] at h
    have : θ * C < θ * (zf n).1 := mul_lt_mul_of_pos_left h hθ
    have : C * θ / (1 + θ) ≤ θ * C := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ θ * θ * C := mul_nonneg (mul_nonneg hθ.le hθ.le) (by linarith)
      nlinarith
    linarith
  obtain ⟨D, -, hD⟩ := exists_lim (u := fun n => (zf n).1) (hbd.mono fun n h => h.1)
  obtain ⟨E, -, hE⟩ := exists_lim (u := fun n => (zf n).2) (hbd.mono fun n h => h.2)
  have hmem : (D, E) ∈ S.Rset := by
    refine ⟨k, X, κ, hX, hκ, fun ε' hε' => ?_⟩
    have h1 := (Metric.tendsto_nhds.1 hD) ε' hε'
    have h2 := (Metric.tendsto_nhds.1 hE) ε' hε'
    filter_upwards [hzfP, h1, h2] with n hn hn1 hn2
    rw [Real.dist_eq] at hn1 hn2
    exact ⟨zf n, hn.1, hn1, hn2⟩
  have hlimle : θ * D + E ≤ C * θ / (1 + θ) - ε := by
    have ht : Tendsto (fun n => θ * (zf n).1 + (zf n).2) (𝒰 : Filter ℕ) (𝓝 (θ * D + E)) :=
      (hD.const_mul θ).add hE
    exact le_of_tendsto ht (hzfP.mono fun n h => h.2.le)
  have hr0 : 0 < θ / (1 + θ) := by positivity
  have hr1 : θ / (1 + θ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hle := S.Cval_le hB hB1 hmem hr0 hr1
  have e : D / (1 - θ / (1 + θ)) + E / (θ / (1 + θ)) = (1 + θ) / θ * (θ * D + E) := by
    field_simp; ring
  rw [e] at hle
  have : (1 + θ) / θ * (θ * D + E) ≤ (1 + θ) / θ * (C * θ / (1 + θ) - ε) :=
    mul_le_mul_of_nonneg_left hlimle (by positivity)
  have e2 : (1 + θ) / θ * (C * θ / (1 + θ) - ε) = C - (1 + θ) / θ * ε := by field_simp
  have : 0 < (1 + θ) / θ * ε := by positivity
  linarith

end CxSeq

end LeanProofs.IncrRP
