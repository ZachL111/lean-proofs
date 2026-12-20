import LeanProofs.Common.IncrRPLocalContractionBest
import LeanProofs.Common.IncrRPLocalContractionShellSift


/-!
# The local contraction claim: `lim σ > 0` (RP lines 561-566)

`sigma_pos`: there is `σ_0 > 0` with `σ_n ≥ σ_0` for `𝒰`-almost every `n`. The text's argument: the shell of the
initial state has `d_1 + d_2 = t + O(log(2+t))`; Lemma 2.3 at `p_0 = ⌊4m/t⌋` gives two reachable states (budgets
at most `(5 + o(1))m`, caps `a` and `a - (1+o(1))t`) whose gaps sum to at most `(3/2 + o(1))t`; if `σ → 0`, then
(sec2-fail-lb) forces the sum to be at least `(2 - o(1))t`. Here the budgets are raised to `max(cost, m) ∈ [m, 6m]`
(any valid budget is allowed) and the numbers are `1.65 t` against `1.53 t`.
-/

open scoped BigOperators
open Filter Topology

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis

namespace CxSeq

variable {B : ℝ} (S : CxSeq B)

theorem t_large (T : ℝ) : ∀ᶠ n in (𝒰 : Filter ℕ), T ≤ S.t n := by
  obtain ⟨N, hN⟩ := exists_nat_gt T
  filter_upwards [eventually_ge N] with n hn
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith [S.t_gt n]

theorem m_div_t_large (M : ℝ) : ∀ᶠ n in (𝒰 : Filter ℕ), M ≤ S.m n / S.t n := by
  obtain ⟨N, hN⟩ := exists_nat_gt M
  filter_upwards [eventually_ge N] with n hn
  have h1 := S.t_div_m n
  have ht := S.t_pos n
  have hm := S.m_pos n
  have hG0 : G0 n ≤ 1 / ((n : ℝ) + 1) := by
    unfold G0
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  rw [div_le_iff₀ hm] at h1
  rw [le_div_iff₀ ht]
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : S.t n ≤ S.m n / ((n : ℝ) + 1) := by
    calc S.t n ≤ G0 n * S.m n := h1
      _ ≤ 1 / ((n : ℝ) + 1) * S.m n := mul_le_mul_of_nonneg_right hG0 hm.le
      _ = S.m n / ((n : ℝ) + 1) := by ring
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith

theorem log_small {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∀ᶠ n in (𝒰 : Filter ℕ), c * Real.log (2 + S.t n) ≤ δ * S.t n := by
  filter_upwards [S.t_large (max 2 (16 * c ^ 2 / δ ^ 2 + 1))] with n hn
  have ht2 : 2 ≤ S.t n := le_trans (le_max_left _ _) hn
  have htc : 16 * c ^ 2 / δ ^ 2 ≤ S.t n := by linarith [le_max_right 2 (16 * c ^ 2 / δ ^ 2 + 1)]
  have hlog : Real.log (2 + S.t n) ≤ (2 + S.t n) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have hsq : (2 + S.t n) ^ (1 / 2 : ℝ) ≤ (2 * S.t n) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  set r := (S.t n) ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hrr : r * r = S.t n := by
    rw [hr, ← Real.rpow_add (by linarith)]; norm_num
  have h2r : (2 * S.t n) ^ (1 / 2 : ℝ) ≤ 2 * r := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have : (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this hr0
  -- `4c ≤ δ r`
  have hcr : 4 * c ≤ δ * r := by
    by_contra hlt
    rw [not_le] at hlt
    have h0 : 0 ≤ δ * r := mul_nonneg hδ.le hr0
    have h1 : (δ * r) * (δ * r) < (4 * c) * (4 * c) := mul_self_lt_mul_self h0 hlt
    have h2 : (δ * r) * (δ * r) = δ ^ 2 * S.t n := by rw [← hrr]; ring
    rw [div_le_iff₀ (by positivity)] at htc
    nlinarith
  calc c * Real.log (2 + S.t n) ≤ c * ((2 + S.t n) ^ (1 / 2 : ℝ) / (1 / 2)) := mul_le_mul_of_nonneg_left hlog hc
    _ ≤ c * (2 * (2 * r)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        rw [div_le_iff₀ (by norm_num)]; linarith
    _ = (4 * c) * r := by ring
    _ ≤ (δ * r) * r := mul_le_mul_of_nonneg_right hcr hr0
    _ = δ * S.t n := by rw [mul_assoc, hrr]

theorem energy_large (V : ℝ) : ∀ᶠ n in (𝒰 : Filter ℕ), V ≤ lcEnergy (S.s n) := by
  filter_upwards [S.t_large V] with n hn
  have ht := S.t_eq n
  have hlam := S.lam_lt n
  have hG := S.Gg_le n
  have hG0 : G0 n ≤ 1 / 2 := by
    unfold G0; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have hlam2 : S.lam n ≤ 1 / 2 := by linarith
  have hv : lcEnergy (S.s n) = S.a n - S.t n := by unfold t lcGap a; ring
  have ha := S.a_pos n
  rw [hv]
  have : S.t n ≤ S.a n / 2 := by rw [ht]; nlinarith
  linarith [S.t_pos n]

theorem reach_one {n : ℕ} {X κ : ℝ} {e : LCState (S.G n)} (hst : LCStep (S.U n) (S.s n) e)
    (hm1 : e.m ≤ X * S.m n) (hm2 : S.m n ≤ X * e.m) (hcap : S.a n - κ * S.t n ≤ e.a) :
    S.Reach n 1 X κ e :=
  ⟨1, le_rfl, (LCReachN.refl _ _ _).snoc hst hm1, hm2, hcap⟩

/-- `lim σ > 0` (lines 561-566). -/
theorem sigma_pos (hB : 0 < B) (hB1 : B ≤ 1) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ᶠ n in (𝒰 : Filter ℕ), σ₀ ≤ S.σ n := by
  obtain ⟨σL, hσL, hlim⟩ := exists_lim (u := S.σ) (lo := 0) (hi := 1)
    (Filter.Eventually.of_forall fun n => ⟨(S.σ_pos hB n).le, S.σ_le_one n⟩)
  rcases lt_or_eq_of_le hσL.1 with hpos | hzero
  · refine ⟨σL / 2, by positivity, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.1 hlim) (σL / 2) (by positivity)] with n hn
    rw [Real.dist_eq, abs_lt] at hn; linarith
  exfalso
  obtain ⟨Kc, Kw, hKw, hss⟩ := shell_sift
  set σs := ((6 / 5 : ℝ) ^ B - 1) / 5 with hσs
  have hσs0 : 0 < σs := by
    have : 1 < (6 / 5 : ℝ) ^ B := Real.one_lt_rpow (by norm_num) hB
    simp only [hσs]; linarith
  have hsmall : ∀ᶠ n in (𝒰 : Filter ℕ), S.σ n < σs := by
    filter_upwards [(Metric.tendsto_nhds.1 hlim) σs hσs0] with n hn
    rw [Real.dist_eq, ← hzero, abs_lt] at hn; linarith
  have hall := hsmall.and ((epsn_small hB (by norm_num : (0:ℝ) < 1 / 100)).and
    ((S.fail_reach (k := 1) hB hB1 (by norm_num : (1:ℝ) ≤ 6) (by norm_num : (0:ℝ) ≤ 2)).and
    ((S.energy_large (1 + Real.log 2)).and ((S.m_div_t_large 100).and
    ((S.log_small hKw (by norm_num : (0:ℝ) < 1 / 100)).and (S.t_large (100 * (|Kc| + 4))))))))
  obtain ⟨n, hσn, hε, hfail, hv, hmt, hlogt, htbig⟩ := hall.exists
  have ht := S.t_pos n
  have hm := S.m_pos n
  have hm100 : 100 * S.t n ≤ S.m n := by rwa [le_div_iff₀ ht] at hmt
  have hj : ((S.s n).j : ℝ) ≤ S.U n := by have := S.j_add n; push_cast at this; linarith
  set p₀ := ⌊4 * S.m n / S.t n⌋₊ with hp₀
  have hp₀le : (p₀ : ℝ) ≤ 4 * S.m n / S.t n := Nat.floor_le (by positivity)
  have hp₀ge : 4 * S.m n / S.t n - 1 < p₀ := by have := Nat.lt_floor_add_one (4 * S.m n / S.t n); linarith
  have hmt' : 100 ≤ S.m n / S.t n := hmt
  have hp₀1 : 1 ≤ p₀ := by
    have : (1:ℝ) < p₀ := by
      have : 4 * S.m n / S.t n = 4 * (S.m n / S.t n) := by ring
      linarith
    exact_mod_cast this.le
  obtain ⟨d₁, d₂, cX, cY, hd₁, hd₂, hd₁le, hd12, hcX, hcY, hcX1, hcY1, hsucc⟩ :=
    hss (S.G n) (S.odd n) (S.U n) (S.s n) (S.hU10 n) (S.valid n) hj (S.energy_pos n) hv p₀ hp₀1
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog8 : Real.log 8 < 3 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog16 : Real.log 16 < 3 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast
    have := Real.log_two_lt_d9; linarith
  have ht400 : 400 ≤ S.t n := by linarith [abs_nonneg Kc]
  have hKct : 4 * (S.m n / S.t n) * |Kc| ≤ S.m n / 25 := by
    have h1 : 4 * |Kc| ≤ S.t n / 25 := by linarith [abs_nonneg Kc]
    have : 4 * (S.m n / S.t n) * |Kc| = (S.m n / S.t n) * (4 * |Kc|) := by ring
    rw [this]
    calc (S.m n / S.t n) * (4 * |Kc|) ≤ (S.m n / S.t n) * (S.t n / 25) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = S.m n / 25 := by field_simp
  have hgapt : lcGap (S.s n) = S.t n := rfl
  have hmm : (S.s n).m = S.m n := rfl
  rw [hgapt] at hd₁le hd12
  rw [hmm] at hcX hcY
  have hd1t : d₁ ≤ S.t n + |Kc| := le_trans hd₁le (by linarith [le_abs_self Kc])
  have hd2t : d₂ ≤ S.t n + S.t n / 100 := by linarith
  -- the costs are at most `6m`
  have hcX6 : cX ≤ 6 * S.m n := by
    have h1 : (p₀ : ℝ) * d₁ ≤ 4 * (S.m n / S.t n) * (S.t n + |Kc|) := by
      have : (p₀ : ℝ) ≤ 4 * (S.m n / S.t n) := by
        rw [show 4 * (S.m n / S.t n) = 4 * S.m n / S.t n by ring]; exact hp₀le
      exact mul_le_mul this hd1t hd₁ (by positivity)
    have h2 : 4 * (S.m n / S.t n) * (S.t n + |Kc|) = 4 * S.m n + 4 * (S.m n / S.t n) * |Kc| := by
      field_simp
    linarith
  have hcY6 : cY ≤ 6 * S.m n := by
    have h1 : (p₀ : ℝ) * d₂ ≤ 4 * (S.m n / S.t n) * (S.t n + S.t n / 100) := by
      have : (p₀ : ℝ) ≤ 4 * (S.m n / S.t n) := by
        rw [show 4 * (S.m n / S.t n) = 4 * S.m n / S.t n by ring]; exact hp₀le
      exact mul_le_mul this hd2t hd₂ (by positivity)
    have h2 : 4 * (S.m n / S.t n) * (S.t n + S.t n / 100) = 4.04 * S.m n := by field_simp; ring
    linarith
  set MX := max cX (S.m n) with hMX
  set MY := max cY (S.m n) with hMY
  obtain ⟨eX, eY, hX, hY, hmX, hmY, haY, haX, hgap⟩ := hsucc MX MY (le_max_left _ _) (le_max_left _ _)
  rw [hmm] at hgap
  have hRX : S.Reach n 1 6 2 eX := S.reach_one hX (by rw [hmX]; exact max_le hcX6 (by linarith))
    (by rw [hmX]; linarith [le_max_right cX (S.m n)]) (by
      rw [haX]; show S.a n - 2 * S.t n ≤ (S.s n).a - d₁ - d₂
      have : (S.s n).a = S.a n := rfl
      linarith)
  have hRY : S.Reach n 1 6 2 eY := S.reach_one hY (by rw [hmY]; exact max_le hcY6 (by linarith))
    (by rw [hmY]; linarith [le_max_right cY (S.m n)]) (by
      rw [haY]; show S.a n - 2 * S.t n ≤ S.a n; linarith)
  -- `τ ≥ (5/6) t` at budget ratios in `[1, 6]`
  have hτ : ∀ x : ℝ, 1 ≤ x → x ≤ 6 → 5 / 6 * S.t n ≤ S.τ n x := by
    intro x hx1 hx6
    have hw0 := S.w_pos hB n (x := x) (by linarith)
    have hw : S.w n x ≤ (6 / 5 : ℝ) ^ B := by
      unfold w
      have := S.σ_pos hB n
      have e : S.b n = 1 - S.σ n := by unfold σ; ring
      rw [e]
      have : S.σ n * x ≤ S.σ n * 6 := mul_le_mul_of_nonneg_left hx6 (S.σ_pos hB n).le
      simp only [hσs] at hσn
      linarith
    have hwp : S.w n x ^ (1 / B) ≤ 6 / 5 := by
      calc S.w n x ^ (1 / B) ≤ ((6 / 5 : ℝ) ^ B) ^ (1 / B) :=
            Real.rpow_le_rpow hw0.le hw (by positivity)
        _ = 6 / 5 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hB.ne', Real.rpow_one]
    unfold τ
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hw0 _)]
    nlinarith
  have hxX : 1 ≤ eX.m / S.m n ∧ eX.m / S.m n ≤ 6 := by
    rw [hmX, le_div_iff₀ hm, div_le_iff₀ hm]
    exact ⟨by linarith [le_max_right cX (S.m n)], max_le (by linarith) (by linarith)⟩
  have hxY : 1 ≤ eY.m / S.m n ∧ eY.m / S.m n ≤ 6 := by
    rw [hmY, le_div_iff₀ hm, div_le_iff₀ hm]
    exact ⟨by linarith [le_max_right cY (S.m n)], max_le (by linarith) (by linarith)⟩
  have hfX := hfail eX hRX
  have hfY := hfail eY hRY
  have hτX := hτ _ hxX.1 hxX.2
  have hτY := hτ _ hxY.1 hxY.2
  have hε0 := epsn_nonneg hB n
  have hlowX : 0.99 * (5 / 6 * S.t n) ≤ lcGap eX := by
    have : 0.99 * (5 / 6 * S.t n) ≤ (1 - epsn (B := B) n) * S.τ n (eX.m / S.m n) :=
      mul_le_mul (by linarith) hτX (by positivity) (by linarith)
    linarith
  have hlowY : 0.99 * (5 / 6 * S.t n) ≤ lcGap eY := by
    have : 0.99 * (5 / 6 * S.t n) ≤ (1 - epsn (B := B) n) * S.τ n (eY.m / S.m n) :=
      mul_le_mul (by linarith) hτY (by positivity) (by linarith)
    linarith
  -- the upper bound
  have hp0pos : (0:ℝ) < p₀ := by exact_mod_cast hp₀1
  have hDelta : 2 * ((S.m n + Real.log 2) / p₀) ≤ 0.51 * S.t n := by
    have hp399 : 3.99 * (S.m n / S.t n) ≤ p₀ := by
      have : 4 * S.m n / S.t n = 4 * (S.m n / S.t n) := by ring
      linarith
    rw [show 2 * ((S.m n + Real.log 2) / p₀) = (2 * (S.m n + Real.log 2)) / p₀ by ring,
      div_le_iff₀ hp0pos]
    have h1 : 0.51 * S.t n * (3.99 * (S.m n / S.t n)) = 2.0349 * S.m n := by field_simp; ring
    have h2 : 0.51 * S.t n * (3.99 * (S.m n / S.t n)) ≤ 0.51 * S.t n * p₀ :=
      mul_le_mul_of_nonneg_left hp399 (by positivity)
    linarith
  have hd12' : d₁ + d₂ ≤ S.t n + S.t n / 100 := by linarith
  linarith
