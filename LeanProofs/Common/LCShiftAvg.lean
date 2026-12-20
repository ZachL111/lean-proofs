import LeanProofs.Common.BohrAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The local contraction claim, (sec2-shift-avg) at one state (RP lines 581-590)

At a state with `β g ≤ e^a`, a density `r` on `{g > 0}`, and a lower bound `κ_θ` for `θ d_1 + d_2` over all
nonempty levels `(S, ℓ)` of the state, `θ 𝔼_r[a - log(βg)] + 𝔼_r log(r/g) ≥ κ_θ - θ - 2 - log(2 + 𝔼_r[a - log βg])`.

The text's route: levels `S_k = {k ≤ a - log(βg) < k+1}`, `d_1(S_k) = k + 1`, `d_2(S_k) ≤ 1 - log g_k`, the chain
rule `Σ r_k log(1/g_k) ≤ 𝔼_r log(r/g) + H((r_k))`, and the maximum-entropy bound `H ≤ log(1+μ) + 1` for a law on
`ℕ` of mean `μ`. Here the chain rule and the entropy bound are merged into one Gibbs inequality,
`𝔼_r log(r/g) ≥ 𝔼_r log w` for any `w ≥ 0` with `𝔼 g w ≤ 1`, applied to `w = ρ_k/g_k` on `S_k`, with the
geometric weights `ρ_k = (1-γ)γ^k`, `γ = M/(1+M)`, `M = 𝔼_r[a - log βg] + 1`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis.LC

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Geometric weights sum to at most `1` on any finite set. -/
theorem sum_geom_le_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : Finset ℕ) :
    ∑ k ∈ s, (1 - γ) * γ ^ k ≤ 1 := by
  set n := s.sup id + 1
  have hsub : s ⊆ Finset.range n := fun k hk => Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  calc ∑ k ∈ s, (1 - γ) * γ ^ k ≤ ∑ k ∈ Finset.range n, (1 - γ) * γ ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg (by linarith) (pow_nonneg hγ0 _)
    _ = 1 - γ ^ n := by
        rw [← Finset.mul_sum]
        have := geom_sum_mul γ n
        linarith
    _ ≤ 1 := by linarith [pow_nonneg hγ0 n]

/-- The Gibbs step: `𝔼 r log(r/g) ≥ 𝔼 r log w` when `𝔼 g w ≤ 1` and `w > 0` where `r > 0`. -/
theorem gibbs_step {g r w : G → ℝ} (hr0 : ∀ y, 0 ≤ r y) (hr1 : 𝔼 y, r y = 1)
    (hrg : ∀ y, 0 < r y → 0 < g y) (hw : ∀ y, 0 < r y → 0 < w y) (hg0 : ∀ y, 0 ≤ g y) (hw0 : ∀ y, 0 ≤ w y)
    (hgw : 𝔼 y, g y * w y ≤ 1) :
    𝔼 y, r y * Real.log (w y) ≤ 𝔼 y, r y * Real.log (r y / g y) := by
  have key : ∀ y, r y * Real.log (w y) + (r y - g y * w y) ≤ r y * Real.log (r y / g y) := by
    intro y
    rcases (hr0 y).lt_or_eq with h | h
    · have hg := hrg y h
      have hwy := hw y h
      have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hg hwy) h)
      rw [Real.log_div (mul_pos hg hwy).ne' h.ne', Real.log_mul hg.ne' hwy.ne'] at hl
      rw [Real.log_div h.ne' hg.ne']
      have : r y * (g y * w y / r y - 1) = g y * w y - r y := by field_simp
      nlinarith
    · rw [← h]; simp; exact mul_nonneg (hg0 y) (hw0 y)
  have h1 : 𝔼 y, (r y * Real.log (w y) + (r y - g y * w y)) ≤ 𝔼 y, r y * Real.log (r y / g y) :=
    Finset.expect_le_expect fun y _ => key y
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, hr1] at h1
  linarith

/-- (sec2-shift-avg) at one state. -/
theorem shift_avg_state {g r : G → ℝ} {β a θ κθ : ℝ} (hβ : 0 < β) (hg0 : ∀ x, 0 ≤ g x)
    (hgcap : ∀ x, β * g x ≤ Real.exp a) (hr0 : ∀ y, 0 ≤ r y) (hr1 : 𝔼 y, r y = 1)
    (hrg : ∀ y, 0 < r y → 0 < g y) (hθ : 0 ≤ θ)
    (hbest : ∀ (S : Finset G) (ℓ : ℝ), S.Nonempty → (∀ x ∈ S, Real.exp ℓ ≤ β * g x) →
      κθ ≤ θ * (a - ℓ) + (Real.log (β / beta S) - ℓ)) :
    κθ - θ - 2 - Real.log (2 + 𝔼 y, r y * (a - Real.log (β * g y))) ≤
      θ * 𝔼 y, r y * (a - Real.log (β * g y)) + 𝔼 y, r y * Real.log (r y / g y) := by
  classical
  set Dv : G → ℝ := fun y => a - Real.log (β * g y) with hDv
  have hD0 : ∀ y, 0 < g y → 0 ≤ Dv y := by
    intro y hy
    have := Real.log_le_log (mul_pos hβ hy) (hgcap y)
    rw [Real.log_exp] at this
    simp only [hDv]; linarith
  set μ := 𝔼 y, r y * Dv y with hμ
  have hμ0 : 0 ≤ μ := Finset.expect_nonneg fun y _ => by
    rcases (hr0 y).lt_or_eq with h | h
    · exact mul_nonneg h.le (hD0 y (hrg y h))
    · rw [← h, zero_mul]
  set M := μ + 1 with hM
  have hM0 : 0 < M := by linarith
  set γ := M / (1 + M) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one (by linarith)]; linarith
  set kf : G → ℕ := fun y => ⌊Dv y⌋₊ with hkf
  set S : ℕ → Finset G := fun k => Finset.univ.filter fun x => 0 < g x ∧ kf x = k with hS
  set gk : ℕ → ℝ := fun k => (∑ x ∈ S k, g x) / (Fintype.card G : ℝ) with hgk
  set ρ : ℕ → ℝ := fun k => (1 - γ) * γ ^ k with hρ
  set w : G → ℝ := fun y => if 0 < g y then ρ (kf y) / gk (kf y) else 0 with hw
  have hcard : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hmemS : ∀ y, 0 < g y → y ∈ S (kf y) := fun y hy => by simp [hS, hy]
  have hgk_pos : ∀ y, 0 < g y → 0 < gk (kf y) := by
    intro y hy
    simp only [hgk]
    apply div_pos _ hcard
    exact Finset.sum_pos' (fun x _ => hg0 x) ⟨y, hmemS y hy, hy⟩
  have hρ_pos : ∀ k, 0 < ρ k := fun k => mul_pos (by linarith) (pow_pos hγ0 k)
  -- the levels: `d_1 = k + 1`, `d_2 ≤ 1 - log g_k`
  have hlevel : ∀ y, 0 < g y → κθ ≤ θ * ((kf y : ℝ) + 1) + 1 - Real.log (gk (kf y)) := by
    intro y hy
    set k := kf y
    have hne : (S k).Nonempty := ⟨y, hmemS y hy⟩
    have hbounds : ∀ x ∈ S k, (k : ℝ) ≤ Dv x ∧ Dv x < k + 1 := by
      intro x hx
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [← hx.2]
      exact ⟨Nat.floor_le (hD0 x hx.1), Nat.lt_floor_add_one _⟩
    have hlow : ∀ x ∈ S k, Real.exp (a - k - 1) ≤ β * g x := by
      intro x hx
      have hgx : 0 < g x := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.1
      have h2 := (hbounds x hx).2
      simp only [hDv] at h2
      rw [← Real.exp_log (mul_pos hβ hgx)]
      exact Real.exp_le_exp.2 (by linarith)
    have hb := hbest (S k) (a - k - 1) hne hlow
    -- `g_k ≤ b_S e^{a-k}/β`
    have hup : ∀ x ∈ S k, g x ≤ Real.exp (a - k) / β := by
      intro x hx
      have hgx : 0 < g x := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.1
      have h1 := (hbounds x hx).1
      simp only [hDv] at h1
      rw [le_div_iff₀ hβ, mul_comm]
      rw [← Real.exp_log (mul_pos hβ hgx)]
      exact Real.exp_le_exp.2 (by linarith)
    have hgk_le : gk k ≤ beta (S k) * (Real.exp (a - k) / β) := by
      simp only [hgk, beta]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hcard]
      calc ∑ x ∈ S k, g x ≤ ∑ x ∈ S k, Real.exp (a - k) / β := Finset.sum_le_sum hup
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hbS : 0 < beta (S k) := by
      unfold beta; exact div_pos (by exact_mod_cast hne.card_pos) hcard
    have hlog : Real.log (gk k) ≤ Real.log (beta (S k)) + (a - k) - Real.log β := by
      have := Real.log_le_log (hgk_pos y hy) hgk_le
      rw [Real.log_mul hbS.ne' (by positivity), Real.log_div (Real.exp_pos _).ne' hβ.ne',
        Real.log_exp] at this
      linarith
    rw [Real.log_div hβ.ne' hbS.ne'] at hb
    linarith
  -- the Gibbs weight has total mass at most `1`
  have hgw : 𝔼 y, g y * w y ≤ 1 := by
    have hsplit : 𝔼 y, g y * w y = ∑ k ∈ (Finset.univ.filter fun x => 0 < g x).image kf, ρ k := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have h1 : ∑ y, g y * w y = ∑ y ∈ Finset.univ.filter (fun x => 0 < g x), g y * w y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs with h
        · rfl
        · simp [hw, h]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := kf) (t := (Finset.univ.filter fun x => 0 < g x).image kf)
        (fun y hy => Finset.mem_image_of_mem kf hy), Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨y₀, hy₀, hky₀⟩ := Finset.mem_image.1 hk
      have hy₀g : 0 < g y₀ := (Finset.mem_filter.1 hy₀).2
      have hgkpos : 0 < gk k := by rw [← hky₀]; exact hgk_pos y₀ hy₀g
      have hfib : (Finset.univ.filter fun x => 0 < g x).filter (fun y => kf y = k) = S k := by
        ext x; simp [hS]
      rw [hfib]
      have : ∑ y ∈ S k, g y * w y = (∑ y ∈ S k, g y) * (ρ k / gk k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hw, hx.1, hx.2]
      rw [this]
      have hsum : ∑ y ∈ S k, g y = gk k * (Fintype.card G : ℝ) := by
        simp only [hgk]; field_simp
      rw [hsum]; field_simp
    rw [hsplit]
    exact sum_geom_le_one hγ0.le hγ1 _
  have hw_pos : ∀ y, 0 < r y → 0 < w y := by
    intro y hy
    have hg := hrg y hy
    simp only [hw, hg, if_true]
    exact div_pos (hρ_pos _) (hgk_pos y hg)
  have hw0 : ∀ y, 0 ≤ w y := by
    intro y
    simp only [hw]
    split_ifs with h
    · exact div_nonneg (hρ_pos _).le (hgk_pos y h).le
    · exact le_rfl
  have hG := gibbs_step hr0 hr1 hrg hw_pos hg0 hw0 hgw
  -- pointwise lower bound for `log w`
  have hpt : ∀ y, 0 < r y → κθ - θ * (Dv y + 1) - 1 + Real.log (1 - γ) + Dv y * Real.log γ ≤
      Real.log (w y) := by
    intro y hy
    have hg := hrg y hy
    have hl := hlevel y hg
    simp only [hw, hg, if_true]
    rw [Real.log_div (hρ_pos _).ne' (hgk_pos y hg).ne']
    simp only [hρ]
    rw [Real.log_mul (by linarith) (pow_pos hγ0 _).ne', Real.log_pow]
    have hk : ((kf y : ℕ) : ℝ) ≤ Dv y := Nat.floor_le (hD0 y hg)
    have hlogγ : Real.log γ ≤ 0 := Real.log_nonpos hγ0.le hγ1.le
    have : Dv y * Real.log γ ≤ (kf y : ℝ) * Real.log γ := by nlinarith
    nlinarith
  have hlogw : 𝔼 y, r y * (κθ - θ * (Dv y + 1) - 1 + Real.log (1 - γ) + Dv y * Real.log γ) ≤
      𝔼 y, r y * Real.log (w y) := by
    refine Finset.expect_le_expect fun y _ => ?_
    rcases (hr0 y).lt_or_eq with h | h
    · exact mul_le_mul_of_nonneg_left (hpt y h) h.le
    · rw [← h]; simp
  have hexp : 𝔼 y, r y * (κθ - θ * (Dv y + 1) - 1 + Real.log (1 - γ) + Dv y * Real.log γ) =
      κθ - θ * (μ + 1) - 1 + Real.log (1 - γ) + μ * Real.log γ := by
    have e : ∀ y, r y * (κθ - θ * (Dv y + 1) - 1 + Real.log (1 - γ) + Dv y * Real.log γ) =
        r y * (κθ - θ - 1 + Real.log (1 - γ)) + (Real.log γ - θ) * (r y * Dv y) := fun y => by ring
    simp_rw [e]
    rw [Finset.expect_add_distrib, ← Finset.expect_mul, ← Finset.mul_expect, hr1, ← hμ]
    ring
  -- the constants: `log(1-γ) = -log(1+M)`, `μ log γ ≥ -1`
  have h1γ : Real.log (1 - γ) = -Real.log (1 + M) := by
    rw [show 1 - γ = (1 + M)⁻¹ by simp only [hγ]; field_simp; ring, Real.log_inv]
  have hμlog : -1 ≤ μ * Real.log γ := by
    have hlogγ : Real.log γ ≤ 0 := Real.log_nonpos hγ0.le hγ1.le
    have h1 : M * Real.log γ ≤ μ * Real.log γ := by nlinarith
    have h2 : -1 ≤ M * Real.log γ := by
      have := Real.add_one_le_exp (Real.log γ)
      -- `log γ = -log(1 + 1/M) ≥ -1/M`
      have hl : Real.log γ = -Real.log (1 + 1 / M) := by
        rw [← Real.log_inv]; congr 1; simp only [hγ]; field_simp; ring
      have hl2 : Real.log (1 + 1 / M) ≤ 1 / M := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 1 / M); linarith
      rw [hl]
      have : M * (1 / M) = 1 := by field_simp
      nlinarith
    linarith
  have hfinal : Real.log (1 + M) = Real.log (2 + μ) := by congr 1; simp only [hM]; ring
  calc κθ - θ - 2 - Real.log (2 + μ)
      ≤ κθ - θ * (μ + 1) - 1 + Real.log (1 - γ) + μ * Real.log γ + θ * μ := by
        rw [h1γ, hfinal]; linarith
    _ ≤ 𝔼 y, r y * Real.log (w y) + θ * μ := by linarith
    _ ≤ θ * μ + 𝔼 y, r y * Real.log (r y / g y) := by linarith

end LeanProofs.FinAnalysis.LC
