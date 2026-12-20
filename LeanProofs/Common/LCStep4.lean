import LeanProofs.Common.LCTilt
import LeanProofs.Common.LCIntegral
import LeanProofs.Common.LCRealSteps
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The local contraction claim, Step 4 at one state (RP lines 592-650)

`step4_core`: for a tilted experiment `τ` (`LCTilt.lean`) whose per-history inequalities (the hypotheses `hf`, `hh`,
supplied by (sec2-shift-avg) at the one-step extensions) hold with the right-hand side
`Φ_θ(X) = K(θ) t (b + σ(X+1)/m + σεw/2)^{-p} - εt`, and whose normalising constant satisfies the moment bound
`A_N ≤ x m + log 2` in the two forms `hZf`, `hZh`, the rescaled sequences of line 605 satisfy (sec2-path-step),
the summation of lines 636-645 (`path_sum`) applies with the weights of `exists_weights`, and the cross-cancellation
(`crossed`) gives (sec2-crossed-end). Adding the two chains (multipliers `λ` and `1/λ`):

`A_p (NΔ)^{ν_*} (A(λ)^{q_*} + λA(1/λ)^{q_*}) ≤ (1+λ)(1 + σ log 2/(mw) + ε + NΔ ε w^p) + NΔ w^p (λ d_1 + d_2)/t`

with `Δ = σt/(m w^{p+1})`, `x = m_e/m`, `w = b + σx`. This is the finite-`n` form of the inequality before
"letting the counterexample index tend to `∞` followed by `ε ↓ 0`" (line 646).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis.LC

/-- `X ↦ (α + βX)^{-p}` is convex on `[0, ∞)` for `α > 0`, `β ≥ 0`, `p ≥ 1`. -/
theorem convexOn_affine_rpow_neg {α β p : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.Ici 0) (fun X : ℝ => (α + β * X) ^ (-p)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : (0:ℝ) ≤ x := hx
  have hy0 : (0:ℝ) ≤ y := hy
  set u := α + β * x with hu
  set v := α + β * y with hv
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hlin : α + β * (a • x + b • y) = a * u + b * v := by
    simp only [smul_eq_mul, hu, hv]
    have : a * α + b * α = α := by rw [← add_mul, hab, one_mul]
    nlinarith
  simp only [smul_eq_mul]
  rw [show α + β * (a * x + b * y) = a * u + b * v by simpa [smul_eq_mul] using hlin]
  have huv : 0 < a * u + b * v := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h, zero_mul, zero_add]; have : b = 1 := by linarith
      rw [this, one_mul]; exact hv0
    · positivity
  -- `(au + bv)^{-1} ≤ a u^{-1} + b v^{-1}`
  have hinv := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (Set.mem_Ioi.2 hu0) (Set.mem_Ioi.2 hv0) ha hb hab
  simp only [smul_eq_mul, zpow_neg_one] at hinv
  have hpow := (convexOn_rpow hp).2 (Set.mem_Ici.2 (inv_nonneg.2 hu0.le)) (Set.mem_Ici.2 (inv_nonneg.2 hv0.le))
    ha hb hab
  simp only [smul_eq_mul] at hpow
  have conv : ∀ z : ℝ, 0 < z → z ^ (-p) = (z⁻¹) ^ p := fun z hz => by
    rw [Real.rpow_neg hz.le, Real.inv_rpow hz.le]
  rw [conv _ huv, conv _ hu0, conv _ hv0]
  calc (a * u + b * v)⁻¹ ^ p ≤ (a * u⁻¹ + b * v⁻¹) ^ p :=
        Real.rpow_le_rpow (inv_nonneg.2 huv.le) hinv (by linarith)
    _ ≤ _ := hpow

variable {G : Type*} [AddCommGroup G] [Fintype G]

namespace Tilt

variable {τ : Tilt G}

theorem xs_nonneg (h : τ.Good) (i : ℕ) : 0 ≤ τ.xs i := by
  unfold xs Ep
  exact Finset.expect_nonneg fun T _ =>
    mul_nonneg (div_nonneg (W_nonneg h i T) h.Z_pos.le) (X_nonneg h)

/-- One chain of Step 4: from (sec2-path-step) at every history to the conclusion of the summation. -/
theorem chain_sum (h : τ.Good) {p C b σ m w ε t lam R₀ κ : ℝ} (hp : 1 ≤ p) (hC : 0 < C) (hb : 0 < b)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hm : 0 < m) (hw : 0 < w) (hε : 0 < ε) (ht : 0 < t) (hlam : 0 < lam)
    (hR : lam ≤ R₀) (hmε : 2 / (ε * w) ≤ m) (hN : 1 ≤ τ.N)
    (hH : ∀ i < τ.N, ∀ T, 0 < τ.W i T → ∀ θ : ℝ, 0 ≤ θ → θ ≤ R₀ →
      Kfun C θ * t * (b + σ * (τ.X i T + 1) / m + σ * ε * w / 2) ^ (-p) - ε * t ≤
        𝔼 y, τ.r i T y * (θ * (-Real.log (τ.lamf i T y)) + Real.log (τ.r i T y / (κ * τ.lamf i T y)))) :
    (p + 1) * p ^ (-(p / (p + 1))) * ((τ.N : ℝ) * (σ * t / (m * w ^ (p + 1)))) ^ (1 / (p + 1)) *
        Aint C (1 / p) lam ^ (p / (p + 1)) - τ.N * (σ * t / (m * w ^ (p + 1))) * (ε * w ^ p) ≤
      lam * (b / w + σ / (m * w) * τ.xs τ.N + ε) + σ / (m * w) * τ.Us κ τ.N := by
  have hp0 : 0 < p := by linarith
  set α := σ / (m * w) with hα
  have hα0 : 0 < α := by positivity
  set Δ := σ * t / (m * w ^ (p + 1)) with hΔ
  have hwp : 0 < w ^ p := Real.rpow_pos_of_pos hw p
  have hΔα : Δ = α * t * (w ^ p)⁻¹ := by
    rw [hΔ, hα, Real.rpow_add hw, Real.rpow_one]; field_simp
  have hΔ0 : 0 < Δ := by rw [hΔα]; positivity
  set Xt : ℕ → ℝ := fun i => b / w + α * τ.xs i + ε with hXt
  set Ut : ℕ → ℝ := fun i => α * τ.Us κ i with hUt
  have hXt0 : ∀ i, 0 < Xt i := fun i => by
    simp only [hXt]; have := xs_nonneg h i; positivity
  obtain ⟨z, hz0, hzn, hzmono, hznn, hinc⟩ := exists_weights hC (B := 1 / p) (by positivity) hlam hN
  have hzpos : ∀ i < τ.N, 0 < z (i + 1) := fun i hi => lt_of_le_of_lt (hznn i (by omega)) (hzmono i hi)
  have hstep : ∀ i < τ.N, Δ * (Kfun C (z (i + 1)) * Xt i ^ (-p) - ε * w ^ p) ≤
      z (i + 1) * (Xt (i + 1) - Xt i) + (Ut (i + 1) - Ut i) := by
    intro i hi
    set θ := z (i + 1) with hθ
    have hθ0 : 0 ≤ θ := (hzpos i hi).le
    have hθR : θ ≤ R₀ := by
      have : z (i + 1) ≤ z τ.N := by
        have key : ∀ j, i + 1 + j ≤ τ.N → z (i + 1) ≤ z (i + 1 + j) := by
          intro j
          induction j with
          | zero => intro _; exact le_rfl
          | succ j ih => intro hj; exact le_trans (ih (by omega)) (hzmono _ (by omega)).le
        have := key (τ.N - (i + 1)) (by omega)
        rwa [show i + 1 + (τ.N - (i + 1)) = τ.N by omega] at this
      rw [hzn] at this; linarith
    -- the unscaled path step
    set c₀ := b + σ * (1 / m) + σ * ε * w / 2 with hc₀
    have hc₀0 : 0 < c₀ := by positivity
    have hconv : ConvexOn ℝ (Set.Ici 0)
        (fun X => Kfun C θ * t * (b + σ * (X + 1) / m + σ * ε * w / 2) ^ (-p) - ε * t) := by
      have h1 := convexOn_affine_rpow_neg (α := c₀) (β := σ / m) hc₀0 (by positivity) hp
      have h2 := h1.smul (c := Kfun C θ * t) (mul_nonneg (Kfun_nonneg hC.le hθ0) ht.le)
      have h3 := h2.add_const (-(ε * t))
      refine h3.congr fun X _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show b + σ * (X + 1) / m + σ * ε * w / 2 = c₀ + σ / m * X by rw [hc₀]; ring]
      ring
    have hps := path_step h hi hconv (hH i hi · · θ hθ0 hθR)
    -- rescale
    have hbase : b + σ * (τ.xs i + 1) / m + σ * ε * w / 2 ≤ w * Xt i := by
      simp only [hXt, hα]
      have hσm : σ / m ≤ ε * w / 2 := by
        rw [div_le_iff₀ hm]
        have : 2 / (ε * w) * (ε * w) = 2 := by field_simp
        have h2 : 2 ≤ m * (ε * w) := by
          have := mul_le_mul_of_nonneg_right hmε (by positivity : (0:ℝ) ≤ ε * w); linarith
        nlinarith
      have e : w * (b / w + σ / (m * w) * τ.xs i + ε) = b + σ * τ.xs i / m + ε * w := by
        field_simp
      rw [e]
      have : σ * ε * w / 2 ≤ ε * w / 2 := by
        have : σ * (ε * w) ≤ 1 * (ε * w) := mul_le_mul_of_nonneg_right hσ1 (by positivity)
        linarith
      have e2 : σ * (τ.xs i + 1) / m = σ * τ.xs i / m + σ / m := by ring
      linarith
    have hpos1 : 0 < b + σ * (τ.xs i + 1) / m + σ * ε * w / 2 := by
      have := xs_nonneg h i; positivity
    have hmono : (w * Xt i) ^ (-p) ≤ (b + σ * (τ.xs i + 1) / m + σ * ε * w / 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hpos1 hbase (by linarith)
    rw [Real.mul_rpow hw.le (hXt0 i).le] at hmono
    have hKθ := Kfun_nonneg (C := C) hC.le hθ0
    have hlow : Δ * (Kfun C θ * Xt i ^ (-p) - ε * w ^ p) ≤
        α * (Kfun C θ * t * (b + σ * (τ.xs i + 1) / m + σ * ε * w / 2) ^ (-p) - ε * t) := by
      have hwneg : w ^ (-p) = (w ^ p)⁻¹ := Real.rpow_neg hw.le p
      rw [hΔα]
      have e : α * t * (w ^ p)⁻¹ * (Kfun C θ * Xt i ^ (-p) - ε * w ^ p) =
          α * (Kfun C θ * t * (w ^ (-p) * Xt i ^ (-p)) - ε * t) := by
        rw [hwneg]; field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hα0.le
      have := mul_le_mul_of_nonneg_left hmono (mul_nonneg hKθ ht.le)
      linarith
    have hscaled : α * (Kfun C θ * t * (b + σ * (τ.xs i + 1) / m + σ * ε * w / 2) ^ (-p) - ε * t) ≤
        θ * (Xt (i + 1) - Xt i) + (Ut (i + 1) - Ut i) := by
      have := mul_le_mul_of_nonneg_left hps hα0.le
      simp only [hXt, hUt]
      have e : θ * (b / w + α * τ.xs (i + 1) + ε - (b / w + α * τ.xs i + ε)) +
          (α * τ.Us κ (i + 1) - α * τ.Us κ i) =
          α * (θ * (τ.xs (i + 1) - τ.xs i) + (τ.Us κ (i + 1) - τ.Us κ i)) := by ring
      rw [e]; exact this
    exact le_trans hlow hscaled
  have hApos : 0 < Aint C (1 / p) lam := by
    have := Aint_strictMono hC (B := 1 / p) (by positivity) le_rfl hlam
    rwa [Aint_zero] at this
  have hsum := path_sum (Kz := fun j => Kfun C (z j)) hN hp0 hΔ0 hApos hXt0 hz0 hzn hzmono
    (fun i hi => Kfun_pos hC (hzpos i hi)) hstep hinc
  have hU0 : Ut 0 = 0 := by simp [hUt, Us]
  rw [hU0, sub_zero] at hsum
  simp only [hXt, hUt] at hsum
  exact hsum

/-- Step 4 at one state: both chains, (sec2-crossed-end), and the sum with multipliers `λ`, `1/λ`
(lines 605-646, before the limits). -/
theorem step4_core (h : τ.Good) {p C b σ m w ε t lam R₀ κf κh me d₁ d₂ : ℝ} (hp : 1 ≤ p) (hC : 0 < C)
    (hb : 0 < b) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hm : 0 < m) (hw : 0 < w) (hε : 0 < ε) (ht : 0 < t)
    (hlam : 0 < lam) (hR : lam ≤ R₀) (hR' : 1 / lam ≤ R₀) (hmε : 2 / (ε * w) ≤ m) (hN : 1 ≤ τ.N)
    (hκf : 0 < κf) (hκh : 0 < κh) (hme : 0 ≤ me) (hwdef : w = b + σ * (me / m))
    (hf : ∀ i < τ.N, ∀ T, 0 < τ.W i T → ∀ θ : ℝ, 0 ≤ θ → θ ≤ R₀ →
      Kfun C θ * t * (b + σ * (τ.X i T + 1) / m + σ * ε * w / 2) ^ (-p) - ε * t ≤
        𝔼 y, τ.r i T y * (θ * (-Real.log (τ.lamf i T y)) + Real.log (τ.r i T y / (κf * τ.lamf i T y))))
    (hh : ∀ i < τ.N, ∀ T, 0 < τ.swap.W i T → ∀ θ : ℝ, 0 ≤ θ → θ ≤ R₀ →
      Kfun C θ * t * (b + σ * (τ.swap.X i T + 1) / m + σ * ε * w / 2) ^ (-p) - ε * t ≤
        𝔼 y, τ.swap.r i T y * (θ * (-Real.log (τ.swap.lamf i T y)) +
          Real.log (τ.swap.r i T y / (κh * τ.swap.lamf i T y))))
    (hZf : -Real.log τ.Z - τ.N * Real.log κf ≤ τ.N * d₂ + me + Real.log 2)
    (hZh : -Real.log τ.Z - τ.N * Real.log κh ≤ τ.N * d₁ + me + Real.log 2) :
    (p + 1) * p ^ (-(p / (p + 1))) * ((τ.N : ℝ) * (σ * t / (m * w ^ (p + 1)))) ^ (1 / (p + 1)) *
        (Aint C (1 / p) lam ^ (p / (p + 1)) + lam * Aint C (1 / p) (1 / lam) ^ (p / (p + 1))) ≤
      (1 + lam) * (1 + σ * Real.log 2 / (m * w) + ε + τ.N * (σ * t / (m * w ^ (p + 1))) * (ε * w ^ p)) +
        τ.N * (σ * t / (m * w ^ (p + 1))) * w ^ p * (lam * d₁ + d₂) / t := by
  have c1 := chain_sum h hp hC hb hσ hσ1 hm hw hε ht hlam hR hmε hN hf
  have c2 := chain_sum h.swap (lam := 1 / lam) hp hC hb hσ hσ1 hm hw hε ht (by positivity) hR' hmε hN hh
  have cr1 := crossed h hκf
  have cr2 := crossed h.swap hκh
  rw [Z_swap] at cr2
  have e1 : τ.Ep τ.N (fun T => -Real.log (τ.Fh τ.N T)) = τ.swap.xs τ.N := by
    rw [← Ep_swap]; rfl
  have e2 : τ.swap.Ep τ.N (fun T => -Real.log (τ.swap.Fh τ.N T)) = τ.xs τ.N := by
    rw [Ep_swap]; rfl
  rw [e1] at cr1
  have cr2' : τ.swap.Us κh τ.N + τ.xs τ.N = -Real.log τ.Z - τ.N * Real.log κh := by
    rw [← e2]; exact cr2
  clear cr2
  have cr2 := cr2'
  set α := σ / (m * w) with hα
  set Δ := σ * t / (m * w ^ (p + 1)) with hΔ
  have hwp : 0 < w ^ p := Real.rpow_pos_of_pos hw p
  have hΔw : Δ * w ^ p / t = α := by
    rw [hΔ, hα, Real.rpow_add hw, Real.rpow_one]; field_simp
  have hbw : b / w + α * me = 1 := by
    have hne : b * m + σ * me ≠ 0 := by positivity
    rw [hα, hwdef]; field_simp
  set Ap := (p + 1) * p ^ (-(p / (p + 1))) * ((τ.N : ℝ) * Δ) ^ (1 / (p + 1)) with hAp
  -- combine
  have hlamc2 : lam * (Ap * Aint C (1 / p) (1 / lam) ^ (p / (p + 1)) - τ.N * Δ * (ε * w ^ p)) ≤
      (b / w + α * τ.swap.xs τ.N + ε) + lam * (α * τ.swap.Us κh τ.N) := by
    have h := mul_le_mul_of_nonneg_left c2 hlam.le
    have e : lam * (1 / lam * (b / w + α * τ.swap.xs τ.N + ε) + α * τ.swap.Us κh τ.N) =
        (b / w + α * τ.swap.xs τ.N + ε) + lam * (α * τ.swap.Us κh τ.N) := by field_simp
    calc lam * (Ap * Aint C (1 / p) (1 / lam) ^ (p / (p + 1)) - τ.N * Δ * (ε * w ^ p))
        ≤ lam * (1 / lam * (b / w + α * τ.swap.xs τ.N + ε) + α * τ.swap.Us κh τ.N) := h
      _ = _ := e
  have hX : τ.xs τ.N + τ.swap.Us κh τ.N ≤ τ.N * d₁ + me + Real.log 2 := by linarith
  have hY : τ.swap.xs τ.N + τ.Us κf τ.N ≤ τ.N * d₂ + me + Real.log 2 := by linarith
  have hα0 : 0 < α := by positivity
  have hAX := mul_le_mul_of_nonneg_left hX hα0.le
  have hAY := mul_le_mul_of_nonneg_left hY hα0.le
  have hfin : Ap * (Aint C (1 / p) lam ^ (p / (p + 1)) + lam * Aint C (1 / p) (1 / lam) ^ (p / (p + 1))) -
      (1 + lam) * (τ.N * Δ * (ε * w ^ p)) ≤
      lam * (b / w + α * (τ.xs τ.N + τ.swap.Us κh τ.N)) + (b / w + α * (τ.swap.xs τ.N + τ.Us κf τ.N)) +
        ε * (1 + lam) := by
    linarith [c1, hlamc2]
  have hd : τ.N * Δ * w ^ p * (lam * d₁ + d₂) / t = α * τ.N * (lam * d₁ + d₂) := by
    have e : τ.N * Δ * w ^ p * (lam * d₁ + d₂) / t = τ.N * (Δ * w ^ p / t) * (lam * d₁ + d₂) := by ring
    rw [e, hΔw]; ring
  rw [hd]
  have hlα : lam * (α * (τ.N * d₁ + me + Real.log 2)) + α * (τ.N * d₂ + me + Real.log 2) =
      (1 + lam) * (α * me) + α * τ.N * (lam * d₁ + d₂) + (1 + lam) * (σ * Real.log 2 / (m * w)) := by
    rw [hα]; field_simp; ring
  have hlam' : lam * (α * (τ.xs τ.N + τ.swap.Us κh τ.N)) ≤ lam * (α * (τ.N * d₁ + me + Real.log 2)) :=
    mul_le_mul_of_nonneg_left hAX hlam.le
  have hbw2 : (1 + lam) * (b / w + α * me) = 1 + lam := by rw [hbw, mul_one]
  linarith [hfin, hlα, hlam', hAY, hbw2]

end Tilt

end LeanProofs.FinAnalysis.LC
