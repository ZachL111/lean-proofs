import LeanProofs.Common.Tower
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Torus towers: from a certified volume rate to the lower bound for `r₃(N)`

`TowerRate ρ` says that torus sets of every rate `θ < ρ` exist with the height inequality: for every `θ` with
`0 < θ < ρ` there are `d ≥ 1`, a measurable `S ⊆ 𝕋^d` with `|S| ≥ θ^d`, a function `F` bounded on `S` and
`c > 0` such that `F(X₁) + F(X₃) - 2F(X₂) ≥ c ∑_j ‖2^d (X_{1,j} - X_{3,j})‖²` for every torus progression in
`S`. Each of the five tower papers proves this for its rate: a volume bound `|K_d| ≥ λ^{d-1}/10` (from the
operator inequality) and the compact trimming and height lemma (signed-tower Lemma 4, Lemma 3.3 of the
other papers).

* `tower_rate_le_one`: `TowerRate ρ → ρ ≤ 1`.
* `tower_rate_transfer`: `TowerRate ρ`, `0 < ρ` give, for every `ε > 0`,
  `r₃(N) ≥ N exp(-(√(8 log(1/ρ)) + ε) √(log N))` for all large `N`.
* `tower_rate_transfer_C`: the same for every fixed `C > √(8 log(1/ρ))` (signed-tower Theorem 1 form).
* `tower_rate_transfer_two`: base two, `r₃(N) ≥ N 2^{-(√(8 log₂(1/ρ)) + ε) √(log₂ N)}`.
-/

namespace LeanProofs

open MeasureTheory

/-- Torus sets of every rate below `ρ` with the height inequality (`K = 2^d`). -/
def TowerRate (ρ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < ρ → ∃ d : ℕ, 1 ≤ d ∧ ∃ S : Set (Torus d), MeasurableSet S ∧
    θ ^ d ≤ (volume S).toReal ∧ ∃ F : Torus d → ℝ, ∃ M : ℝ, (∀ x ∈ S, |F x| ≤ M) ∧
      ∃ c : ℝ, 0 < c ∧ HeightIneq S F c (2 ^ d)

theorem tower_rate_le_one {ρ : ℝ} (h : TowerRate ρ) : ρ ≤ 1 := by
  by_contra hρ
  push Not at hρ
  obtain ⟨d, hd, S, -, hS, -⟩ := h ((1 + ρ) / 2) (by linarith) (by linarith)
  have h1 : (volume S).toReal ≤ 1 := by
    have := prob_le_one (μ := (volume : Measure (Torus d))) (s := S)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have h2 : 1 < ((1 + ρ) / 2) ^ d := one_lt_pow₀ (by linarith) (by omega)
  linarith

theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt ha; have := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- The transfer from a certified rate (natural logarithms, `ε` form). -/
theorem tower_rate_transfer {ρ : ℝ} (hρ : 0 < ρ) (h : TowerRate ρ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp (-(Real.sqrt (8 * Real.log (1 / ρ)) + ε) * Real.sqrt (Real.log N)) ≤ r 3 N := by
  intro ε hε
  have hρ1 := tower_rate_le_one h
  set θ := ρ * Real.exp (-(ε ^ 2 / 32)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hexp1 : Real.exp (-(ε ^ 2 / 32)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hθρ : θ < ρ := by rw [hθ]; nlinarith
  obtain ⟨d, hd, S, hS, hvol, F, M, hM, c, hc, hH⟩ := h θ hθ0 hθρ
  set α := Real.log (1 / θ) with hα
  have hθ1 : θ < 1 := lt_of_lt_of_le hθρ hρ1
  have hα0 : 0 < α := by rw [hα]; exact Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hθ0 |>.2 hθ1)
  have hβ : Real.exp (-(α * d)) ≤ (volume S).toReal := by
    have e : -(α * d) = d * Real.log θ := by rw [hα, one_div, Real.log_inv]; ring
    rw [e, Real.exp_nat_mul, Real.exp_log hθ0]; exact hvol
  obtain ⟨N₀, hN₀⟩ := tower_transfer hd hS (M := max M 0) (le_max_right _ _)
    (fun x hx => (hM x hx).trans (le_max_left _ _)) hc hH hα0 hβ (ε / 2) (by linarith)
  refine ⟨N₀, fun N hN => le_trans ?_ (hN₀ N hN)⟩
  have hl : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hρ |>.2 hρ1)
  have hαρ : α = Real.log (1 / ρ) + ε ^ 2 / 32 := by
    rw [hα, hθ, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hρ.ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  have hsq : Real.sqrt (8 * α) ≤ Real.sqrt (8 * Real.log (1 / ρ)) + ε / 2 := by
    rw [hαρ, show 8 * (Real.log (1 / ρ) + ε ^ 2 / 32) = 8 * Real.log (1 / ρ) + (ε / 2) ^ 2 by ring]
    calc _ ≤ Real.sqrt (8 * Real.log (1 / ρ)) + Real.sqrt ((ε / 2) ^ 2) :=
          sqrt_add_le_add_sqrt (by positivity) (by positivity)
      _ = _ := by rw [Real.sqrt_sq (by linarith)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.2
  have := Real.sqrt_nonneg (Real.log N)
  nlinarith

/-- Signed-tower Theorem 1 form: every fixed `C > √(8 log(1/ρ))` works for all large `N`. -/
theorem tower_rate_transfer_C {ρ : ℝ} (hρ : 0 < ρ) (h : TowerRate ρ) :
    ∀ C : ℝ, Real.sqrt (8 * Real.log (1 / ρ)) < C → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ r 3 N := by
  intro C hC
  obtain ⟨N₀, hN₀⟩ := tower_rate_transfer hρ h (C - Real.sqrt (8 * Real.log (1 / ρ))) (by linarith)
  exact ⟨N₀, fun N hN => by simpa using hN₀ N hN⟩

/-- `2^{-C √(log₂ N)} = exp(-C √(log 2) √(log N))` for `N ≥ 1`. -/
theorem two_rpow_neg_sqrt_logb {N : ℝ} (hN : 1 ≤ N) (C : ℝ) :
    (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 N)) =
      Real.exp (-(C * Real.sqrt (Real.log 2)) * Real.sqrt (Real.log N)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN
  rw [Real.rpow_def_of_pos (by norm_num), Real.logb, Real.sqrt_div' _ h2.le]
  congr 1
  have e : Real.log 2 * (-C * (Real.sqrt (Real.log N) / Real.sqrt (Real.log 2))) =
      -C * Real.sqrt (Real.log N) * (Real.log 2 / Real.sqrt (Real.log 2)) := by ring
  rw [e, Real.div_sqrt]; ring

/-- `√(8 log₂(1/ρ)) √(log 2) = √(8 log(1/ρ))`. -/
theorem sqrt_eight_logb_mul (ρ : ℝ) :
    Real.sqrt (8 * Real.logb 2 (1 / ρ)) * Real.sqrt (Real.log 2) = Real.sqrt (8 * Real.log (1 / ρ)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt (Real.log (1 / ρ)) 0 with hl | hl
  · have h1 : 8 * Real.logb 2 (1 / ρ) ≤ 0 := by
      rw [Real.logb]; have := div_nonpos_of_nonpos_of_nonneg hl h2.le; linarith
    rw [Real.sqrt_eq_zero'.2 h1, Real.sqrt_eq_zero'.2 (show 8 * Real.log (1 / ρ) ≤ 0 by linarith)]; ring
  · rw [← Real.sqrt_mul (by rw [Real.logb]; positivity)]
    congr 1; rw [Real.logb]; field_simp

/-- The transfer from a certified rate in base two: for every `ε > 0` and all large `N`,
`r₃(N) ≥ N 2^{-(√(8 log₂(1/ρ)) + ε) √(log₂ N)}`. -/
theorem tower_rate_transfer_two {ρ : ℝ} (hρ : 0 < ρ) (h : TowerRate ρ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(Real.sqrt (8 * Real.logb 2 (1 / ρ)) + ε) * Real.sqrt (Real.logb 2 N)) ≤
        r 3 N := by
  intro ε hε
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs0 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 h2
  obtain ⟨N₀, hN₀⟩ := tower_rate_transfer hρ h (ε * Real.sqrt (Real.log 2)) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  rw [two_rpow_neg_sqrt_logb hN1, add_mul, sqrt_eight_logb_mul]
  exact hN₀ N (le_trans (le_max_left _ _) hN)

end LeanProofs
