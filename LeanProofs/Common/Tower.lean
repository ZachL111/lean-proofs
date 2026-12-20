import LeanProofs.Common.TowerBound
import LeanProofs.Common.TowerAsymp

/-!
# Torus towers: the transfer from a certified rate to the lower bound for `r₃(N)`

The part shared by the five torus-tower papers of erdos-142 (signed-tower Section 6; premarked-tower,
slope-memory-tower and two-regime-tower Section 5; tower-interpolation Section 6).

* `tower_transfer`: a measurable `S ⊆ 𝕋^d` (`d ≥ 1`) with `|S| ≥ e^{-α d}` (`α > 0`), a function `F` bounded on
  `S` and `c > 0` with the height inequality (`HeightIneq`, `K = 2^e`) give, for every `ε > 0`,
  `r₃(N) ≥ N exp(-(√(8α) + ε) √(log N))` for all large `N`.
* `TowerRate λ`: for every `θ < λ` there are `d ≥ 1` and such data with `|S| ≥ θ^d` and `K = 2^d`.
* `tower_rate_transfer`: `TowerRate λ` with `0 < λ` gives `r₃(N) ≥ N exp(-(√(8 log(1/λ)) + ε) √(log N))`
  for every `ε > 0` and all large `N`; `tower_rate_transfer_two` is the same in base two,
  `r₃(N) ≥ N 2^{-(√(8 log₂(1/λ)) + ε) √(log₂ N)}`.

Proof of `tower_transfer` as in signed-tower Section 6: `h = Bd` with `B = ⌈√(2/α) √(log N)/d⌉`, `Q` the odd
integer `2⌊(N^{1/h}+1)/2⌋ + 1 ∈ (N^{1/h}, N^{1/h} + 2]`, the finite inequality `tower_count_bound`, and
`α h + 2 log N/h + log(O(√log N)) ≤ (√(8α) + ε) √(log N)` for large `N`.
-/

namespace LeanProofs

open MeasureTheory

/-- The transfer of signed-tower Section 6 for one fixed torus set. -/
theorem tower_transfer {d : ℕ} (hd : 1 ≤ d) {S : Set (Torus d)} (hS : MeasurableSet S)
    {F : Torus d → ℝ} {M c : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ S, |F x| ≤ M) (hc : 0 < c) {e : ℕ}
    (hH : HeightIneq S F c (2 ^ e)) {α : ℝ} (hα : 0 < α)
    (hβ : Real.exp (-(α * d)) ≤ (volume S).toReal) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp (-(Real.sqrt (8 * α) + ε) * Real.sqrt (Real.log N)) ≤ r 3 N := by
  intro ε hε
  set κ := Real.sqrt (2 / α) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (by positivity)
  set K' : ℝ := 9 * (8 * (κ * M + M + 1) / c + 2) with hK'
  have hK'0 : 0 < K' := by positivity
  set s0 : ℝ := max 1 (max ((4 * Real.sqrt K' / ε) ^ 2) (2 * α * d / ε)) with hs0
  refine ⟨⌈Real.exp (s0 ^ 2)⌉₊, fun N hN => ?_⟩
  have hNr : Real.exp (s0 ^ 2) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNr
  have hN1 : (1 : ℝ) ≤ N := le_trans (Real.one_le_exp (sq_nonneg _)) hNr
  set L := Real.log N with hLdef
  set s := Real.sqrt L with hsdef
  have hL : s0 ^ 2 ≤ L := by
    rw [← Real.log_exp (s0 ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hNr
  have hs00 : 0 ≤ s0 := le_trans zero_le_one (le_max_left _ _)
  have hs0s : s0 ≤ s := Real.le_sqrt_of_sq_le hL
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs0s
  have hspos : 0 < s := by linarith
  have hL0 : 0 ≤ L := le_trans (sq_nonneg _) hL
  have hLs : L = s ^ 2 := (Real.sq_sqrt hL0).symm
  -- the number of blocks `B` and the dimension `h = B d`
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set B : ℕ := ⌈κ * s / d⌉₊ with hBdef
  have hB1 : κ * s / d ≤ B := Nat.le_ceil _
  have hB2 : (B : ℝ) < κ * s / d + 1 := Nat.ceil_lt_add_one (by positivity)
  set h : ℕ := B * d with hhdef
  have hhR : (h : ℝ) = B * d := by push_cast [hhdef]; ring
  have hh1 : κ * s ≤ h := by rw [hhR]; rw [div_le_iff₀ hdpos] at hB1; linarith
  have hh2 : (h : ℝ) ≤ κ * s + d := by
    rw [hhR]
    have : (B : ℝ) * d < (κ * s / d + 1) * d := mul_lt_mul_of_pos_right hB2 hdpos
    rw [add_mul, div_mul_cancel₀ _ hdpos.ne'] at this
    linarith
  have hhpos : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh1
  have hBle : (B : ℝ) ≤ κ * s + 1 := by
    have : κ * s / d ≤ κ * s := div_le_self (by positivity) (by exact_mod_cast hd)
    linarith
  -- the odd modulus `Q`
  set x := (N : ℝ) ^ (1 / (h : ℝ)) with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by positivity)
  obtain ⟨Q, hQodd, hQ3, hxQ, hQx⟩ := exists_odd_between hx1
  have hxh : x ^ h = N := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, one_div_mul_cancel hhpos.ne',
      Real.rpow_one]
  have hNQ : N < Q ^ (B * d) := by
    have hh0 : h ≠ 0 := by intro h0; rw [h0] at hhpos; simp at hhpos
    have : (N : ℝ) < (Q : ℝ) ^ h := by
      rw [← hxh]; exact pow_lt_pow_left₀ hxQ (by linarith) hh0
    exact_mod_cast this
  have hcount := tower_count_bound hS hM0 hM hc hH hQodd (by omega) hNQ
  -- estimates
  have hbeta : Real.exp (-(α * h)) ≤ (volume S).toReal ^ B := by
    calc Real.exp (-(α * h)) = Real.exp (-(α * d)) ^ B := by
          rw [← Real.exp_nat_mul, hhR]; ring_nf
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hβ B
  have hx2 : x ^ 2 = Real.exp (2 * L / h) := by
    rw [hxdef, Real.rpow_def_of_pos hNpos, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hQ2 : (Q : ℝ) ^ 2 ≤ 9 * x ^ 2 := by nlinarith
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    nlinarith
  have hcoef : 9 * (8 * (B * M + 1) / c + 2) ≤ K' * s := by
    rw [hK']
    have h1 : (B : ℝ) * M ≤ (κ * s + 1) * M := mul_le_mul_of_nonneg_right hBle hM0
    have h2 : 8 * ((κ * s + 1) * M + 1) / c ≤ 8 * (κ * M + M + 1) / c * s := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hc.le
      have hMs : M * 1 ≤ M * s := mul_le_mul_of_nonneg_left hs1 hM0
      linarith
    have h3 : 8 * (B * M + 1) / c ≤ 8 * ((κ * s + 1) * M + 1) / c :=
      div_le_div_of_nonneg_right (by linarith) hc.le
    linarith
  have hD : 8 * (B * M + 1) * (Q : ℝ) ^ 2 / c + 2 ≤ K' * s * Real.exp (2 * L / h) := by
    rw [← hx2]
    have e1 : 8 * (B * M + 1) * (Q : ℝ) ^ 2 / c = 8 * (B * M + 1) / c * Q ^ 2 := by ring
    have hpos : 0 ≤ 8 * (B * M + 1) / c := by positivity
    calc 8 * (B * M + 1) * (Q : ℝ) ^ 2 / c + 2 ≤ (8 * (B * M + 1) / c + 2) * Q ^ 2 := by
          rw [e1, add_mul]; linarith
      _ ≤ (8 * (B * M + 1) / c + 2) * (9 * x ^ 2) := by gcongr
      _ = 9 * (8 * (B * M + 1) / c + 2) * x ^ 2 := by ring
      _ ≤ K' * s * x ^ 2 := by gcongr
  have hexp : Real.log (K' * s) + 2 * L / h + α * h ≤ (Real.sqrt (8 * α) + ε) * s := by
    have hl1 : Real.log (K' * s) ≤ ε * s / 2 := by
      have hsK : 4 * Real.sqrt K' / ε ≤ Real.sqrt s := by
        apply Real.le_sqrt_of_sq_le
        exact (le_max_left _ _).trans ((le_max_right _ _).trans hs0s)
      have hK : 0 ≤ Real.sqrt K' := Real.sqrt_nonneg _
      have h1 := log_le_two_sqrt (mul_pos hK'0 hspos)
      rw [Real.sqrt_mul hK'0.le] at h1
      have h2 : 4 * Real.sqrt K' ≤ ε * Real.sqrt s := by rw [div_le_iff₀ hε] at hsK; linarith
      have h3 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hspos.le
      have h5 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg s)
      have h4 : ε * Real.sqrt s * Real.sqrt s = ε * s := by rw [mul_assoc, h3]
      have h6 : 4 * Real.sqrt K' * Real.sqrt s = 2 * (2 * (Real.sqrt K' * Real.sqrt s)) := by ring
      linarith
    have hl2 : 2 * L / h ≤ Real.sqrt (2 * α) * s := by
      rw [div_le_iff₀ hhpos, hLs]
      have : Real.sqrt (2 * α) * κ = 2 := by
        rw [← two_div_sqrt_two_div hα, ← hκ]; field_simp
      calc 2 * s ^ 2 = (Real.sqrt (2 * α) * κ) * s * s := by rw [this]; ring
        _ = (Real.sqrt (2 * α) * s) * (κ * s) := by ring
        _ ≤ (Real.sqrt (2 * α) * s) * h := mul_le_mul_of_nonneg_left hh1 (by positivity)
    have hl3 : α * h ≤ Real.sqrt (2 * α) * s + α * d := by
      have e1 : α * κ = Real.sqrt (2 * α) := alpha_mul_sqrt_two_div hα
      have e2 : α * κ * s = Real.sqrt (2 * α) * s := by rw [e1]
      have e3 := mul_le_mul_of_nonneg_left hh2 hα.le
      have e4 : α * (κ * s + d) = α * κ * s + α * d := by ring
      linarith
    have hl4 : α * d ≤ ε * s / 2 := by
      have : 2 * α * d / ε ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs0s)
      rw [div_le_iff₀ hε] at this; linarith
    rw [sqrt_eight_mul]
    linarith
  -- conclusion
  have hDpos : 0 < 8 * (B * M + 1) * (Q : ℝ) ^ 2 / c + 2 := by positivity
  have hkey : Real.exp (-(Real.sqrt (8 * α) + ε) * s) * (K' * s * Real.exp (2 * L / h)) ≤
      Real.exp (-(α * h)) := by
    rw [← Real.exp_log (mul_pos hK'0 hspos), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have hfin : (N : ℝ) * Real.exp (-(Real.sqrt (8 * α) + ε) * s) *
      (8 * (B * M + 1) * (Q : ℝ) ^ 2 / c + 2) ≤ r 3 N * (8 * (B * M + 1) * (Q : ℝ) ^ 2 / c + 2) := by
    calc (N : ℝ) * Real.exp (-(Real.sqrt (8 * α) + ε) * s) * (8 * (B * M + 1) * (Q : ℝ) ^ 2 / c + 2)
        ≤ (N : ℝ) * (Real.exp (-(Real.sqrt (8 * α) + ε) * s) * (K' * s * Real.exp (2 * L / h))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le) hNpos.le
      _ ≤ (N : ℝ) * Real.exp (-(α * h)) := mul_le_mul_of_nonneg_left hkey hNpos.le
      _ ≤ (N : ℝ) * (volume S).toReal ^ B := mul_le_mul_of_nonneg_left hbeta hNpos.le
      _ ≤ _ := le_of_le_of_eq hcount (mul_comm _ _)
  exact le_of_mul_le_mul_right hfin hDpos

end LeanProofs
