import LeanProofs.E142.RepeatedSmoothing.Prop6BranchA

/-!
# repeated-smoothing, Proposition 6, Section 5.1: eq. (22) and eq. (23)

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 725-755.

* `p6_shell_basic`: the shell `S` is nonempty, `H = β/β_S > 0`, `D = He^{-b} ≥ 1`, `β h ≤ H`, and
  `h̃ = h/D` is a subdensity with `β h̃ ≤ e^b`.
* `p6_case1_first`: eq. (22). Lemma 3 on `(f, h)` with `a_h = log H`, `p = ⌈100m/(s₀b)⌉`:
  `m_X ≤ (5 + 100/s₀) m a/b`, `m_Y ≤ (6 + 101/s₀) m ≤ C_{s₀} m`, `β 𝔼 (f*Y)(h̃*X) ≥ e^{3s₀b/4}`.
* `p6_clip`: eq. (23). With `F = min(f*Y, e^{(K+10)b}/β)` and `β‖f*Y‖₂² < e^{Kb}`:
  `β 𝔼 (h̃*X) F ≥ e^{s₀b/2}`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.CapReduction

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : P6Par}

theorem p6_log_eight_le : Real.log 8 ≤ 3 := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith

/-- Elementary facts about a shell with `e^b ≤ H = β/β_S`. -/
theorem p6_shell_basic {β b : ℝ} (hβ : 0 < β) {Sh : Finset G} (hbH : Real.exp b ≤ β / beta Sh) :
    Sh.Nonempty ∧ 0 < β / beta Sh ∧ 1 ≤ β / beta Sh * Real.exp (-b) ∧
    IsDensity (mu Sh) ∧ (∀ x, β * mu Sh x ≤ Real.exp (Real.log (β / beta Sh))) ∧
    IsSubdensity (fun y => (β / beta Sh * Real.exp (-b))⁻¹ * mu Sh y) ∧
    (∀ x, β * ((β / beta Sh * Real.exp (-b))⁻¹ * mu Sh x) ≤ Real.exp b) ∧
    Real.log (β / beta Sh * Real.exp (-b)) = Real.log (β / beta Sh) - b := by
  have hSh : Sh.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, beta_empty, div_zero] at hbH
    exact absurd hbH (not_le.2 (Real.exp_pos b))
  have hbeta := beta_pos hSh
  have hH : 0 < β / beta Sh := by positivity
  have hD1 : 1 ≤ β / beta Sh * Real.exp (-b) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos b)]; linarith
  have hD : 0 < β / beta Sh * Real.exp (-b) := by positivity
  have hh : IsDensity (mu Sh) := isDensity_mu hSh
  refine ⟨hSh, hH, hD1, hh, ?_, ⟨fun y => mul_nonneg (inv_nonneg.2 hD.le) (mu_nonneg _ _), ?_⟩, ?_, ?_⟩
  · intro x
    rw [Real.exp_log hH, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mu_le Sh x) hβ.le
  · rw [← Finset.mul_expect, hh.2, mul_one]
    exact inv_le_one_of_one_le₀ hD1
  · intro x
    have h1 : mu Sh x ≤ (beta Sh)⁻¹ := mu_le Sh x
    have h2 : β * ((β / beta Sh * Real.exp (-b))⁻¹ * (beta Sh)⁻¹) = Real.exp b := by
      rw [Real.exp_neg]; field_simp
    calc β * ((β / beta Sh * Real.exp (-b))⁻¹ * mu Sh x)
        ≤ β * ((β / beta Sh * Real.exp (-b))⁻¹ * (beta Sh)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hD.le)) hβ.le
      _ = Real.exp b := h2
  · rw [Real.log_mul hH.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- **Eq. (22)** (lines 729-738). -/
theorem p6_case1_first (H : P6Hyp G Q) (hodd : Odd (Fintype.card G)) {Γ : Finset (AddChar G ℂ)}
    {ρ β : ℝ} (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {f q : G → ℝ} {m : ℝ} {idx : ℕ} (hf : IsDensity f) (hq : IsDensity q)
    (hc : HasPointCost q Γ ρ Q.P.U m idx) {a b v : ℝ} (hfa : ∀ x, β * f x ≤ Real.exp a)
    (hm2 : Q.P.U ^ 2 ≤ m) (hidx : (idx : ℝ) ≤ Q.P.U) {Sh : Finset G} (hb : Q.P.B0 ≤ b) (hba : b ≤ a)
    (haU : a ≤ Q.P.U)
    (hbH : Real.exp b ≤ β / beta Sh) (hpair : Real.exp b ≤ β * 𝔼 x, conv f q x * mu Sh x)
    (hlogH : Real.log (β / beta Sh) ≤ 2 * b - v + Q.P.s0 * b / 100) (hv0 : 0 ≤ v)
    (hs : Q.P.s0 * b ≤ v) :
    ∃ (s : ℝ) (X Y : G → ℝ) (mX mY : ℝ), omega Γ.card Q.P.U / 2 ≤ s ∧ s ≤ omega Γ.card Q.P.U ∧
      IsBohrPresentation Γ (s * ρ) ∧ IsRegular Γ (s * ρ) ∧ IsDensity X ∧ IsDensity Y ∧
      HasPointCost X Γ (s * ρ) Q.P.U mX 0 ∧ HasPointCost Y Γ ρ Q.P.U mY (idx + 1) ∧
      mX ≤ Q.CX1 * (m * a / b) ∧ mY ≤ Q.P.Cs * m ∧
      Real.exp (3 * Q.P.s0 * b / 4) ≤
        β * 𝔼 x, conv f Y x * conv (fun y => (β / beta Sh * Real.exp (-b))⁻¹ * mu Sh y) X x := by
  have hU := H.U_ge
  have hB1 := H.B0_gt
  have hb0 : 0 < b := by linarith
  have hs0 := H.capc.s0_pos
  have hs01 : Q.P.s0 ≤ 1 := by
    have := H.capc.s0_le; have := s0_le_aux H.capc; linarith
  have hm1 : 1 ≤ m := le_trans (one_le_pow₀ hU) hm2
  have hUm : Q.P.U ≤ m := le_trans (by nlinarith) hm2
  have hbm : b ≤ m := by linarith
  obtain ⟨_, hH, hD1, hh, hhcap, _, _, hlogD⟩ := p6_shell_basic hβ hbH
  have hD : 0 < β / beta Sh * Real.exp (-b) := by linarith
  have hε : 0 < Q.P.s0 * b / 100 := by positivity
  obtain ⟨s, X, Y, mX, mY, Δ, hs1, hs2, hVs, hregs, hXd, hYd, hXc, hYc, _, _, hmXb, hmYb, hΔ, hXY⟩ :=
    p6_sift hodd hU hV hreg hq hc hm1 hidx hβ hβ1 hf.isSubdensity hh.isSubdensity hfa hhcap hpair hε
  refine ⟨s, X, Y, mX, mY, hs1, hs2, hVs, hregs, hXd, hYd, hXc, hYc, ?_, ?_, ?_⟩
  · -- `m_X ≪ ma/b`
    have h1 := hmXb a (by linarith) (by linarith)
    have hr1 : m ≤ m * a / b := by rw [le_div_iff₀ hb0]; nlinarith
    have hr2 : a ≤ m * a / b := by rw [le_div_iff₀ hb0]; nlinarith
    have e : m / (Q.P.s0 * b / 100) * a = 100 / Q.P.s0 * (m * a / b) := by field_simp
    have h8 := p6_log_eight_le
    unfold P6Par.CX1
    nlinarith
  · -- `m_Y ≤ C_{s₀} m`
    have hc' : Real.log (β / beta Sh) - b ≤ 101 / 100 * b := by nlinarith
    have h1 := hmYb (101 / 100 * b) hc' (by positivity)
    have e : m / (Q.P.s0 * b / 100) * (101 / 100 * b) = 101 / Q.P.s0 * m := by field_simp
    have h8 := p6_log_eight_le
    have h2 : mY ≤ (6 + 101 / Q.P.s0) * m := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right H.Cs_ge (by linarith))
  · -- the pairing, divided by `D`
    have hB : Real.log 4 ≤ Q.P.s0 * b / 5 := by
      have := H.log4_le
      have : Q.P.s0 * Q.P.B0 ≤ Q.P.s0 * b := mul_le_mul_of_nonneg_left hb hs0.le
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith
    have h3 := eq22_energy (logD := Real.log (β / beta Sh) - b) (w := Q.P.s0 * b / 100)
      (Δ := Δ) (v := v) (b := b) (s0 := Q.P.s0) (by linarith) (by linarith) le_rfl hs hB
      (by positivity)
    have e1 : ∀ x, conv (fun y => (β / beta Sh * Real.exp (-b))⁻¹ * mu Sh y) X x
        = (β / beta Sh * Real.exp (-b))⁻¹ * conv (mu Sh) X x := fun x => l4_conv_const_mul _ _ _ x
    have e2 : β * 𝔼 x, conv f Y x * conv (fun y => (β / beta Sh * Real.exp (-b))⁻¹ * mu Sh y) X x
        = (β / beta Sh * Real.exp (-b))⁻¹ * (β * 𝔼 x, conv f Y x * conv (mu Sh) X x) := by
      simp_rw [e1]
      simp only [Finset.mul_expect]
      exact Finset.expect_congr rfl fun x _ => by ring
    rw [e2]
    have e3 : Real.exp (b - Δ - Real.log 4 - (Real.log (β / beta Sh) - b))
        = (β / beta Sh * Real.exp (-b))⁻¹ * (Real.exp (b - Δ) / 4) := by
      rw [← hlogD, Real.exp_sub, Real.exp_sub, Real.exp_log hD, Real.exp_log (by norm_num)]
      field_simp
    calc Real.exp (3 * Q.P.s0 * b / 4)
        ≤ Real.exp (b - Δ - Real.log 4 - (Real.log (β / beta Sh) - b)) := Real.exp_le_exp.2 h3
      _ = (β / beta Sh * Real.exp (-b))⁻¹ * (Real.exp (b - Δ) / 4) := e3
      _ ≤ _ := mul_le_mul_of_nonneg_left hXY (inv_nonneg.2 hD.le)

omit [AddCommGroup G] in
/-- **Eq. (23)** (lines 743-755): clipping `g = f*Y` at height `e^{(K+10)b}/β` loses at most `e^{-9b}` from
the pairing with a function `t ≥ 0`, `βt ≤ e^b`, when `β‖g‖₂² < e^{Kb}`. -/
theorem p6_clip {β b K s0 : ℝ} (hβ : 0 < β) {g t : G → ℝ} (hg : ∀ x, 0 ≤ g x)
    (htb : ∀ x, β * t x ≤ Real.exp b) (hE : β * l2sq g < Real.exp (K * b))
    (hpair : Real.exp (3 * s0 * b / 4) ≤ β * 𝔼 x, g x * t x) (hb : 0 ≤ b) (hs0 : 0 ≤ s0)
    (hB : Real.log 2 ≤ s0 * b / 4) :
    Real.exp (s0 * b / 2) ≤ β * 𝔼 x, t x * min (g x) (Real.exp ((K + 10) * b) / β) := by
  set T : ℝ := Real.exp ((K + 10) * b) / β with hT
  have hT0 : 0 < T := by positivity
  have h1 : 𝔼 x, (g x - min (g x) T) ≤ l2sq g / T := p6_expect_sub_min_le hg hT0
  have h2 : β * 𝔼 x, t x * (g x - min (g x) T) ≤ Real.exp b * 𝔼 x, (g x - min (g x) T) := by
    rw [Finset.mul_expect, Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    have h0 : 0 ≤ g x - min (g x) T := by linarith [min_le_left (g x) T]
    have := mul_le_mul_of_nonneg_right (htb x) h0
    linarith
  have h3 : Real.exp b * (l2sq g / T) ≤ Real.exp (-(9 * b)) := by
    have e : Real.exp b * (l2sq g / T) = Real.exp b * (β * l2sq g) / Real.exp ((K + 10) * b) := by
      rw [hT]; field_simp
    rw [e, div_le_iff₀ (Real.exp_pos _)]
    have e2 : Real.exp (-(9 * b)) * Real.exp ((K + 10) * b) = Real.exp b * Real.exp (K * b) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hE.le (Real.exp_pos _).le
  have h4 : 𝔼 x, t x * min (g x) T = (𝔼 x, g x * t x) - 𝔼 x, t x * (g x - min (g x) T) := by
    rw [← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun x _ => by ring
  have h5 := eq23_clip hb hs0 hB
  have h6 : Real.exp b * 𝔼 x, (g x - min (g x) T) ≤ Real.exp b * (l2sq g / T) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  rw [h4, mul_sub]
  linarith

end LeanProofs.E142.RepeatedSmoothing
