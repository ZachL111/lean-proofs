import LeanProofs.Common.IncrCase1

/-!
# Theorem 2.6 of `replica-permutation` and `coupled-skipping`, Case 2 (`s < s₀`): one stage of the string

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 769-790.

`inc_case2`: at stage `i` of a Case 2 string (invariant (sec2-case2-inv)), one of three things holds: the
conclusion of the theorem (a successful cap test); `v_Y ≥ ζℓ` (return to an ordinary state at cap `a_{k+i}`
with `(f_i°, Y, max(m, m_Y))`); or, after a failed test, (sec2-case2-inv) at stage `i+1` with
`f_{i+1}° = f_start*μ_C*μ_C`. The final assertion of Lemma 2.4 is called on `(h, X)` with scale `β' = β/D`,
cap `ℓ`, `κ = 1/8`, `C₁ = 1`, `η = ζ`. The proof is that of `p6_case2` of repeated-smoothing with `f₀` a
subdensity, budgets at least `U`, and the rank accounting of (sec2-aux-cost).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IncrRS

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : IPar}

theorem inc_case2 (H : IHyp G Q) (hodd : Odd (Fintype.card G)) {f₀ : G → ℝ}
    {Γ : Finset (AddChar G ℂ)} {ρ β v0 m0 : ℝ} (hf₀ : IsSubdensity f₀) (hV : IsBohrPresentation Γ ρ)
    (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {k i : ℕ} {m : ℝ} {idx : ℕ} {θ q θi : G → ℝ} (hθ : IsDensity θ) (hq : IsDensity q)
    (hc : HasPointCost q Γ ρ Q.P.U m idx)
    (hUm : Q.P.U ≤ m) (hmb : m ≤ Q.Cm * (m0 * Q.P.U ^ Q.P.τ))
    (hmb6 : m ≤ Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ)) (hidx : (idx : ℝ) ≤ Q.P.U)
    {b v : ℝ} {Sh : Finset G} (hb : Q.P.B0 ≤ b) (hba : b ≤ Q.P.cap k)
    (hbH : Real.exp b ≤ β / beta Sh)
    (hhD : ∀ x, mu Sh x ≤ β / beta Sh * Real.exp (-b) * conv (conv f₀ θ) q x)
    (hlogH : Real.log (β / beta Sh) ≤ 2 * b - v + Q.P.ζ * b / 100) (hv0 : 0 ≤ v)
    (hi : i ≤ Q.P.J) (hθi : IsDensity θi)
    (hcapi : ∀ x, β * conv f₀ θi x ≤ Real.exp (Q.P.cap (k + i)))
    (hpairi : Real.exp (Q.P.d i * b) ≤ β * 𝔼 x, conv (conv f₀ θi) q x * mu Sh x)
    (hv0p : 0 < v0) (hm0p : 0 < m0) (hφ : Q.P.φ ^ Q.P.J * v0 ≤ v) (hvb : v ≤ b) :
    IncGoal f₀ Γ ρ β Q.P.U Q.P.τ Q.P.vstar (Q.P.φ ^ Q.P.J / 2) v0 m0 Q.K6 Q.K6' ∨
    (∃ (Y : G → ℝ) (m' : ℝ), IsDensity Y ∧ HasPointCost Y Γ ρ Q.P.U m' (idx + 1) ∧ m ≤ m' ∧
        m' ≤ Q.P.Cζ * m ∧ Q.P.ζ * b ≤ Real.log (β * l2sq (conv (conv f₀ θi) Y))) ∨
    (∃ θi' : G → ℝ, IsDensity θi' ∧
        (∀ x, β * conv f₀ θi' x ≤ Real.exp (Q.P.cap (k + i + 1))) ∧
        Real.exp (Q.P.d (i + 1) * b) ≤ β * 𝔼 x, conv (conv f₀ θi') q x * mu Sh x) := by
  have hU := H.U_ge
  have hU0 := H.U_pos
  have hU2 := H.U_ge_two
  have hB1 := H.B0_gt
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hs0 := H.capc.s0_pos
  have hζ := H.capc.ζ_pos
  have hζ40 := s0_le_aux H.capc
  have hm1 : 1 ≤ m := le_trans hU hUm
  have hm0 : 0 ≤ m := by linarith
  have hbU : b ≤ Q.P.U := hba.trans (cap_le_U H.capc k)
  have hbm : b ≤ m := by linarith
  have ha0 := cap_pos H.capc (k + i)
  have haU := cap_le_U H.capc (k + i)
  have hd9 := d_ge H.capc hi
  have hd1 := d_le_one H.capc i
  obtain ⟨_, _, hCB1⟩ := H.consts_ge
  have hCB0 : 0 ≤ Q.CB := by linarith
  have hfid : IsSubdensity (conv f₀ θi) := hf₀.conv hθi
  obtain ⟨_, hH, hD1, hh, hhcap, hht, hhtcap, hlogD⟩ := p6_shell_basic hβ hbH
  have hD : 0 < β / beta Sh * Real.exp (-b) := by linarith
  have hda : Q.P.d i * b ≤ Q.P.cap (k + i) := p6_target_le_cap hcapi hq hh hpairi
  have hdb : 0 ≤ Q.P.d i * b := mul_nonneg (by linarith) hb0.le
  have hmCζ : m ≤ Q.P.Cζ * m := by
    have h1 : 0 ≤ 200 / Q.P.ζ := by positivity
    exact le_mul_of_one_le_left hm0 (by linarith [H.Cζ_ge])
  have hε : 0 < Q.P.ζ * b / 100 := by positivity
  have h9b : 9 / 10 * b ≤ Q.P.d i * b := mul_le_mul_of_nonneg_right hd9 hb0.le
  have hζ1 : Q.P.ζ * b ≤ 1 / 40 * b := mul_le_mul_of_nonneg_right hζ40 hb0.le
  have hζb : 0 ≤ Q.P.ζ * b := by positivity
  obtain ⟨s, X, Y, mX, mY, Δ, hs1, hs2, hVs, hregs, hXd, hYd, hXc, hYc, _, _, hmXb, hmYb, hΔ, hXY⟩ :=
    p6_sift hodd hU hV hreg hq hc hm1 hidx hβ hβ1 hfid hh.isSubdensity hcapi hhcap
      hpairi hε
  have h8 := p6_log_eight_le
  -- `m_Y ≤ C_ζ m`
  have hmY : mY ≤ Q.P.Cζ * m := by
    have hc' : Real.log (β / beta Sh) - Q.P.d i * b ≤ 2 * b := by linarith
    have h1 := hmYb (2 * b) hc' (by positivity)
    have e : m / (Q.P.ζ * b / 100) * (2 * b) = 200 / Q.P.ζ * m := by field_simp; ring
    have e' : (m / (Q.P.ζ * b / 100) + 1) * (2 * b) = 200 / Q.P.ζ * m + 2 * b := by
      rw [add_mul, e]; ring
    rw [e'] at h1
    have h2 : mY ≤ (6 + 200 / Q.P.ζ) * m := by
      have e2 : (6 + 200 / Q.P.ζ) * m = 6 * m + 200 / Q.P.ζ * m := by ring
      rw [e2]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right H.Cζ_ge hm0)
  by_cases hvY : Q.P.ζ * b ≤ Real.log (β * l2sq (conv (conv f₀ θi) Y))
  · exact Or.inr (Or.inl ⟨Y, max m mY, hYd, l4_hasPointCost_mono hYc (le_max_right _ _),
      le_max_left _ _, max_le hmCζ hmY, hvY⟩)
  rw [not_le] at hvY
  -- eq. (25)
  have hXY' : Real.exp (Q.P.d i * b - Δ - Real.log 4)
      ≤ β * 𝔼 x, conv (conv f₀ θi) Y x * conv (mu Sh) X x := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]; exact hXY
  obtain ⟨hEY, hEX, hcs⟩ := p6_pair_cs hβ hXY'
  have hvXeq : Real.log (β / (β / beta Sh * Real.exp (-b)) * l2sq (conv (mu Sh) X))
      = Real.log (β * l2sq (conv (mu Sh) X)) - (Real.log (β / beta Sh) - b) := by
    rw [div_mul_eq_mul_div, Real.log_div hEX.ne' hD.ne', hlogD]
  have hB16 : Real.log 16 ≤ Q.P.ζ * b / 2 := by
    have h1 := H.log4_le
    have h2 : Q.P.s0 * Q.P.B0 ≤ Q.P.s0 * b := mul_le_mul_of_nonneg_left hb hs0.le
    have h3 := mul_le_mul_of_nonneg_right H.capc.s0_le hb0.le
    have h4 := p6_log_sixteen
    linarith
  obtain ⟨_, hvX⟩ := eq25_energy (b := b) (v := v) (w := Q.P.ζ * b / 100) (Δ := Δ)
    (logD := Real.log (β / beta Sh) - b) (ζ := Q.P.ζ) (d := Q.P.d i)
    (vX := Real.log (β / (β / beta Sh * Real.exp (-b)) * l2sq (conv (mu Sh) X)))
    (vY := Real.log (β * l2sq (conv (conv f₀ θi) Y)))
    (by linarith) (by linarith) le_rfl hv0 hB16 hζb (by rw [hvXeq]; linarith [p6_log_sixteen])
  have hvX' := hvX hvY
  -- the budget of the call
  set r : ℝ := m * Q.P.cap (k + i) / b with hr
  have hr1 : m ≤ 10 / 9 * r := by
    rw [hr, ← mul_div_assoc, le_div_iff₀ hb0]
    have : m * b ≤ m * (10 / 9 * Q.P.cap (k + i)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm0
    linarith
  have hr2 : Q.P.cap (k + i) ≤ r := by
    rw [hr, le_div_iff₀ hb0]
    have := mul_le_mul_of_nonneg_right hbm ha0.le
    linarith
  have hr0 : 0 ≤ r := by linarith
  have hrU : r ≤ m * Q.P.U := by
    rw [hr, div_le_iff₀ hb0]
    have h1 : m * Q.P.cap (k + i) ≤ m * Q.P.U := mul_le_mul_of_nonneg_left haU hm0
    have h2 : m * Q.P.U ≤ m * Q.P.U * b := le_mul_of_one_le_right (mul_nonneg hm0 hU0.le) hb1
    linarith
  have hmX : mX ≤ Q.CB * r := by
    have h1 := hmXb (Q.P.cap (k + i)) (by linarith) ha0.le
    have e : m / (Q.P.ζ * b / 100) * Q.P.cap (k + i) = 100 / Q.P.ζ * r := by
      rw [hr]; field_simp
    have e' : (m / (Q.P.ζ * b / 100) + 1) * Q.P.cap (k + i)
        = 100 / Q.P.ζ * r + Q.P.cap (k + i) := by rw [add_mul, e]; ring
    rw [e'] at h1
    have e2 : Q.CB * r = 6 * r + 100 / Q.P.ζ * r := by unfold IPar.CB; ring
    rw [e2]; linarith
  have hm₁r : max m mX ≤ Q.CB * r := by
    refine max_le ?_ hmX
    have : 10 / 9 * r ≤ Q.CB * r := mul_le_mul_of_nonneg_right (by
      have h1 : 0 ≤ 100 / Q.P.ζ := by positivity
      unfold IPar.CB; linarith) hr0
    linarith
  have hm₁6 : max m mX ≤ Q.P.U ^ 6 := by
    have h1 : Q.CB * r ≤ Q.CB * (Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ) * Q.P.U) :=
      mul_le_mul_of_nonneg_left (hrU.trans (mul_le_mul_of_nonneg_right hmb6 hU0.le)) hCB0
    linarith [H.sixB]
  -- Lemma 4 on `(h, X)` with scale `β' = β/D`
  have h34 : 3 / 4 * b ≤ (2 * Q.P.d i - 1 - 2 * Q.P.ζ) * b :=
    mul_le_mul_of_nonneg_right (by linarith) hb0.le
  obtain ⟨Γ', ρ', hV', hreg', hρ', hen, hrank, hrad⟩ :=
    H.l4b (β / (β / beta Sh * Real.exp (-b))) b (mu Sh) hh.isSubdensity
      (fun x => by rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_inv_mul]; exact hhtcap x)
      (by positivity) ((div_le_self hβ.le hD1).trans hβ1)
      (by linarith) Γ (s * ρ) hVs hregs X (max m mX) 0 hXd
      (l4_hasPointCost_mono hXc (le_max_right _ _)) (hm1.trans (le_max_left _ _))
      (by push_cast; linarith)
      (hUm.trans (le_max_left _ _)) hm₁6 (by linarith) (by linarith [H.vhb_le])
  have hρ'0 := hV'.2.1
  have hd : 0 < Γ.card := hV.1.card_pos
  have hρ := hV.2.1
  have hs0' : 0 < s := lt_of_lt_of_le (by have := omega_pos hd hU0; positivity) hs1
  have hsρ : s * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (hs2.trans (p6_omega_le_one hd hU))
  -- the rank bound
  have hφJ := H.φJ_pos
  have hrank' : (Γ'.card : ℝ)
      ≤ Q.K6 * (Q.P.cap (k + i + 1) * m0 * Q.P.U ^ (3 * Q.P.τ) / (1 + v0)) := by
    have hcd := LeanProofs.IncrRP.aux_cost_CD (k := k + i) H.capc hv0p hm0 hCB0 hφ
      hb1 (by linarith : v ≤ 2 * b) hm₁r
    have hpos : 0 ≤ Q.CB * (1 + 2 / Q.P.φ ^ Q.P.J) := mul_nonneg hCB0 (by positivity)
    have hfin := H.rank_final hv0p hm0p (mul_nonneg H.Kb_nonneg hpos) H.K6D hm0 hmb (k + i)
    have h3 := mul_le_mul_of_nonneg_left hcd H.Kb_nonneg
    have e : Q.Kb * (Q.CB * (1 + 2 / Q.P.φ ^ Q.P.J)
          * (m * Q.P.cap (k + i) * Q.P.U ^ Q.P.τ / (1 + v0)))
        = Q.Kb * (Q.CB * (1 + 2 / Q.P.φ ^ Q.P.J))
          * (m * Q.P.cap (k + i) * Q.P.U ^ Q.P.τ / (1 + v0)) := by ring
    have e2 : Q.Kb * max m mX * Q.P.U ^ Q.P.τ = Q.Kb * (max m mX * Q.P.U ^ Q.P.τ) := by ring
    rw [e2] at hrank
    linarith
  have hrad2 : Q.Kb * Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)
      = Q.Kb * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) := by ring
  rw [hrad2] at hrad
  -- the radius bound
  have hl := H.logU_ge
  have hl2 := H.log_two_d hd
  have hLL : 0 ≤ Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U) :=
    mul_nonneg (by linarith) (by linarith)
  have hdil := H.log_dilate hd hs1
  have hK6' := mul_le_mul_of_nonneg_right H.K6'D hLL
  have hrad' : Real.log (ρ / ρ')
      ≤ Q.K6' * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) := by
    have e : Real.log (ρ / ρ') = Real.log (s * ρ / ρ') - Real.log s := by
      rw [Real.log_div hρ.ne' hρ'0.ne', Real.log_div (by positivity) hρ'0.ne',
        Real.log_mul hs0'.ne' hρ.ne']
      ring
    rw [e]; linarith
  -- the energy after Lemma 4
  have hen' : Real.exp (Q.P.d (i + 1) * b)
      ≤ β / (β / beta Sh * Real.exp (-b)) * l2sq (conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ'))) := by
    obtain ⟨_, hstep⟩ := d_step Q.P hζ.le i hd1 hb0.le
    have h1 : (1 - Q.P.ζ) * ((2 * Q.P.d i - 1 - 2 * Q.P.ζ) * b)
        ≤ (1 - Q.P.ζ) * Real.log (β / (β / beta Sh * Real.exp (-b)) * l2sq (conv (mu Sh) X)) :=
      mul_le_mul_of_nonneg_left hvX' (by linarith)
    exact (Real.exp_le_exp.2 (hstep.trans h1)).trans hen
  have hcc : Q.P.φ ^ Q.P.J / 2 * v0 ≤ Q.P.cap (k + i) := by
    have h0 : 0 ≤ Q.P.φ ^ Q.P.J * v0 := mul_nonneg hφJ.le hv0p.le
    linarith
  rcases inc_cap_test (f₀ := f₀) hβ hV' hreg' (hρ'.trans hsρ) (cap_ge Q.P (k + i + 1)) (H.cc_le hcc)
    hrank' hrad' with hg | hfail
  · exact Or.inl hg
  · right; right
    have hμd : IsDensity (mu (bohr (Γ ∪ Γ') ρ')) := isDensity_mu (bohr_nonempty _ hρ'0.le)
    have hθμ : IsDensity (conv θ (mu (bohr (Γ ∪ Γ') ρ'))) := hθ.conv hμd
    refine ⟨conv (conv θ (mu (bohr (Γ ∪ Γ') ρ'))) (mu (bohr (Γ ∪ Γ') ρ')), hθμ.conv hμd, ?_, ?_⟩
    · intro x; rw [p6_conv_conv]; exact hfail _ hθμ x
    · -- (24) at the next index
      have e1 : conv (conv f₀ (conv (conv θ (mu (bohr (Γ ∪ Γ') ρ'))) (mu (bohr (Γ ∪ Γ') ρ')))) q
          = conv (conv (conv (conv f₀ θ) q) (mu (bohr (Γ ∪ Γ') ρ'))) (mu (bohr (Γ ∪ Γ') ρ')) := by
        rw [p6_conv_conv, p6_conv_conv]
        funext x
        rw [conv_right_comm]
        have : conv (conv (conv f₀ θ) (mu (bohr (Γ ∪ Γ') ρ'))) q
            = conv (conv (conv f₀ θ) q) (mu (bohr (Γ ∪ Γ') ρ')) :=
          funext fun y => conv_right_comm _ _ _ y
        rw [this]
      rw [e1, p6_expect_conv_mul_symm _ _ _ (p6_mu_bohr_neg (Γ ∪ Γ') ρ')]
      have hle : ∀ x, (β / beta Sh * Real.exp (-b))⁻¹ * conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ')) x
          ≤ conv (conv (conv f₀ θ) q) (mu (bohr (Γ ∪ Γ') ρ')) x := by
        intro x
        rw [← l4_conv_const_mul]
        refine conv_le_conv (fun y => ?_) hμd.1 x
        rw [inv_mul_le_iff₀ hD]; exact hhD y
      have h2 : (β / beta Sh * Real.exp (-b))⁻¹ * l2sq (conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ')))
          ≤ 𝔼 x, conv (conv (conv f₀ θ) q) (mu (bohr (Γ ∪ Γ') ρ')) x
              * conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ')) x := by
        unfold l2sq
        rw [Finset.mul_expect]
        refine Finset.expect_le_expect fun x _ => ?_
        have h0 : 0 ≤ conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ')) x := conv_nonneg hh.1 hμd.1 x
        calc (β / beta Sh * Real.exp (-b))⁻¹ * conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ')) x ^ 2
            = (β / beta Sh * Real.exp (-b))⁻¹ * conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ')) x
                * conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ')) x := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hle x) h0
      calc Real.exp (Q.P.d (i + 1) * b)
          ≤ β / (β / beta Sh * Real.exp (-b)) * l2sq (conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ'))) := hen'
        _ = β * ((β / beta Sh * Real.exp (-b))⁻¹ * l2sq (conv (mu Sh) (mu (bohr (Γ ∪ Γ') ρ')))) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hβ.le

end LeanProofs.Incr
