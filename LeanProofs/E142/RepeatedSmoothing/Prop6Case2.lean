import LeanProofs.E142.RepeatedSmoothing.Prop6Case1

/-!
# repeated-smoothing, Proposition 6, Section 5.2 (node P6d): a high shell of small mass

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 780-843.

`p6_case2`: one stage of the string (24). The frozen data are `f_start = f₀*θ`, `q` (budget `m`, index
`idx`), the shell `S` with height `b` and the energy `v`; the stage data are `f_i° = f₀*θ_i` with the cap
`a_{k+i}` and `β 𝔼 (f_i°*q) h ≥ e^{d_i b}`. One of three things holds:
* (18) holds with `R = a_{k+i+1}`;
* `v_Y ≥ ζ b`: the ordinary state `(f_i°, Y)` at cap `a_{k+i}`, budget `max(m, m_Y) ≤ C_ζ m`;
* a failed cap test: `f_{i+1}° = f_start*μ_C*μ_C` has the cap `a_{k+i+1}` and (24) holds at `i + 1`.

Every hypothesis of `Lemma_4` at `κ = 1/8`, `η = ζ`, `C₁ = 1` is checked here: scale `β' = β/D ≤ 1`,
`β' h ≤ e^b`, cap `b ≤ L`, host `V_*`, index `0`, budget `max(m, m_X)` with
`L² ≤ m ≤ max(m, m_X) ≤ CB · m a_{k+i}/b ≤ L⁶`, `b/8 ≤ (2d_i - 1 - 2ζ) b ≤ v_X`, `v_high ≤ (3/4)B₀ ≤ v_X`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.CapReduction

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : P6Par}

/-- "At each such stage `a_{j+i} ≥ d_i b`" (line 789): a pairing `β 𝔼 (f*q) h` with `βf ≤ e^a` and
densities `q, h` is at most `e^a`. -/
theorem p6_target_le_cap {β a t : ℝ} {f q h : G → ℝ} (hfa : ∀ x, β * f x ≤ Real.exp a)
    (hq : IsDensity q) (hh : IsDensity h) (hp : Real.exp t ≤ β * 𝔼 x, conv f q x * h x) : t ≤ a := by
  have h1 : β * 𝔼 x, conv f q x * h x ≤ Real.exp a := by
    rw [Finset.mul_expect]
    calc 𝔼 x, β * (conv f q x * h x) ≤ 𝔼 x, Real.exp a * h x :=
          Finset.expect_le_expect fun x _ => by
            have := mul_le_mul_of_nonneg_right (l4_mul_conv_le_exp hfa hq x) (hh.1 x)
            linarith
      _ = Real.exp a := by rw [← Finset.mul_expect, hh.2, mul_one]
  exact Real.exp_le_exp.1 (hp.trans h1)

theorem p6_case2 (H : P6Hyp G Q) (hodd : Odd (Fintype.card G)) {f₀ : G → ℝ}
    {Γ : Finset (AddChar G ℂ)} {ρ β : ℝ} (hf₀ : IsDensity f₀) (hV : IsBohrPresentation Γ ρ)
    (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {k i : ℕ} {m : ℝ} {idx : ℕ} {θ q θi : G → ℝ} (hθ : IsDensity θ) (hq : IsDensity q)
    (hc : HasPointCost q Γ ρ Q.P.U m idx)
    (hm2 : Q.P.U ^ 2 ≤ m) (hmb : m ≤ Q.Cm * Q.P.U ^ (2 + Q.P.τ)) (hidx : (idx : ℝ) ≤ Q.P.U)
    {b v : ℝ} {Sh : Finset G} (hb : Q.P.B0 ≤ b) (hba : b ≤ Q.P.cap k)
    (hbH : Real.exp b ≤ β / beta Sh)
    (hhD : ∀ x, mu Sh x ≤ β / beta Sh * Real.exp (-b) * conv (conv f₀ θ) q x)
    (hlogH : Real.log (β / beta Sh) ≤ 2 * b - v + Q.P.ζ * b / 100) (hv0 : 0 ≤ v)
    (hi : i ≤ Q.P.J) (hθi : IsDensity θi)
    (hcapi : ∀ x, β * conv f₀ θi x ≤ Real.exp (Q.P.cap (k + i)))
    (hpairi : Real.exp (Q.P.d i * b) ≤ β * 𝔼 x, conv (conv f₀ θi) q x * mu Sh x) :
    P6Goal f₀ Γ ρ β Q.P.U Q.P.τ Q.K6 Q.K6' ∨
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
  have hm1 : 1 ≤ m := le_trans (one_le_pow₀ hU) hm2
  have hm0 : 0 ≤ m := by linarith
  have hUm : Q.P.U ≤ m := le_trans (by nlinarith) hm2
  have hbU : b ≤ Q.P.U := hba.trans (cap_le_U H.capc k)
  have hbm : b ≤ m := by linarith
  have ha0 := cap_pos H.capc (k + i)
  have haU := cap_le_U H.capc (k + i)
  have hd9 := d_ge H.capc hi
  have hd1 := d_le_one H.capc i
  obtain ⟨_, _, hCB1⟩ := H.consts_ge
  have hCB0 : 0 ≤ Q.CB := by linarith
  have hfid : IsDensity (conv f₀ θi) := hf₀.conv hθi
  have hfd : IsDensity (conv f₀ θ) := hf₀.conv hθ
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
    p6_sift hodd hU hV hreg hq hc hm1 hidx hβ hβ1 hfid.isSubdensity hh.isSubdensity hcapi hhcap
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
    have e2 : Q.CB * r = 6 * r + 100 / Q.P.ζ * r := by unfold P6Par.CB; ring
    rw [e2]; linarith
  have hm₁r : max m mX ≤ Q.CB * r := by
    refine max_le ?_ hmX
    have : 10 / 9 * r ≤ Q.CB * r := mul_le_mul_of_nonneg_right (by
      have h1 : 0 ≤ 100 / Q.P.ζ := by positivity
      unfold P6Par.CB; linarith) hr0
    linarith
  have hm₁6 : max m mX ≤ Q.P.U ^ 6 := by
    have h1 : Q.CB * r ≤ Q.CB * (Q.Cm * Q.P.U ^ (2 + Q.P.τ) * Q.P.U) :=
      mul_le_mul_of_nonneg_left (hrU.trans (mul_le_mul_of_nonneg_right hmb hU0.le)) hCB0
    linarith [H.sixB]
  -- Lemma 4 on `(h, X)` with scale `β' = β/D`
  have h34 : 3 / 4 * b ≤ (2 * Q.P.d i - 1 - 2 * Q.P.ζ) * b :=
    mul_le_mul_of_nonneg_right (by linarith) hb0.le
  obtain ⟨Γ', ρ', hV', hreg', hρ', hen, hrank, hrad⟩ :=
    H.l4b (β / (β / beta Sh * Real.exp (-b))) b (mu Sh) (by positivity)
      ((div_le_self hβ.le hD1).trans hβ1) hh.isSubdensity
      (fun x => by rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_inv_mul]; exact hhtcap x)
      (by linarith) Γ (s * ρ) hVs hregs X (max m mX) 0 hXd
      (l4_hasPointCost_mono hXc (le_max_right _ _)) (by push_cast; linarith)
      (hm2.trans (le_max_left _ _)) hm₁6 (by linarith) (by linarith [H.vhb_le])
  have hρ'0 := hV'.2.1
  have hd : 0 < Γ.card := hV.1.card_pos
  have hρ := hV.2.1
  have hs0' : 0 < s := lt_of_lt_of_le (by have := omega_pos hd hU0; positivity) hs1
  have hsρ : s * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (hs2.trans (p6_omega_le_one hd hU))
  -- the rank bound
  have hrank' : (Γ'.card : ℝ)
      ≤ (Γ.card : ℝ) + Q.K6 * (Q.P.cap (k + i + 1) * Q.P.U ^ (2 + 4 * Q.P.τ)) := by
    have hcd := aux_cost_CD H.capc hm0 hb0 one_pos one_pos (by linarith : b ≤ 1 * Q.P.U) hCB0
      (k + i) hm₁r
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, one_mul] at hcd
    have hfin := H.rank_final (mul_nonneg H.Kb_nonneg hCB0) H.K6D hm0 hmb (k + i)
    have := mul_le_mul_of_nonneg_left hcd H.Kb_nonneg
    linarith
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
      ≤ β / (β / beta Sh * Real.exp (-b)) * l2sq (conv (mu Sh) (mu (bohr Γ' ρ'))) := by
    obtain ⟨_, hstep⟩ := d_step Q.P hζ.le i hd1 hb0.le
    have h1 : (1 - Q.P.ζ) * ((2 * Q.P.d i - 1 - 2 * Q.P.ζ) * b)
        ≤ (1 - Q.P.ζ) * Real.log (β / (β / beta Sh * Real.exp (-b)) * l2sq (conv (mu Sh) X)) :=
      mul_le_mul_of_nonneg_left hvX' (by linarith)
    exact (Real.exp_le_exp.2 (hstep.trans h1)).trans hen
  rcases p6_cap_test (f₀ := f₀) hβ hV' hreg' (hρ'.trans hsρ) (H.cap_floor (k + i + 1)) hrank' hrad'
    with hg | hfail
  · exact Or.inl hg
  · right; right
    have hμd : IsDensity (mu (bohr Γ' ρ')) := isDensity_mu (bohr_nonempty Γ' hρ'0.le)
    have hθμ : IsDensity (conv θ (mu (bohr Γ' ρ'))) := hθ.conv hμd
    refine ⟨conv (conv θ (mu (bohr Γ' ρ'))) (mu (bohr Γ' ρ')), hθμ.conv hμd, ?_, ?_⟩
    · intro x; rw [p6_conv_conv]; exact hfail _ hθμ x
    · -- (24) at the next index
      have e1 : conv (conv f₀ (conv (conv θ (mu (bohr Γ' ρ'))) (mu (bohr Γ' ρ')))) q
          = conv (conv (conv (conv f₀ θ) q) (mu (bohr Γ' ρ'))) (mu (bohr Γ' ρ')) := by
        rw [p6_conv_conv, p6_conv_conv]
        funext x
        rw [conv_right_comm]
        have : conv (conv (conv f₀ θ) (mu (bohr Γ' ρ'))) q
            = conv (conv (conv f₀ θ) q) (mu (bohr Γ' ρ')) :=
          funext fun y => conv_right_comm _ _ _ y
        rw [this]
      rw [e1, p6_expect_conv_mul_symm _ _ _ (p6_mu_bohr_neg Γ' ρ')]
      have hle : ∀ x, (β / beta Sh * Real.exp (-b))⁻¹ * conv (mu Sh) (mu (bohr Γ' ρ')) x
          ≤ conv (conv (conv f₀ θ) q) (mu (bohr Γ' ρ')) x := by
        intro x
        rw [← l4_conv_const_mul]
        refine conv_le_conv (fun y => ?_) hμd.1 x
        rw [inv_mul_le_iff₀ hD]; exact hhD y
      have h2 : (β / beta Sh * Real.exp (-b))⁻¹ * l2sq (conv (mu Sh) (mu (bohr Γ' ρ')))
          ≤ 𝔼 x, conv (conv (conv f₀ θ) q) (mu (bohr Γ' ρ')) x
              * conv (mu Sh) (mu (bohr Γ' ρ')) x := by
        unfold l2sq
        rw [Finset.mul_expect]
        refine Finset.expect_le_expect fun x _ => ?_
        have h0 : 0 ≤ conv (mu Sh) (mu (bohr Γ' ρ')) x := conv_nonneg hh.1 hμd.1 x
        calc (β / beta Sh * Real.exp (-b))⁻¹ * conv (mu Sh) (mu (bohr Γ' ρ')) x ^ 2
            = (β / beta Sh * Real.exp (-b))⁻¹ * conv (mu Sh) (mu (bohr Γ' ρ')) x
                * conv (mu Sh) (mu (bohr Γ' ρ')) x := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hle x) h0
      calc Real.exp (Q.P.d (i + 1) * b)
          ≤ β / (β / beta Sh * Real.exp (-b)) * l2sq (conv (mu Sh) (mu (bohr Γ' ρ'))) := hen'
        _ = β * ((β / beta Sh * Real.exp (-b))⁻¹ * l2sq (conv (mu Sh) (mu (bohr Γ' ρ')))) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hβ.le

end LeanProofs.E142.RepeatedSmoothing
