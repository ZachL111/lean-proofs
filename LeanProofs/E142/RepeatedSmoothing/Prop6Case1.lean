import LeanProofs.E142.RepeatedSmoothing.Prop6Case1b

/-!
# repeated-smoothing, Proposition 6, Section 5.1 (node P6c): a shell of moderate height

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 725-778.

`p6_case1`: at an ordinary state (`f = f₀*θ`, cap `a_k`, `q` on the original host with budget `m` and index
`idx`) with shell data `b, S` from eq. (9) and `s₀ b ≤ v`, one of three things holds:
* (18) holds with `R = a_{k+1}` (a successful cap test);
* `v_Y ≥ K b`: the state `(f, Y)` at the same cap, budget `max(m, m_Y) ≤ C_{s₀} m`, index `idx + 1`;
* a failed cap test: `θ' = θ*μ_C` has the cap `a_{k+1}`, and with `q' = q` (budget `m`, index `idx`) or
  `q' = Y` (budget `max(m, m_Y)`, index `idx + 1`) the new log energy is at least `s₀ b/4`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.CapReduction

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : P6Par}

theorem p6_log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-- After a failed test: if `0 ≤ u ≤ f*q` pointwise and `β‖u*μ‖₂² ≥ e^t`, then the state
`(f*μ, q)` has log energy at least `t` (lines 773-776). -/
theorem p6_energy_after {β t : ℝ} (hβ : 0 < β) {f q u μ : G → ℝ} (hf : IsDensity f)
    (hq : IsDensity q) (hμ : IsDensity μ) (hu0 : ∀ x, 0 ≤ u x) (hu : ∀ x, u x ≤ conv f q x)
    (h : Real.exp t ≤ β * l2sq (conv u μ)) : t ≤ Real.log (β * l2sq (conv (conv f μ) q)) := by
  have e : conv (conv f μ) q = conv (conv f q) μ := funext fun x => conv_right_comm f μ q x
  rw [e, Real.le_log_iff_exp_le (p6_energy_pos hβ (hf.conv hq) hμ)]
  have hle : l2sq (conv u μ) ≤ l2sq (conv (conv f q) μ) := by
    have := l4_l2sq_conv_le_of_le (c := 1) (u := u) (v := conv f q) (θ := μ) hu0 hμ.1
      (fun x => by rw [one_mul]; exact hu x)
    simpa using this
  exact h.trans (mul_le_mul_of_nonneg_left hle hβ.le)

theorem p6_case1 (H : P6Hyp G Q) (hodd : Odd (Fintype.card G)) {f₀ : G → ℝ}
    {Γ : Finset (AddChar G ℂ)} {ρ β : ℝ} (hf₀ : IsDensity f₀) (hV : IsBohrPresentation Γ ρ)
    (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {k : ℕ} {m : ℝ} {idx : ℕ} {θ q : G → ℝ} (hθ : IsDensity θ) (hq : IsDensity q)
    (hc : HasPointCost q Γ ρ Q.P.U m idx) (hcap : ∀ x, β * conv f₀ θ x ≤ Real.exp (Q.P.cap k))
    (hm2 : Q.P.U ^ 2 ≤ m) (hmb : m ≤ Q.Cm * Q.P.U ^ (2 + Q.P.τ)) (hidx : (idx : ℝ) ≤ Q.P.U)
    {b v : ℝ} {Sh : Finset G} (hb : Q.P.B0 ≤ b) (hba : b ≤ Q.P.cap k)
    (hbH : Real.exp b ≤ β / beta Sh)
    (hhD : ∀ x, mu Sh x ≤ β / beta Sh * Real.exp (-b) * conv (conv f₀ θ) q x)
    (hpair : Real.exp b ≤ β * 𝔼 x, conv (conv f₀ θ) q x * mu Sh x)
    (hlogH : Real.log (β / beta Sh) ≤ 2 * b - v + Q.P.s0 * b / 100) (hv0 : 0 ≤ v)
    (hs : Q.P.s0 * b ≤ v) :
    P6Goal f₀ Γ ρ β Q.P.U Q.P.τ Q.K6 Q.K6' ∨
    (∃ (Y : G → ℝ) (m' : ℝ), IsDensity Y ∧ HasPointCost Y Γ ρ Q.P.U m' (idx + 1) ∧ m ≤ m' ∧
        m' ≤ Q.P.Cs * m ∧ Q.P.K * b ≤ Real.log (β * l2sq (conv (conv f₀ θ) Y))) ∨
    (∃ (θ' q' : G → ℝ) (m' : ℝ) (idx' : ℕ), IsDensity θ' ∧
        (∀ x, β * conv f₀ θ' x ≤ Real.exp (Q.P.cap (k + 1))) ∧ IsDensity q' ∧
        HasPointCost q' Γ ρ Q.P.U m' idx' ∧ m ≤ m' ∧ m' ≤ Q.P.Cs * m ∧ idx' ≤ idx + 1 ∧
        Q.P.s0 * b / 4 ≤ Real.log (β * l2sq (conv (conv f₀ θ') q'))) := by
  have hU := H.U_ge
  have hB1 := H.B0_gt
  have hb0 : 0 < b := by linarith
  have hs0 := H.capc.s0_pos
  have hm1 : 1 ≤ m := le_trans (one_le_pow₀ hU) hm2
  have hm0 : 0 ≤ m := by linarith
  have hmCs : m ≤ Q.P.Cs * m := le_mul_of_one_le_left hm0 H.capc.Cs_ge
  have hfd : IsDensity (conv f₀ θ) := hf₀.conv hθ
  obtain ⟨s, X, Y, mX, mY, hs1, hs2, hVs, hregs, hXd, hYd, hXc, hYc, hmX, hmY, hXY⟩ :=
    p6_case1_first H hodd hV hreg hβ hβ1 hfd hq hc hcap hm2 hidx hb hba (cap_le_U H.capc k) hbH hpair
      hlogH hv0 hs
  by_cases hvY : Q.P.K * b ≤ Real.log (β * l2sq (conv (conv f₀ θ) Y))
  · exact Or.inr (Or.inl ⟨Y, max m mY, hYd, l4_hasPointCost_mono hYc (le_max_right _ _),
      le_max_left _ _, max_le hmCs hmY, hvY⟩)
  · obtain ⟨_, hH, hD1, hh, _, hht, hhtcap, _⟩ := p6_shell_basic hβ hbH
    have hD : 0 < β / beta Sh * Real.exp (-b) := by linarith
    have hEY : 0 < β * l2sq (conv (conv f₀ θ) Y) := p6_energy_pos hβ hfd hYd
    have hEYlt : β * l2sq (conv (conv f₀ θ) Y) < Real.exp (Q.P.K * b) := by
      rw [not_le] at hvY; rwa [Real.log_lt_iff_lt_exp hEY] at hvY
    have hg0 : ∀ x, 0 ≤ conv (conv f₀ θ) Y x := conv_nonneg hfd.1 hYd.1
    have htb : ∀ x, β * conv (fun y => (β / beta Sh * Real.exp (-b))⁻¹ * mu Sh y) X x ≤ Real.exp b :=
      fun x => l4_mul_conv_le_exp hhtcap hXd x
    have hB4 : Real.log 2 ≤ Q.P.s0 * b / 4 := by
      have h1 := H.log4_le
      have h2 : Q.P.s0 * Q.P.B0 ≤ Q.P.s0 * b := mul_le_mul_of_nonneg_left hb hs0.le
      have h3 := p6_log_four
      have h4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hclip := p6_clip hβ hg0 htb hEYlt hXY hb0.le hs0.le hB4
    have hF : IsSubdensity
        (fun x => min (conv (conv f₀ θ) Y x) (Real.exp ((Q.P.K + 10) * b) / β)) :=
      ⟨fun x => le_min (hg0 x) (by positivity),
        le_trans (Finset.expect_le_expect fun x _ => min_le_left _ _) (hfd.conv hYd).2.le⟩
    have hFcap : ∀ x, β * min (conv (conv f₀ θ) Y x) (Real.exp ((Q.P.K + 10) * b) / β)
        ≤ Real.exp ((Q.P.K + 10) * b) := by
      intro x
      calc β * min (conv (conv f₀ θ) Y x) (Real.exp ((Q.P.K + 10) * b) / β)
          ≤ β * (Real.exp ((Q.P.K + 10) * b) / β) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le
        _ = Real.exp ((Q.P.K + 10) * b) := by field_simp
    obtain ⟨Γ', ρ', hV', hreg', hρ', hrank, hrad, hen⟩ :=
      p6_case1_aux H hodd hV hβ hβ1 hht hF hhtcap hFcap hs1 hs2 hVs hregs hXd hXc hmX hclip hb hba
        hm2 hmb
    rcases p6_cap_test (f₀ := f₀) hβ hV' hreg' hρ' (H.cap_floor (k + 1)) hrank hrad with hg | hfail
    · exact Or.inl hg
    · right; right
      have hμd : IsDensity (mu (bohr Γ' ρ')) := isDensity_mu (bohr_nonempty Γ' hV'.2.1.le)
      have hθ' : IsDensity (conv θ (mu (bohr Γ' ρ'))) := hθ.conv hμd
      have hcap' : ∀ x, β * conv f₀ (conv θ (mu (bohr Γ' ρ'))) x ≤ Real.exp (Q.P.cap (k + 1)) := by
        intro x; rw [p6_conv_conv]; exact hfail θ hθ x
      rcases hen with h1 | h2
      · refine ⟨_, q, m, idx, hθ', hcap', hq, hc, le_rfl, hmCs, Nat.le_succ _, ?_⟩
        rw [p6_conv_conv]
        refine p6_energy_after hβ hfd hq hμd hht.1 (fun x => ?_) h1
        rw [inv_mul_le_iff₀ hD]; exact hhD x
      · refine ⟨_, Y, max m mY, idx + 1, hθ', hcap', hYd,
          l4_hasPointCost_mono hYc (le_max_right _ _), le_max_left _ _, max_le hmCs hmY, le_rfl, ?_⟩
        rw [p6_conv_conv]
        exact p6_energy_after hβ hfd hYd hμd hF.1 (fun x => min_le_left _ _) h2

end LeanProofs.E142.RepeatedSmoothing
