import LeanProofs.Common.IncrCase1a

/-!
# Theorem 2.6 of `replica-permutation` and `coupled-skipping`, Case 1 (`s ≥ s₀`)

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 758-767.

`inc_case1`: at an ordinary state with a shell of height `ℓ = b` and `v ≥ s₀ℓ`, one of three things holds:
the conclusion of the theorem (a successful cap test); `v_Y ≥ Kℓ` (move to `(f, Y, max(m, m_Y))` at the same
cap); or, after a failed test, an ordinary state at the next cap with energy at least `s₀ℓ/4` and budget
`m` or `max(m, m_Y)`. The proof is that of `p6_case1` of repeated-smoothing with `f₀` a subdensity (no
positivity of an energy is taken from `f₀` being a density).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IncrRS

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : IPar}

theorem inc_case1 (H : IHyp G Q) (hodd : Odd (Fintype.card G)) {f₀ : G → ℝ}
    {Γ : Finset (AddChar G ℂ)} {ρ β v0 m0 : ℝ} (hf₀ : IsSubdensity f₀) (hV : IsBohrPresentation Γ ρ)
    (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {k : ℕ} {m : ℝ} {idx : ℕ} {θ q : G → ℝ} (hθ : IsDensity θ) (hq : IsDensity q)
    (hc : HasPointCost q Γ ρ Q.P.U m idx) (hcap : ∀ x, β * conv f₀ θ x ≤ Real.exp (Q.P.cap k))
    (hUm : Q.P.U ≤ m) (hmb : m ≤ Q.Cm * (m0 * Q.P.U ^ Q.P.τ))
    (hmb6 : m ≤ Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ)) (hidx : (idx : ℝ) ≤ Q.P.U)
    {b v : ℝ} {Sh : Finset G} (hb : Q.P.B0 ≤ b) (hba : b ≤ Q.P.cap k)
    (hbH : Real.exp b ≤ β / beta Sh)
    (hhD : ∀ x, mu Sh x ≤ β / beta Sh * Real.exp (-b) * conv (conv f₀ θ) q x)
    (hpair : Real.exp b ≤ β * 𝔼 x, conv (conv f₀ θ) q x * mu Sh x)
    (hlogH : Real.log (β / beta Sh) ≤ 2 * b - v + Q.P.s0 * b / 100) (hv0 : 0 ≤ v)
    (hs : Q.P.s0 * b ≤ v) (hv0p : 0 < v0) (hm0p : 0 < m0) (hφ : Q.P.φ ^ Q.P.J * v0 ≤ v)
    (hvb : v ≤ 2 * b) (hvcap : v ≤ Q.P.cap k) :
    IncGoal f₀ Γ ρ β Q.P.U Q.P.τ Q.P.vstar (Q.P.φ ^ Q.P.J / 2) v0 m0 Q.K6 Q.K6' ∨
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
  have hm1 : 1 ≤ m := le_trans hU hUm
  have hm0 : 0 ≤ m := by linarith
  have hmCs : m ≤ Q.P.Cs * m := le_mul_of_one_le_left hm0 H.capc.Cs_ge
  have hfd : IsSubdensity (conv f₀ θ) := hf₀.conv hθ
  obtain ⟨s, X, Y, mX, mY, hs1, hs2, hVs, hregs, hXd, hYd, hXc, hYc, hmX, hmY, hXY⟩ :=
    inc_case1_first H hodd hV hreg hβ hβ1 hfd hq hc hcap hUm hidx hb hba (cap_le_U H.capc k) hbH hpair
      hlogH hv0 hs
  by_cases hvY : Q.P.K * b ≤ Real.log (β * l2sq (conv (conv f₀ θ) Y))
  · exact Or.inr (Or.inl ⟨Y, max m mY, hYd, l4_hasPointCost_mono hYc (le_max_right _ _),
      le_max_left _ _, max_le hmCs hmY, hvY⟩)
  · obtain ⟨_, hH, hD1, hh, _, hht, hhtcap, _⟩ := p6_shell_basic hβ hbH
    have hD : 0 < β / beta Sh * Real.exp (-b) := by linarith
    have hEYlt : β * l2sq (conv (conv f₀ θ) Y) < Real.exp (Q.P.K * b) := by
      rw [not_le] at hvY
      by_cases hEY : 0 < β * l2sq (conv (conv f₀ θ) Y)
      · rwa [Real.log_lt_iff_lt_exp hEY] at hvY
      · exact lt_of_le_of_lt (not_lt.1 hEY) (Real.exp_pos _)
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
        le_trans (Finset.expect_le_expect fun x _ => min_le_left _ _) (hfd.conv hYd).2⟩
    have hFcap : ∀ x, β * min (conv (conv f₀ θ) Y x) (Real.exp ((Q.P.K + 10) * b) / β)
        ≤ Real.exp ((Q.P.K + 10) * b) := by
      intro x
      calc β * min (conv (conv f₀ θ) Y x) (Real.exp ((Q.P.K + 10) * b) / β)
          ≤ β * (Real.exp ((Q.P.K + 10) * b) / β) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le
        _ = Real.exp ((Q.P.K + 10) * b) := by field_simp
    obtain ⟨Γ', ρ', hV', hreg', hρ', hrank, hrad, hen⟩ :=
      inc_case1_aux H hodd hV hβ hβ1 hht hF hhtcap hFcap hs1 hs2 hVs hregs hXd hXc hmX hclip hb hba
        hUm hmb hmb6 hv0p hm0p hφ hvb
    have hcc : Q.P.φ ^ Q.P.J / 2 * v0 ≤ Q.P.cap k := by
      have : 0 ≤ Q.P.φ ^ Q.P.J * v0 := mul_nonneg H.φJ_pos.le hv0p.le
      linarith
    rcases inc_cap_test (f₀ := f₀) hβ hV' hreg' hρ' (cap_ge Q.P (k + 1)) (H.cc_le hcc) hrank hrad
      with hg | hfail
    · exact Or.inl hg
    · right; right
      have hμd : IsDensity (mu (bohr (Γ ∪ Γ') ρ')) := isDensity_mu (bohr_nonempty _ hV'.2.1.le)
      have hθ' : IsDensity (conv θ (mu (bohr (Γ ∪ Γ') ρ'))) := hθ.conv hμd
      have hcap' : ∀ x, β * conv f₀ (conv θ (mu (bohr (Γ ∪ Γ') ρ'))) x ≤ Real.exp (Q.P.cap (k + 1)) := by
        intro x; rw [p6_conv_conv]; exact hfail θ hθ x
      rcases hen with h1 | h2
      · refine ⟨_, q, m, idx, hθ', hcap', hq, hc, le_rfl, hmCs, Nat.le_succ _, ?_⟩
        rw [p6_conv_conv]
        refine energy_after hβ hμd hht.1 (fun x => ?_) h1
        rw [inv_mul_le_iff₀ hD]; exact hhD x
      · refine ⟨_, Y, max m mY, idx + 1, hθ', hcap', hYd,
          l4_hasPointCost_mono hYc (le_max_right _ _), le_max_left _ _, max_le hmCs hmY, le_rfl, ?_⟩
        rw [p6_conv_conv]
        exact energy_after hβ hμd hF.1 (fun x => min_le_left _ _) h2

end LeanProofs.Incr
