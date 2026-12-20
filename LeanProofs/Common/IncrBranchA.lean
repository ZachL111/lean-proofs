import LeanProofs.Common.IncrHyp

/-!
# Theorem 2.6 of `replica-permutation` and `coupled-skipping`: the bounded branch

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, line 754: "From an ordinary state at cap
`a = a_k`, if `𝔼[g(βg)1_{βg ≥ e^{B₀}}] < η₀e^v`, then `e^v ≤ e^{B₀}/(1-η₀)` ... Lemma 2.5 then produces a
regular `C` using `Γ` plus `O(m(1+a))` new axes, meeting (sec2-aux-cost) ... If the cap test fails, we set
`f' = f*μ_C` and `q' = q`; `v` drops by at most `2|log(1-2η₀)|`."

`inc_branchA`: either the conclusion of the theorem holds with `R = a_{k+1}`, or `θ' = θ*μ_C` gives the cap
`a_{k+1}`, the energy has dropped by at most `δ0`, and `v ≤ vA`. Every hypothesis of `Lemma_2_5` is checked
here: `f` a subdensity, `0 < a_k ≤ U`, `1 ≤ m ≤ U⁶`, `j ≤ U`, `β‖f*q‖₂² ≥ 1`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IncrRS

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : IPar}

theorem energy_pos_of_log_pos {x : ℝ} (hx : 0 ≤ x) (h : 0 < Real.log x) : 0 < x := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero] at h; exact absurd h (lt_irrefl _)
  · exact h0

theorem inc_branchA (H : IHyp G Q) {f₀ : G → ℝ} {Γ : Finset (AddChar G ℂ)} {ρ β v0 m0 : ℝ}
    (hf₀ : IsSubdensity f₀) (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hv0 : Q.P.vstar ≤ v0) (hm0U : Q.P.U ≤ m0) (hm03 : m0 ≤ Q.P.U ^ 3)
    {k : ℕ} {m : ℝ} {idx : ℕ} {θ q : G → ℝ} (hθ : IsDensity θ) (hq : IsDensity q)
    (hc : HasPointCost q Γ ρ Q.P.U m idx) (hcap : ∀ x, β * conv f₀ θ x ≤ Real.exp (Q.P.cap k))
    (hI : OrdInv Q.P v0 m0 k (Real.log (β * l2sq (conv (conv f₀ θ) q))) m)
    (hidx : (idx : ℝ) ≤ Q.P.U)
    (hA : (𝔼 x, conv (conv f₀ θ) q x * (β * conv (conv f₀ θ) q x) *
          (if Real.exp Q.P.B0 ≤ β * conv (conv f₀ θ) q x then (1 : ℝ) else 0))
        < Q.η₀ * (β * l2sq (conv (conv f₀ θ) q))) :
    IncGoal f₀ Γ ρ β Q.P.U Q.P.τ Q.P.vstar (Q.P.φ ^ Q.P.J / 2) v0 m0 Q.K6 Q.K6' ∨
      ∃ θ' : G → ℝ, IsDensity θ' ∧ (∀ x, β * conv f₀ θ' x ≤ Real.exp (Q.P.cap (k + 1))) ∧
        Real.log (β * l2sq (conv (conv f₀ θ) q)) - Q.P.δ0
          ≤ Real.log (β * l2sq (conv (conv f₀ θ') q)) ∧
        Real.log (β * l2sq (conv (conv f₀ θ) q)) ≤ Q.P.vA := by
  obtain ⟨hvpos, hvcap, hUm, hmb, hmb6, hφ⟩ := H.ord_facts hv0 hm0U hm03 hI
  have hU := H.U_ge
  have hU0 := H.U_pos
  have hvs := H.capc.vstar_pos
  have hv0pos : 0 < v0 := lt_of_lt_of_le hvs hv0
  have hm0pos : 0 < m0 := lt_of_lt_of_le hU0 hm0U
  have hφJ := H.φJ_pos
  have hfs : IsSubdensity (conv f₀ θ) := hf₀.conv hθ
  have hE : 0 < β * l2sq (conv (conv f₀ θ) q) :=
    energy_pos_of_log_pos (mul_nonneg hβ.le (l2sq_nonneg _)) hvpos
  have hQ : 1 ≤ β * l2sq (conv (conv f₀ θ) q) := by
    by_contra h
    rw [not_le] at h
    have := Real.log_nonpos hE.le h.le
    linarith
  have hvA : Real.log (β * l2sq (conv (conv f₀ θ) q)) ≤ Q.P.vA := by
    rw [H.vA_eq]
    exact bdd_energy_le hβ.le (hfs.conv hq) (by linarith [H.η₀_lt]) hE hA
  have hm1 : 1 ≤ m := hU.trans hUm
  have hm0 : 0 ≤ m := by linarith
  have hm6 : m ≤ Q.P.U ^ 6 := hmb6.trans H.six
  obtain ⟨Γ₁, ρ', hV', hreg', hrank, hρlo, hρhi, hen⟩ :=
    H.l5 β (Q.P.cap k) (conv f₀ θ) hfs hcap hβ hβ1 (cap_pos H.capc k) (cap_le_U H.capc k) Γ ρ hV
      hreg q m idx hq hc hidx hm1 hm6 hQ hA
  -- the rank bound
  have hdone : CInv Q.P v0 m0 (.done k (Real.log (β * l2sq (conv (conv f₀ θ) q))) m 0 .A) :=
    CStep.inv H.capc hv0pos hm0pos
      (s := .ord k (Real.log (β * l2sq (conv (conv f₀ θ) q))) m idx) hI (CStep.A_succ k _ m idx hvA)
  have h1 := LeanProofs.IncrRP.aux_cost_A H.capc hv0pos hm0 hdone
  have hvA0 : 0 ≤ Q.P.vA / Q.P.φ ^ Q.P.J := div_nonneg (by linarith) hφJ.le
  have hKA0 : 0 ≤ Q.K5 * ((1 + 4 / Q.P.vstar) * (1 + Q.P.vA / Q.P.φ ^ Q.P.J)) :=
    mul_nonneg H.K5_nonneg (mul_nonneg (by positivity) (by linarith))
  have h2 := H.rank_final hv0pos hm0pos hKA0 H.K6A hm0 hmb k
  have hrank' : (Γ₁.card : ℝ)
      ≤ Q.K6 * (Q.P.cap (k + 1) * m0 * Q.P.U ^ (3 * Q.P.τ) / (1 + v0)) := by
    have h3 := mul_le_mul_of_nonneg_left h1 H.K5_nonneg
    have e : Q.K5 * ((1 + 4 / Q.P.vstar) * (1 + Q.P.vA / Q.P.φ ^ Q.P.J)
          * (m * Q.P.cap k * Q.P.U ^ Q.P.τ / (1 + v0)))
        = Q.K5 * ((1 + 4 / Q.P.vstar) * (1 + Q.P.vA / Q.P.φ ^ Q.P.J))
          * (m * Q.P.cap k * Q.P.U ^ Q.P.τ / (1 + v0)) := by ring
    linarith
  -- the radius bound
  have hd : 0 < Γ.card := hV.1.card_pos
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hd
  have hx : 0 < 2 * (Γ.card : ℝ) * Q.P.U := by positivity
  have hρ' := hV'.2.1
  have hρ := hV.2.1
  have hpw : 0 < (2 * (Γ.card : ℝ) * Q.P.U) ^ Q.K5 := Real.rpow_pos_of_pos hx _
  have hl := H.logU_ge
  have hl2 := H.log_two_d hd
  have hrad : Real.log (ρ / ρ')
      ≤ Q.K6' * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) := by
    have h1 : ρ / ρ' ≤ (2 * (Γ.card : ℝ) * Q.P.U) ^ Q.K5 := by
      rw [div_le_iff₀ hρ']
      rw [div_le_iff₀ hpw] at hρlo
      linarith
    have h2 := Real.log_le_log (div_pos hρ hρ') h1
    rw [Real.log_rpow hx] at h2
    have hB : 0 ≤ Real.log (2 * (Γ.card : ℝ) * Q.P.U) := by linarith
    have hK6' : 0 ≤ Q.K6' := le_trans H.K5_nonneg H.K6'A
    have h3 : Q.K5 * Real.log (2 * (Γ.card : ℝ) * Q.P.U)
        ≤ Q.K6' * Real.log (2 * (Γ.card : ℝ) * Q.P.U) := mul_le_mul_of_nonneg_right H.K6'A hB
    have h4 : Q.K6' * Real.log (2 * (Γ.card : ℝ) * Q.P.U)
        ≤ Q.K6' * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) := by
      apply mul_le_mul_of_nonneg_left _ hK6'
      nlinarith
    linarith
  have hcc : Q.P.φ ^ Q.P.J / 2 * v0 ≤ Q.P.cap k := by
    have : 0 ≤ Q.P.φ ^ Q.P.J * v0 := mul_nonneg hφJ.le hv0pos.le
    linarith
  rcases inc_cap_test (f₀ := f₀) hβ hV' hreg' hρhi (cap_ge Q.P (k + 1)) (H.cc_le hcc) hrank' hrad
    with hg | hfail
  · exact Or.inl hg
  · right
    refine ⟨conv θ (mu (bohr (Γ ∪ Γ₁) ρ')),
      hθ.conv (isDensity_mu (bohr_nonempty _ hρ'.le)), ?_, ?_, hvA⟩
    · intro x
      rw [p6_conv_conv]
      exact hfail θ hθ x
    · rw [p6_conv_conv]
      have h4 : (1 - 2 * Q.η₀) ^ 2 = Real.exp (-Q.P.δ0) := by
        rw [H.η₀_eq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h4] at hen
      have h5 := Real.log_le_log (by positivity) hen
      rw [Real.log_mul (Real.exp_pos _).ne' hE.ne', Real.log_exp] at h5
      linarith

end LeanProofs.Incr
