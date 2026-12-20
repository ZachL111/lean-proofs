import LeanProofs.E142.RepeatedSmoothing.Prop6Hyp

/-!
# repeated-smoothing, Proposition 6: the bounded branch (node P6b)

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 715-720: "If the condition of
Lemma 5 holds, its `C` satisfies (21) because `a ≥ v_min`. On a failed cap test take `f' = f*μ_C`, `q' = q`.
The drop in `v` is at most `2|log(1-2η₀)|`."

`p6_branchA`: at an ordinary state (`f = f₀*θ`, cap `a_k`, `q` on the original host with budget `m`), if
the hypothesis of Lemma 5 holds then either (18) holds with `R = a_{k+1}`, or `θ' = θ*μ_C` gives the cap
`a_{k+1}` and the energy has dropped by at most `δ0`. Every hypothesis of `Lemma_5` is checked here:
`f` a density, `0 < a_k ≤ L`, `1 ≤ m ≤ L⁶`, `ι ≤ L`, `β‖f*q‖₂² ≥ 1`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.CapReduction

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : P6Par}

/-- `‖g‖₂² ≥ 1` for a density. -/
theorem p6_one_le_l2sq {g : G → ℝ} (hg : IsDensity g) : 1 ≤ l2sq g := by
  have h := l4_expect_mul_sq_le g (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [hg.2, l2sq_const] at h
  linarith

/-- The energy of an ordinary state is positive. -/
theorem p6_energy_pos {β : ℝ} (hβ : 0 < β) {f q : G → ℝ} (hf : IsDensity f) (hq : IsDensity q) :
    0 < β * l2sq (conv f q) :=
  mul_pos hβ (lt_of_lt_of_le one_pos (p6_one_le_l2sq (hf.conv hq)))

/-- `f₀ * (θ * μ) = (f₀ * θ) * μ` as functions. -/
theorem p6_conv_conv (f₀ θ μ : G → ℝ) : conv f₀ (conv θ μ) = conv (conv f₀ θ) μ :=
  funext fun x => (conv_assoc f₀ θ μ x).symm

/-- `U ≥ 11`, from `log U ≥ 10`. -/
theorem P6Hyp.U_ge_two (H : P6Hyp G Q) : 2 ≤ Q.P.U := by
  have h1 := H.logU_ge
  have h2 := Real.log_le_sub_one_of_pos H.U_pos
  linarith

theorem p6_branchA (H : P6Hyp G Q) {f₀ : G → ℝ} {Γ : Finset (AddChar G ℂ)} {ρ β : ℝ}
    (hf₀ : IsDensity f₀) (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {k : ℕ} {m : ℝ} {idx : ℕ} {θ q : G → ℝ} (hθ : IsDensity θ) (hq : IsDensity q)
    (hc : HasPointCost q Γ ρ Q.P.U m idx) (hcap : ∀ x, β * conv f₀ θ x ≤ Real.exp (Q.P.cap k))
    (hv : 0 < Real.log (β * l2sq (conv (conv f₀ θ) q))) (hm2 : Q.P.U ^ 2 ≤ m)
    (hmb : m ≤ Q.Cm * Q.P.U ^ (2 + Q.P.τ)) (hidx : (idx : ℝ) ≤ Q.P.U)
    (hA : (𝔼 x, conv (conv f₀ θ) q x * (β * conv (conv f₀ θ) q x) *
          (if Real.exp Q.P.B0 ≤ β * conv (conv f₀ θ) q x then (1 : ℝ) else 0))
        < Q.η₀ * (β * l2sq (conv (conv f₀ θ) q))) :
    P6Goal f₀ Γ ρ β Q.P.U Q.P.τ Q.K6 Q.K6' ∨
      ∃ θ' : G → ℝ, IsDensity θ' ∧ (∀ x, β * conv f₀ θ' x ≤ Real.exp (Q.P.cap (k + 1))) ∧
        Real.log (β * l2sq (conv (conv f₀ θ) q)) - Q.P.δ0
          ≤ Real.log (β * l2sq (conv (conv f₀ θ') q)) := by
  have hU := H.U_ge
  have hU0 := H.U_pos
  have hfd : IsDensity (conv f₀ θ) := hf₀.conv hθ
  have hE : 0 < β * l2sq (conv (conv f₀ θ) q) := p6_energy_pos hβ hfd hq
  have hQ : 1 ≤ β * l2sq (conv (conv f₀ θ) q) := by
    by_contra h
    rw [not_le] at h
    have := Real.log_nonpos hE.le h.le
    linarith
  have hm1 : 1 ≤ m := le_trans (one_le_pow₀ hU) hm2
  have hm0 : 0 ≤ m := by linarith
  have hm6 : m ≤ Q.P.U ^ 6 := hmb.trans H.six
  obtain ⟨Γ', ρ', hV', hreg', hrank, hρlo, hρhi, hen⟩ :=
    H.l5 β (Q.P.cap k) (conv f₀ θ) hβ hβ1 hfd hcap (cap_pos H.capc k) (cap_le_U H.capc k) Γ ρ hV hreg
      q m idx hq hc hm1 hidx hm6 hQ hA
  -- the rank bound of (18)
  have hvs := H.capc.vstar_pos
  have hK0 : 0 ≤ Q.K5 * (1 + 4 / Q.P.vstar) := mul_nonneg H.K5_nonneg (by positivity)
  have hrank' : (Γ'.card : ℝ)
      ≤ (Γ.card : ℝ) + Q.K6 * (Q.P.cap (k + 1) * Q.P.U ^ (2 + 4 * Q.P.τ)) := by
    have h1 := aux_cost_A H.capc hm0 k
    have h2 := H.rank_final hK0 H.K6A hm0 hmb k
    have h3 : Q.K5 * (m * (1 + Q.P.cap k))
        ≤ Q.K5 * ((1 + 4 / Q.P.vstar) * (m * Q.P.cap k * Q.P.U ^ (2 * Q.P.τ))) :=
      mul_le_mul_of_nonneg_left h1 H.K5_nonneg
    linarith
  -- the radius bound of (18)
  have hd : 0 < Γ.card := hV.1.card_pos
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hd
  have hx : 0 < 2 * (Γ.card : ℝ) * Q.P.U := by positivity
  have hρ' := hV'.2.1
  have hρ := hV.2.1
  have hpw : 0 < (2 * (Γ.card : ℝ) * Q.P.U) ^ Q.K5' := Real.rpow_pos_of_pos hx _
  have hl := H.logU_ge
  have hl2 := H.log_two_d hd
  have hrad : Real.log (ρ / ρ')
      ≤ Q.K6' * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) := by
    have h1 : ρ / ρ' ≤ (2 * (Γ.card : ℝ) * Q.P.U) ^ Q.K5' := by
      rw [div_le_iff₀ hρ']
      rw [div_le_iff₀ hpw] at hρlo
      linarith
    have h2 := Real.log_le_log (div_pos hρ hρ') h1
    rw [Real.log_rpow hx] at h2
    have hB : 0 ≤ Real.log (2 * (Γ.card : ℝ) * Q.P.U) := by linarith
    have hK6' : 0 ≤ Q.K6' := le_trans H.K5'_nonneg H.K6'A
    have h3 : Q.K5' * Real.log (2 * (Γ.card : ℝ) * Q.P.U)
        ≤ Q.K6' * Real.log (2 * (Γ.card : ℝ) * Q.P.U) := mul_le_mul_of_nonneg_right H.K6'A hB
    have h4 : Q.K6' * Real.log (2 * (Γ.card : ℝ) * Q.P.U)
        ≤ Q.K6' * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) := by
      apply mul_le_mul_of_nonneg_left _ hK6'
      nlinarith
    linarith
  rcases p6_cap_test (f₀ := f₀) hβ hV' hreg' hρhi (H.cap_floor (k + 1)) hrank' hrad with hg | hfail
  · exact Or.inl hg
  · right
    refine ⟨conv θ (mu (bohr Γ' ρ')), hθ.conv (isDensity_mu (bohr_nonempty Γ' hρ'.le)), ?_, ?_⟩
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

end LeanProofs.E142.RepeatedSmoothing
