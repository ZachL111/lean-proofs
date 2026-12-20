import LeanProofs.E142.RepeatedSmoothing.Prop6Case1a

/-!
# repeated-smoothing, Proposition 6, Section 5.1: the second sift and the call of Lemma 4

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 756-772.

`p6_case1_aux`: for subdensities `u₁` (cap `b`; `u₁ = h̃` in the text) and `u₂` (cap `(K+10)b`; `u₂ = F`), a
density `X` on the regular host `V_* = V(Γ, sρ)` with index `0` and cost `m_X ≤ CX1 · m a_k/b`, and the
pairing (23), `β 𝔼 (u₁*X) u₂ ≥ e^{s₀b/2}`: there is a regular `C` within the bounds of (18) for
`R = a_{k+1}` with `β‖Z*μ_C‖₂² ≥ e^{s₀b/4}` for `Z = u₁` or `Z = u₂`.

Every hypothesis of `Lemma_4` at `κ = s₀/(4(K+10))`, `η = 1/8`, `C₁ = K+10` is checked here:
the cap `(K+10)b ≤ C₁L`; the host is `V_*` (index `1`, for `Z = u₁` with `q₁ = Y₁`) or a regular dilate of
it (index `0`, for `Z = u₂` with `q₁ = X₁`), both of rank `d`; `ι ≤ 1 ≤ L/2`; the budget
`m₁ = max(m_{X₁}, m_{Y₁}, L²)` has `L² ≤ m₁ ≤ CA · m a_k/b ≤ L⁶`; `κ·cap = s₀b/4 ≤ s₀b/3 ≤ v₁`;
`v_high ≤ s₀B₀/3 ≤ v₁`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.CapReduction

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : P6Par}

theorem p6_omega_le_one {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 1 ≤ L) : omega d L ≤ 1 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold omega
  apply inv_le_one_of_one_le₀
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  nlinarith

/-- `CX1 ≥ 1`, `CA ≥ 1`, `CB ≥ 1`. -/
theorem P6Hyp.consts_ge (H : P6Hyp G Q) : 1 ≤ Q.CX1 ∧ 1 ≤ Q.CA ∧ 1 ≤ Q.CB := by
  have hs0 := H.capc.s0_pos
  have hζ := H.capc.ζ_pos
  have hK := H.capc.K_ge
  have h1 : 0 ≤ 100 / Q.P.s0 := by positivity
  have h2 : 0 ≤ 100 * (Q.P.K + 10) / Q.P.s0 := by positivity
  have h3 : 0 ≤ 100 / Q.P.ζ := by positivity
  have hX : 1 ≤ Q.CX1 := by unfold P6Par.CX1; linarith
  refine ⟨hX, ?_, by unfold P6Par.CB; linarith⟩
  unfold P6Par.CA
  nlinarith

theorem p6_case1_aux (H : P6Hyp G Q) (hodd : Odd (Fintype.card G)) {Γ : Finset (AddChar G ℂ)}
    {ρ β : ℝ} (hV : IsBohrPresentation Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {u₁ u₂ : G → ℝ} (hu₁ : IsSubdensity u₁) (hu₂ : IsSubdensity u₂) {b : ℝ}
    (hcap₁ : ∀ x, β * u₁ x ≤ Real.exp b) (hcap₂ : ∀ x, β * u₂ x ≤ Real.exp ((Q.P.K + 10) * b))
    {s : ℝ} (hs1 : omega Γ.card Q.P.U / 2 ≤ s) (hs2 : s ≤ omega Γ.card Q.P.U)
    (hVs : IsBohrPresentation Γ (s * ρ)) (hregs : IsRegular Γ (s * ρ))
    {X : G → ℝ} {m mX : ℝ} {k : ℕ} (hXd : IsDensity X) (hXc : HasPointCost X Γ (s * ρ) Q.P.U mX 0)
    (hmX : mX ≤ Q.CX1 * (m * Q.P.cap k / b))
    (hpair : Real.exp (Q.P.s0 * b / 2) ≤ β * 𝔼 x, conv u₁ X x * u₂ x)
    (hb : Q.P.B0 ≤ b) (hba : b ≤ Q.P.cap k) (hm2 : Q.P.U ^ 2 ≤ m)
    (hmb : m ≤ Q.Cm * Q.P.U ^ (2 + Q.P.τ)) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧ ρ' ≤ ρ ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + Q.K6 * (Q.P.cap (k + 1) * Q.P.U ^ (2 + 4 * Q.P.τ)) ∧
      Real.log (ρ / ρ') ≤ Q.K6' * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) ∧
      (Real.exp (Q.P.s0 * b / 4) ≤ β * l2sq (conv u₁ (mu (bohr Γ' ρ'))) ∨
       Real.exp (Q.P.s0 * b / 4) ≤ β * l2sq (conv u₂ (mu (bohr Γ' ρ')))) := by
  have hU := H.U_ge
  have hU0 := H.U_pos
  have hU2 := H.U_ge_two
  have hB1 := H.B0_gt
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hs0 := H.capc.s0_pos
  have hK := H.capc.K_ge
  have ha0 := cap_pos H.capc k
  have haU := cap_le_U H.capc k
  have hm1 : 1 ≤ m := le_trans (one_le_pow₀ hU) hm2
  have hm0 : 0 ≤ m := by linarith
  have hUm : Q.P.U ≤ m := le_trans (by nlinarith) hm2
  obtain ⟨hCX1, hCA1, _⟩ := H.consts_ge
  have hd : 0 < Γ.card := hV.1.card_pos
  have hρ := hV.2.1
  -- `r = m a/b`
  set r : ℝ := m * Q.P.cap k / b with hr
  have hr1 : m ≤ r := by
    rw [hr, le_div_iff₀ hb0]; exact mul_le_mul_of_nonneg_left hba hm0
  have hr0 : 0 ≤ r := by linarith
  have hrU : r ≤ m * Q.P.U := by
    rw [hr, div_le_iff₀ hb0]
    have h1 : m * Q.P.cap k ≤ m * Q.P.U := mul_le_mul_of_nonneg_left haU hm0
    have h2 : m * Q.P.U ≤ m * Q.P.U * b := le_mul_of_one_le_right (mul_nonneg hm0 hU0.le) hb1
    linarith
  -- the auxiliary budget
  have hmaux1 : 1 ≤ max m mX := le_trans hm1 (le_max_left _ _)
  have hmaux : max m mX ≤ Q.CX1 * r :=
    max_le (hr1.trans (le_mul_of_one_le_left hr0 hCX1)) hmX
  have hbm : b ≤ max m mX := le_trans (by linarith) (le_max_left m mX)
  have hε : 0 < Q.P.s0 * b / 100 := by positivity
  obtain ⟨s', X₁, Y₁, mX₁, mY₁, Δ, hs'1, hs'2, hV₁, hreg₁, hX₁d, hY₁d, hX₁c, hY₁c, _, _, hmX₁b,
      hmY₁b, hΔ, hXY⟩ :=
    p6_sift hodd hU hVs hregs hXd (l4_hasPointCost_mono hXc (le_max_right m mX)) hmaux1
      (by simpa using hU0.le : ((0 : ℕ) : ℝ) ≤ Q.P.U) hβ hβ1 hu₁ hu₂ hcap₁ hcap₂ hpair hε
  -- the budget `m₁`
  have hsb : 0 ≤ Q.P.s0 * b := by positivity
  have hKb : 0 ≤ (Q.P.K + 10) * b := by positivity
  have hbK : b ≤ (Q.P.K + 10) * b := le_mul_of_one_le_left hb0.le (by linarith)
  have hcX := hmX₁b ((Q.P.K + 10) * b) (by linarith) hKb
  have hcY := hmY₁b ((Q.P.K + 10) * b) (by linarith) hKb
  have e : max m mX / (Q.P.s0 * b / 100) * ((Q.P.K + 10) * b)
      = 100 * (Q.P.K + 10) / Q.P.s0 * max m mX := by field_simp
  have h8 := p6_log_eight_le
  have hKm : (Q.P.K + 10) * b ≤ (Q.P.K + 10) * max m mX :=
    mul_le_mul_of_nonneg_left hbm (by linarith)
  have hcoef : 0 ≤ 14 + Q.P.K + 100 * (Q.P.K + 10) / Q.P.s0 := by positivity
  have hbd : ∀ mm : ℝ, mm ≤ Real.log 8 + max m mX
      + (max m mX / (Q.P.s0 * b / 100) + 1) * ((Q.P.K + 10) * b) → mm ≤ Q.CA * r := by
    intro mm hmm
    have e' : (max m mX / (Q.P.s0 * b / 100) + 1) * ((Q.P.K + 10) * b)
        = 100 * (Q.P.K + 10) / Q.P.s0 * max m mX + (Q.P.K + 10) * b := by rw [add_mul, e]; ring
    rw [e'] at hmm
    have h1 : mm ≤ (14 + Q.P.K + 100 * (Q.P.K + 10) / Q.P.s0) * max m mX := by
      have e2 : (14 + Q.P.K + 100 * (Q.P.K + 10) / Q.P.s0) * max m mX
          = 4 * max m mX + (Q.P.K + 10) * max m mX + 100 * (Q.P.K + 10) / Q.P.s0 * max m mX := by
        ring
      rw [e2]; linarith
    have h2 : (14 + Q.P.K + 100 * (Q.P.K + 10) / Q.P.s0) * max m mX
        ≤ (14 + Q.P.K + 100 * (Q.P.K + 10) / Q.P.s0) * (Q.CX1 * r) :=
      mul_le_mul_of_nonneg_left hmaux hcoef
    unfold P6Par.CA
    linarith
  set m₁ : ℝ := max (max mX₁ mY₁) (Q.P.U ^ 2) with hm₁
  have hm₁r : m₁ ≤ Q.CA * r := by
    refine max_le (max_le (hbd _ hcX) (hbd _ hcY)) ?_
    exact hm2.trans (hr1.trans (le_mul_of_one_le_left hr0 hCA1))
  have hCA0 : 0 ≤ Q.CA := by linarith
  have hm₁6 : m₁ ≤ Q.P.U ^ 6 := by
    have h1 : Q.CA * r ≤ Q.CA * (Q.Cm * Q.P.U ^ (2 + Q.P.τ) * Q.P.U) :=
      mul_le_mul_of_nonneg_left (hrU.trans (mul_le_mul_of_nonneg_right hmb hU0.le)) hCA0
    linarith [H.sixA]
  -- Cauchy-Schwarz in (8)
  have hXY' : Real.exp (Q.P.s0 * b / 2 - Δ - Real.log 4)
      ≤ β * 𝔼 x, conv u₁ Y₁ x * conv u₂ X₁ x := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]; exact hXY
  obtain ⟨hE1, hE2, hcs⟩ := p6_pair_cs hβ hXY'
  have hB10 : Real.log 4 ≤ Q.P.s0 * b / 10 := by
    have := H.log4_le
    have : Q.P.s0 * Q.P.B0 ≤ Q.P.s0 * b := mul_le_mul_of_nonneg_left hb hs0.le
    linarith
  obtain ⟨hor, h78⟩ := second_sift (b := b) (s0 := Q.P.s0) (Δ := Δ)
    (v1 := Real.log (β * l2sq (conv u₁ Y₁))) (v2 := Real.log (β * l2sq (conv u₂ X₁)))
    hb0.le hs0.le (by linarith) hB10 p6_log_sixteen (by linarith [p6_log_sixteen])
  -- the hypotheses of Lemma 4 that do not depend on the side
  have hκa : Q.P.s0 / (4 * (Q.P.K + 10)) * ((Q.P.K + 10) * b) = Q.P.s0 * b / 4 := by
    field_simp
  have hcapL : (Q.P.K + 10) * b ≤ (Q.P.K + 10) * Q.P.U :=
    mul_le_mul_of_nonneg_left (hba.trans haU) (by linarith)
  have hvh : Q.vha ≤ Q.P.s0 * b / 3 := by
    have := H.vha_le
    have : Q.P.s0 * Q.P.B0 ≤ Q.P.s0 * b := mul_le_mul_of_nonneg_left hb hs0.le
    linarith
  -- the rank bound
  have hrankfin : Q.Ka * (m₁ * ((Q.P.K + 10) * b) ^ (1 + Q.P.τ) * Q.P.U ^ Q.P.τ)
      ≤ Q.K6 * (Q.P.cap (k + 1) * Q.P.U ^ (2 + 4 * Q.P.τ)) := by
    have hcd := aux_cost_CD H.capc hm0 hb0 (by linarith : 0 < Q.P.K + 10) one_pos
      (by linarith : b ≤ 1 * Q.P.U) hCA0 k hm₁r
    rw [Real.one_rpow, mul_one] at hcd
    have hpos : 0 ≤ Q.CA * (Q.P.K + 10) ^ (1 + Q.P.τ) :=
      mul_nonneg hCA0 (Real.rpow_nonneg (by linarith) _)
    have hfin := H.rank_final (mul_nonneg H.Ka_nonneg hpos) H.K6C hm0 hmb k
    have := mul_le_mul_of_nonneg_left hcd H.Ka_nonneg
    linarith
  -- the radius bound
  have hl := H.logU_ge
  have hl2 := H.log_two_d hd
  have hLL : 0 ≤ Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U) :=
    mul_nonneg (by linarith) (by linarith)
  have hdil := H.log_dilate hd hs1
  have hdil' := H.log_dilate hd hs'1
  have hs0' : 0 < s := lt_of_lt_of_le (by have := omega_pos hd hU0; positivity) hs1
  have hs'0 : 0 < s' := lt_of_lt_of_le (by have := omega_pos hd hU0; positivity) hs'1
  have hω1 := p6_omega_le_one hd hU
  have hsρ : s * ρ ≤ ρ := mul_le_of_le_one_left hρ.le (hs2.trans hω1)
  have hs'ρ : s' * (s * ρ) ≤ s * ρ :=
    mul_le_of_le_one_left (by positivity) (hs'2.trans hω1)
  have hK6' := mul_le_mul_of_nonneg_right H.K6'C hLL
  rcases hor with h1 | h2
  · -- `Z = u₁`, `q₁ = Y₁` on `V_*` with index `1`
    obtain ⟨Γ', ρ', hV', hreg', hρ', hen, hrank, hrad⟩ :=
      H.l4a β ((Q.P.K + 10) * b) u₁ hβ hβ1 hu₁
        (fun x => (hcap₁ x).trans (Real.exp_le_exp.2 hbK)) hcapL Γ (s * ρ) hVs hregs
        Y₁ m₁ (0 + 1) hY₁d
        (l4_hasPointCost_mono hY₁c ((le_max_right _ _).trans (le_max_left _ _)))
        (by push_cast; linarith) (le_max_right _ _) hm₁6 (by rw [hκa]; linarith) (by linarith)
    have hρ'0 := hV'.2.1
    refine ⟨Γ', ρ', hV', hreg', hρ'.trans hsρ, hrank.trans (by linarith), ?_, Or.inl ?_⟩
    · have e : Real.log (ρ / ρ') = Real.log (s * ρ / ρ') - Real.log s := by
        rw [Real.log_div hρ.ne' hρ'0.ne', Real.log_div (by positivity) hρ'0.ne',
          Real.log_mul hs0'.ne' hρ.ne']
        ring
      rw [e]
      linarith
    · exact (Real.exp_le_exp.2 (h78 _ h1)).trans hen
  · -- `Z = u₂`, `q₁ = X₁` on a regular dilate of `V_*` with index `0`
    obtain ⟨Γ', ρ', hV', hreg', hρ', hen, hrank, hrad⟩ :=
      H.l4a β ((Q.P.K + 10) * b) u₂ hβ hβ1 hu₂ hcap₂ hcapL Γ (s' * (s * ρ)) hV₁ hreg₁
        X₁ m₁ 0 hX₁d
        (l4_hasPointCost_mono hX₁c ((le_max_left _ _).trans (le_max_left _ _)))
        (by push_cast; linarith) (le_max_right _ _) hm₁6 (by rw [hκa]; linarith) (by linarith)
    have hρ'0 := hV'.2.1
    refine ⟨Γ', ρ', hV', hreg', hρ'.trans (hs'ρ.trans hsρ), hrank.trans (by linarith), ?_,
      Or.inr ?_⟩
    · have e : Real.log (ρ / ρ') = Real.log (s' * (s * ρ) / ρ') - Real.log s' - Real.log s := by
        rw [Real.log_div hρ.ne' hρ'0.ne', Real.log_div (by positivity) hρ'0.ne',
          Real.log_mul hs'0.ne' (by positivity), Real.log_mul hs0'.ne' hρ.ne']
        ring
      rw [e]
      linarith
    · exact (Real.exp_le_exp.2 (h78 _ h2)).trans hen

end LeanProofs.E142.RepeatedSmoothing
