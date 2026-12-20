import LeanProofs.Common.IncrBranchA

/-!
# Theorem 2.6 of `replica-permutation` and `coupled-skipping`, Case 1: the two sifts and the call of Lemma 2.4

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 758-767.

* `inc_case1_first`: Lemma 2.3 on `(f, h)` with `u = log H`, `p = ⌈100m/(s₀ℓ)⌉` (line 759-762).
* `inc_case1_aux`: the second sift on `(U₁, F)` with input `X` on `V_*`, Cauchy-Schwarz, and the final
  assertion of Lemma 2.4 on `(Z, q₁)` with cap `(K+10)ℓ`, `κ = s₀/(4(K+10))`, `C₁ = K+10`, `η = 1/8`
  (lines 765-767); the candidate uses the axes `Γ` plus at most `K6 · a_{k+1} m₀ U^{3τ}/(1+v₀)` characters.

The text is that of Section 5.1 of repeated-smoothing with `U` for `L`, budgets enlarged to `U` (not `L²`),
and the rank `O(m₁U^τ)` of the final assertion of Lemma 2.4; the proofs below are the repeated-smoothing
proofs (`Prop6Case1a.lean`, `Prop6Case1b.lean`) with those changes.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IncrRS

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : IPar}

/-- **The first sift of Case 1** (lines 759-762): `m_X ≤ C m a/ℓ`, `m_Y ≤ C_{s₀} m`,
`β 𝔼 (f*Y)((h/D)*X) ≥ e^{3s₀ℓ/4}`. -/
theorem inc_case1_first (H : IHyp G Q) (hodd : Odd (Fintype.card G)) {Γ : Finset (AddChar G ℂ)}
    {ρ β : ℝ} (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {f q : G → ℝ} {m : ℝ} {idx : ℕ} (hf : IsSubdensity f) (hq : IsDensity q)
    (hc : HasPointCost q Γ ρ Q.P.U m idx) {a b v : ℝ} (hfa : ∀ x, β * f x ≤ Real.exp a)
    (hUm : Q.P.U ≤ m) (hidx : (idx : ℝ) ≤ Q.P.U) {Sh : Finset G} (hb : Q.P.B0 ≤ b) (hba : b ≤ a)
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
  have hm1 : 1 ≤ m := le_trans hU hUm
  have hbm : b ≤ m := by linarith
  obtain ⟨_, hH, hD1, hh, hhcap, _, _, hlogD⟩ := p6_shell_basic hβ hbH
  have hD : 0 < β / beta Sh * Real.exp (-b) := by linarith
  have hε : 0 < Q.P.s0 * b / 100 := by positivity
  obtain ⟨s, X, Y, mX, mY, Δ, hs1, hs2, hVs, hregs, hXd, hYd, hXc, hYc, _, _, hmXb, hmYb, hΔ, hXY⟩ :=
    p6_sift hodd hU hV hreg hq hc hm1 hidx hβ hβ1 hf hh.isSubdensity hfa hhcap hpair hε
  refine ⟨s, X, Y, mX, mY, hs1, hs2, hVs, hregs, hXd, hYd, hXc, hYc, ?_, ?_, ?_⟩
  · -- `m_X ≪ ma/b`
    have h1 := hmXb a (by linarith) (by linarith)
    have hr1 : m ≤ m * a / b := by rw [le_div_iff₀ hb0]; nlinarith
    have hr2 : a ≤ m * a / b := by rw [le_div_iff₀ hb0]; nlinarith
    have e : m / (Q.P.s0 * b / 100) * a = 100 / Q.P.s0 * (m * a / b) := by field_simp
    have h8 := p6_log_eight_le
    unfold IPar.CX1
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

theorem inc_case1_aux (H : IHyp G Q) (hodd : Odd (Fintype.card G)) {Γ : Finset (AddChar G ℂ)}
    {ρ β v0 m0 v : ℝ} (hV : IsBohrPresentation Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {u₁ u₂ : G → ℝ} (hu₁ : IsSubdensity u₁) (hu₂ : IsSubdensity u₂) {b : ℝ}
    (hcap₁ : ∀ x, β * u₁ x ≤ Real.exp b) (hcap₂ : ∀ x, β * u₂ x ≤ Real.exp ((Q.P.K + 10) * b))
    {s : ℝ} (hs1 : omega Γ.card Q.P.U / 2 ≤ s) (hs2 : s ≤ omega Γ.card Q.P.U)
    (hVs : IsBohrPresentation Γ (s * ρ)) (hregs : IsRegular Γ (s * ρ))
    {X : G → ℝ} {m mX : ℝ} {k : ℕ} (hXd : IsDensity X) (hXc : HasPointCost X Γ (s * ρ) Q.P.U mX 0)
    (hmX : mX ≤ Q.CX1 * (m * Q.P.cap k / b))
    (hpair : Real.exp (Q.P.s0 * b / 2) ≤ β * 𝔼 x, conv u₁ X x * u₂ x)
    (hb : Q.P.B0 ≤ b) (hba : b ≤ Q.P.cap k) (hUm : Q.P.U ≤ m)
    (hmb : m ≤ Q.Cm * (m0 * Q.P.U ^ Q.P.τ)) (hmb6 : m ≤ Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ))
    (hv0p : 0 < v0) (hm0p : 0 < m0) (hφ : Q.P.φ ^ Q.P.J * v0 ≤ v) (hvb : v ≤ 2 * b) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation (Γ ∪ Γ') ρ' ∧
      IsRegular (Γ ∪ Γ') ρ' ∧ ρ' ≤ ρ ∧
      (Γ'.card : ℝ) ≤ Q.K6 * (Q.P.cap (k + 1) * m0 * Q.P.U ^ (3 * Q.P.τ) / (1 + v0)) ∧
      Real.log (ρ / ρ') ≤ Q.K6' * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) ∧
      (Real.exp (Q.P.s0 * b / 4) ≤ β * l2sq (conv u₁ (mu (bohr (Γ ∪ Γ') ρ'))) ∨
       Real.exp (Q.P.s0 * b / 4) ≤ β * l2sq (conv u₂ (mu (bohr (Γ ∪ Γ') ρ')))) := by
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
  have hm1 : 1 ≤ m := le_trans hU hUm
  have hm0 : 0 ≤ m := by linarith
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
    unfold IPar.CA
    linarith
  set m₁ : ℝ := max (max mX₁ mY₁) Q.P.U with hm₁
  have hm₁1 : 1 ≤ m₁ := hU.trans (le_max_right _ _)
  have hm₁r : m₁ ≤ Q.CA * r := by
    refine max_le (max_le (hbd _ hcX) (hbd _ hcY)) ?_
    exact hUm.trans (hr1.trans (le_mul_of_one_le_left hr0 hCA1))
  have hCA0 : 0 ≤ Q.CA := by linarith
  have hm₁6 : m₁ ≤ Q.P.U ^ 6 := by
    have h1 : Q.CA * r ≤ Q.CA * (Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ) * Q.P.U) :=
      mul_le_mul_of_nonneg_left (hrU.trans (mul_le_mul_of_nonneg_right hmb6 hU0.le)) hCA0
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
  have hφJ := H.φJ_pos
  have hrankfin : Q.Ka * (m₁ * Q.P.U ^ Q.P.τ)
      ≤ Q.K6 * (Q.P.cap (k + 1) * m0 * Q.P.U ^ (3 * Q.P.τ) / (1 + v0)) := by
    have hcd := LeanProofs.IncrRP.aux_cost_CD H.capc hv0p hm0 hCA0 hφ hb1 hvb hm₁r
    have hpos : 0 ≤ Q.CA * (1 + 2 / Q.P.φ ^ Q.P.J) := mul_nonneg hCA0 (by positivity)
    have hfin := H.rank_final hv0p hm0p (mul_nonneg H.Ka_nonneg hpos) H.K6C hm0 hmb k
    have h3 := mul_le_mul_of_nonneg_left hcd H.Ka_nonneg
    have e : Q.Ka * (Q.CA * (1 + 2 / Q.P.φ ^ Q.P.J) * (m * Q.P.cap k * Q.P.U ^ Q.P.τ / (1 + v0)))
        = Q.Ka * (Q.CA * (1 + 2 / Q.P.φ ^ Q.P.J))
          * (m * Q.P.cap k * Q.P.U ^ Q.P.τ / (1 + v0)) := by ring
    linarith
  have hrank2 : Q.Ka * m₁ * Q.P.U ^ Q.P.τ = Q.Ka * (m₁ * Q.P.U ^ Q.P.τ) := by ring
  have hrad2 : Q.Ka * Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)
      = Q.Ka * (Real.log Q.P.U * Real.log (2 * (Γ.card : ℝ) * Q.P.U)) := by ring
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
      H.l4a β ((Q.P.K + 10) * b) u₁ hu₁
        (fun x => (hcap₁ x).trans (Real.exp_le_exp.2 hbK)) hβ hβ1 hcapL Γ (s * ρ) hVs hregs
        Y₁ m₁ (0 + 1) hY₁d
        (l4_hasPointCost_mono hY₁c ((le_max_right _ _).trans (le_max_left _ _))) hm₁1
        (by push_cast; linarith) (le_max_right _ _) hm₁6 (by rw [hκa]; linarith) (by linarith)
    have hρ'0 := hV'.2.1
    rw [hrad2] at hrad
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
      H.l4a β ((Q.P.K + 10) * b) u₂ hu₂ hcap₂ hβ hβ1 hcapL Γ (s' * (s * ρ)) hV₁ hreg₁
        X₁ m₁ 0 hX₁d
        (l4_hasPointCost_mono hX₁c ((le_max_left _ _).trans (le_max_left _ _))) hm₁1
        (by push_cast; linarith) (le_max_right _ _) hm₁6 (by rw [hκa]; linarith) (by linarith)
    have hρ'0 := hV'.2.1
    rw [hrad2] at hrad
    refine ⟨Γ', ρ', hV', hreg', hρ'.trans (hs'ρ.trans hsρ), hrank.trans (by linarith), ?_,
      Or.inr ?_⟩
    · have e : Real.log (ρ / ρ') = Real.log (s' * (s * ρ) / ρ') - Real.log s' - Real.log s := by
        rw [Real.log_div hρ.ne' hρ'0.ne', Real.log_div (by positivity) hρ'0.ne',
          Real.log_mul hs'0.ne' (by positivity), Real.log_mul hs0'.ne' hρ.ne']
        ring
      rw [e]
      linarith
    · exact (Real.exp_le_exp.2 (h78 _ h2)).trans hen

end LeanProofs.Incr
