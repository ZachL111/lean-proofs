import LeanProofs.E142.RepeatedSmoothing.Prop6Case2

/-!
# repeated-smoothing, Proposition 6: the transitions are the ones of `CStep`, and the run (node P6e)

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 663-863, in particular 845-862.

`P6Real` attaches the real objects to a state of the scalar machine `CapReduction.CState`:
* an ordinary state `ord k v m idx` is realised by a smoothing `f = f₀*θ` with the cap `a_k` and a density `q`
  on the original host with budget `m` and index `idx`, and `v = log(β‖f*q‖₂²)` (eq. (19));
* a string state `str k i b v m idx` is realised by the frozen `f_start = f₀*θ`, `q`, the shell `S` of
  height `b`, and `f_i° = f₀*θ_i` with eq. (24);
* `done` is never realised: a successful cap test proves (18) directly.

`p6_progress`: from a realised state satisfying the scalar invariant, either (18) holds or there is a
transition of `CStep` to a realised state. The dichotomies are those of the text (bounded part or shell;
`s ≥ s₀` or not; `v_Y ≥ Kb` or not; `v_Y ≥ ζb` or not; cap test), each landing on one constructor:
`A_fail`, `B_same`, `C_fail`, `D_enter`, `D_return`, `D_next` (`A_succ`, `C_succ`, `D_succ` are the three
places where (18) is concluded).

`p6_run`: (18) holds. Otherwise `p6_progress` builds runs of every length from the initial state, against
the bound of `cap_run`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IterScalar

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : P6Par}

/-- The real objects behind a state of the scalar machine. -/
def P6Real (Q : P6Par) (f₀ : G → ℝ) (Γ : Finset (AddChar G ℂ)) (ρ β : ℝ) : CState → Prop
  | .ord k v m idx => ∃ θ q : G → ℝ, IsDensity θ ∧ IsDensity q ∧ HasPointCost q Γ ρ Q.P.U m idx ∧
      (∀ x, β * conv f₀ θ x ≤ Real.exp (Q.P.cap k)) ∧
      v = Real.log (β * l2sq (conv (conv f₀ θ) q))
  | .str k i b v m idx => ∃ (θ q θi : G → ℝ) (Sh : Finset G), IsDensity θ ∧ IsDensity q ∧
      HasPointCost q Γ ρ Q.P.U m idx ∧
      Real.exp b ≤ β / beta Sh ∧
      (∀ x, mu Sh x ≤ β / beta Sh * Real.exp (-b) * conv (conv f₀ θ) q x) ∧
      Real.log (β / beta Sh) ≤ 2 * b - v + Q.P.ζ * b / 100 ∧
      IsDensity θi ∧ (∀ x, β * conv f₀ θi x ≤ Real.exp (Q.P.cap (k + i))) ∧
      Real.exp (Q.P.d i * b) ≤ β * 𝔼 x, conv (conv f₀ θi) q x * mu Sh x
  | .done _ _ _ _ _ => False

/-- What the scalar invariant gives at an ordinary state: `v > 0`, `L² ≤ m`, and eq. (20). -/
theorem P6Hyp.ord_facts (H : P6Hyp G Q) {v0 : ℝ} (hv0 : Q.P.vstar ≤ v0) {k : ℕ} {v m : ℝ}
    (hI : OrdInv Q.P v0 (Q.C₀ * Q.P.U ^ 2) k v m) :
    0 < v ∧ v ≤ Q.P.cap k ∧ Q.P.U ^ 2 ≤ m ∧ m ≤ Q.Cm * Q.P.U ^ (2 + Q.P.τ) := by
  have hU0 := H.U_pos
  have hm0 : 0 < Q.C₀ * Q.P.U ^ 2 := by have := H.C₀_ge; positivity
  have hv := hI.v_ge H.capc
  have hvs := H.capc.vstar_pos
  refine ⟨by linarith, hI.2.2.1, ?_, ?_⟩
  · have h1 : Q.P.U ^ 2 ≤ Q.C₀ * Q.P.U ^ 2 := le_mul_of_one_le_left (by positivity) H.C₀_ge
    exact h1.trans hI.2.2.2.1
  · have := budget_le H.capc hv0 hm0 (s := .ord k v m 0) hI
    exact le_trans this H.Cm_ge

theorem p6_progress (H : P6Hyp G Q) (hodd : Odd (Fintype.card G)) {f₀ : G → ℝ}
    {Γ : Finset (AddChar G ℂ)} {ρ β : ℝ} (hf₀ : IsDensity f₀) (hV : IsBohrPresentation Γ ρ)
    (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1) {v0 : ℝ} (hv0 : Q.P.vstar ≤ v0) {σ : CState}
    (hI : CInv Q.P v0 (Q.C₀ * Q.P.U ^ 2) σ) (hidx : (idxOf σ : ℝ) ≤ Q.P.U)
    (hR : P6Real Q f₀ Γ ρ β σ) :
    P6Goal f₀ Γ ρ β Q.P.U Q.P.τ Q.K6 Q.K6' ∨ ∃ σ', CStep Q.P σ σ' ∧ P6Real Q f₀ Γ ρ β σ' := by
  cases σ with
  | ord k v m idx =>
    obtain ⟨hvpos, hvcap, hm2, hmb⟩ := H.ord_facts hv0 hI
    obtain ⟨θ, q, hθ, hq, hc, hcap, rfl⟩ := hR
    have hidx' : (idx : ℝ) ≤ Q.P.U := hidx
    have hfd : IsDensity (conv f₀ θ) := hf₀.conv hθ
    have hE : 0 < β * l2sq (conv (conv f₀ θ) q) := p6_energy_pos hβ hfd hq
    have hvA : Real.log (β * l2sq (conv (conv f₀ θ) q)) ≤ Q.P.vA :=
      hvcap.trans ((cap_le_U H.capc k).trans H.vA_ge)
    by_cases hA : (𝔼 x, conv (conv f₀ θ) q x * (β * conv (conv f₀ θ) q x) *
          (if Real.exp Q.P.B0 ≤ β * conv (conv f₀ θ) q x then (1 : ℝ) else 0))
        < Q.η₀ * (β * l2sq (conv (conv f₀ θ) q))
    · -- the bounded branch
      rcases p6_branchA H hf₀ hV hreg hβ hβ1 hθ hq hc hcap hvpos hm2 hmb hidx' hA with
        hg | ⟨θ', hθ', hcap', hen⟩
      · exact Or.inl hg
      · refine Or.inr ⟨.ord (k + 1) (Real.log (β * l2sq (conv (conv f₀ θ') q))) m idx,
          CStep.A_fail k _ m idx _ hvA hen ?_, ⟨θ', q, hθ', hq, hc, hcap', rfl⟩⟩
        exact l4_log_energy_le_cap (hf₀.conv hθ').isSubdensity hcap' hq
          (p6_energy_pos hβ (hf₀.conv hθ') hq)
    · -- the shell of eq. (9)
      rw [not_lt] at hA
      obtain ⟨b, Sh, hb, hba, hbH, hhD, hpair, hhi, hvb, w, hlo, hw⟩ :=
        H.e9 β (Q.P.cap k) _ (conv f₀ θ) q hβ hfd.isSubdensity hcap hq (Real.exp_log hE) hvpos
          (by rw [Real.exp_log hE]; exact hA)
      have hB1 := H.B0_gt
      have hb0 : 0 < b := by linarith
      have hs0 := H.capc.s0_pos
      have hw' : w ≤ Q.P.s0 * b / 100 := by
        have h1 : 0 ≤ min b (Q.P.cap k - Real.log (β * l2sq (conv (conv f₀ θ) q))) :=
          le_min hb0.le (by linarith)
        have h2 : Real.log (2 + min b (Q.P.cap k - Real.log (β * l2sq (conv (conv f₀ θ) q))))
            ≤ Real.log (2 + b) :=
          Real.log_le_log (by linarith) (add_le_add_right (min_le_left _ _) 2)
        have h3 := mul_le_mul_of_nonneg_left h2 H.K9'_nonneg
        linarith [H.w_le b hb]
      have hlogH : Real.log (β / beta Sh)
          ≤ 2 * b - Real.log (β * l2sq (conv (conv f₀ θ) q)) + Q.P.s0 * b / 100 := by linarith
      by_cases hs : Q.P.s0 * b ≤ Real.log (β * l2sq (conv (conv f₀ θ) q))
      · -- Section 5.1
        rcases p6_case1 H hodd hf₀ hV hreg hβ hβ1 hθ hq hc hcap hm2 hmb hidx' hb hba hbH hhD hpair
            hlogH hvpos.le hs with
          hg | ⟨Y, m', hYd, hYc, hmm', hm'Cs, hKb⟩ |
          ⟨θ', q', m', idx', hθ', hcap', hq', hc', hmm', hm'Cs, hidx'', hen⟩
        · exact Or.inl hg
        · refine Or.inr ⟨.ord k (Real.log (β * l2sq (conv (conv f₀ θ) Y))) m' (idx + 1),
            CStep.B_same k _ m idx b _ m' hb hba hvb hs hKb ?_ hmm' hm'Cs,
            ⟨θ, Y, hθ, hYd, hYc, hcap, rfl⟩⟩
          exact l4_log_energy_le_cap hfd.isSubdensity hcap hYd (p6_energy_pos hβ hfd hYd)
        · refine Or.inr ⟨.ord (k + 1) (Real.log (β * l2sq (conv (conv f₀ θ') q'))) m' idx',
            CStep.C_fail k _ m idx b _ m' idx' hb hba hvb hs hen ?_ hmm' hm'Cs hidx'',
            ⟨θ', q', hθ', hq', hc', hcap', rfl⟩⟩
          exact l4_log_energy_le_cap (hf₀.conv hθ').isSubdensity hcap' hq'
            (p6_energy_pos hβ (hf₀.conv hθ') hq')
      · -- Section 5.2, stage 0
        rw [not_le] at hs
        refine Or.inr ⟨.str k 0 b (Real.log (β * l2sq (conv (conv f₀ θ) q))) m idx,
          CStep.D_enter k _ m idx b hb hba hvb hs,
          ⟨θ, q, θ, Sh, hθ, hq, hc, hbH, hhD, ?_, hθ, by simpa using hcap, ?_⟩⟩
        · have := mul_le_mul_of_nonneg_right H.capc.s0_le hb0.le
          have hζb : 0 ≤ Q.P.ζ * b := mul_nonneg H.capc.ζ_pos.le hb0.le
          linarith
        · have e : Q.P.d 0 = 1 := by simp [CapPar.d]
          rw [e, one_mul]; exact hpair
  | str k i b v m idx =>
    obtain ⟨hO, hki, hb, hba, hda, hvs⟩ := hI
    obtain ⟨hvpos, hvcap, hm2, hmb⟩ := H.ord_facts hv0 hO
    obtain ⟨θ, q, θi, Sh, hθ, hq, hc, hbH, hhD, hlogH, hθi, hcapi, hpairi⟩ := hR
    have hidx' : (idx : ℝ) ≤ Q.P.U := hidx
    rcases p6_case2 H hodd hf₀ hV hreg hβ hβ1 hθ hq hc hm2 hmb hidx' hb hba hbH hhD hlogH hvpos.le
        (by omega) hθi hcapi hpairi with
      hg | ⟨Y, m', hYd, hYc, hmm', hm'C, hζb⟩ | ⟨θi', hθi', hcapi', hpairi'⟩
    · exact Or.inl hg
    · refine Or.inr ⟨.ord (k + i) (Real.log (β * l2sq (conv (conv f₀ θi) Y))) m' (idx + 1),
        CStep.D_return k i b v m idx _ m' hζb ?_ hmm' hm'C, ⟨θi, Y, hθi, hYd, hYc, hcapi, rfl⟩⟩
      exact l4_log_energy_le_cap (hf₀.conv hθi).isSubdensity hcapi hYd
        (p6_energy_pos hβ (hf₀.conv hθi) hYd)
    · obtain ⟨hSh, -⟩ := p6_shell_basic hβ hbH
      refine Or.inr ⟨.str k (i + 1) b v m idx,
        CStep.D_next k i b v m idx (p6_target_le_cap hcapi' hq (isDensity_mu hSh) hpairi'),
        ⟨θ, q, θi', Sh, hθ, hq, hc, hbH, hhD, hlogH, hθi', hcapi', hpairi'⟩⟩
  | done k v m b br => exact hR.elim

/-- **Proposition 6 for one group, given the constants.** -/
theorem p6_run (H : P6Hyp G Q) (hodd : Odd (Fintype.card G)) {f₀ q₀ : G → ℝ}
    {Γ : Finset (AddChar G ℂ)} {ρ β : ℝ} (hf₀ : IsDensity f₀) (hq₀ : IsDensity q₀)
    (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hc₀ : HasPointCost q₀ Γ ρ Q.P.U (Q.C₀ * Q.P.U ^ 2) 0)
    (hcap₀ : ∀ x, β * f₀ x ≤ Real.exp Q.P.U)
    (hE₀ : 1 + (2 : ℝ)⁻¹ ^ 7 ≤ β * l2sq (conv f₀ q₀)) :
    P6Goal f₀ Γ ρ β Q.P.U Q.P.τ Q.K6 Q.K6' := by
  by_contra hG
  have hU0 := H.U_pos
  have hE : 0 < β * l2sq (conv f₀ q₀) := p6_energy_pos hβ hf₀ hq₀
  set v0 : ℝ := Real.log (β * l2sq (conv f₀ q₀)) with hv0def
  have hv0 : Q.P.vstar ≤ v0 := by
    rw [H.vstar_eq]; exact Real.log_le_log (by norm_num) hE₀
  have hv0U : v0 ≤ Q.P.cap 0 := by
    rw [cap_zero_eq H.capc]
    exact l4_log_energy_le_cap hf₀.isSubdensity hcap₀ hq₀ hE
  have hm0 : 0 < Q.C₀ * Q.P.U ^ 2 := by have := H.C₀_ge; positivity
  have hvs := H.capc.vstar_pos
  have hlen : ∀ {n : ℕ} {σ : CState},
      Run (CStep Q.P) n (.ord 0 v0 (Q.C₀ * Q.P.U ^ 2) 0) σ → (n : ℝ) ≤ Q.P.U := by
    intro n σ hrun
    obtain ⟨_, h2, _⟩ := cap_run H.capc hv0 hv0U hm0 hrun
    have h3 : Real.log Q.P.vstar ≤ Real.log v0 := Real.log_le_log hvs hv0
    have h4 : (n : ℝ) * Real.log 2 ≤ Q.P.U * Real.log 2 := by linarith [H.steps]
    exact le_of_mul_le_mul_right h4 log2_pos
  have hreach : ∀ n : ℕ, ∃ σ, Run (CStep Q.P) n (.ord 0 v0 (Q.C₀ * Q.P.U ^ 2) 0) σ ∧
      P6Real Q f₀ Γ ρ β σ := by
    intro n
    induction n with
    | zero =>
      have e : conv f₀ pointMass = f₀ := funext fun y => conv_pointMass f₀ y
      refine ⟨_, Run.refl _, ⟨pointMass, q₀, isDensity_pointMass, hq₀, hc₀, ?_, ?_⟩⟩
      · intro x; rw [e, cap_zero_eq H.capc]; exact hcap₀ x
      · rw [e]
    | succ n ih =>
      obtain ⟨σ, hrun, hR⟩ := ih
      obtain ⟨hI, _, hidx⟩ := cap_run H.capc hv0 hv0U hm0 hrun
      have hidx' : (idxOf σ : ℝ) ≤ Q.P.U :=
        le_trans (by exact_mod_cast hidx) (hlen hrun)
      rcases p6_progress H hodd hf₀ hV hreg hβ hβ1 hv0 hI hidx' hR with hg | ⟨σ', hstep, hR'⟩
      · exact absurd hg hG
      · exact ⟨σ', Run.tail hrun hstep, hR'⟩
  obtain ⟨σ, hrun, _⟩ := hreach (⌈Q.P.U⌉₊ + 1)
  have h1 := hlen hrun
  have h2 : Q.P.U ≤ (⌈Q.P.U⌉₊ : ℝ) := Nat.le_ceil _
  push_cast at h1
  linarith

end LeanProofs.E142.RepeatedSmoothing
