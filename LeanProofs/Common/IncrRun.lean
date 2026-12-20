import LeanProofs.Common.IncrCase2

/-!
# Theorem 2.6 of `replica-permutation` and `coupled-skipping`: the run

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 727-794.

* `IReal`: the real objects behind a state of the scalar machine `CapReduction.CState`: an ordinary state
  (sec2-ord-state) is `f = f₀*θ` with a density `θ` ("formed by convolving `f₀` with finitely many
  probability densities, possibly none": `θ` is the point mass at the start), `q` with (sec2-sift-state) at
  the original host; a Case 2 state is (sec2-case2-inv). `f₀` is a subdensity.
* `inc_progress`: from a realised state with the scalar invariant and index at most `U`, either the
  conclusion of the theorem holds or one transition of `CStep` leads to a realised state.
* `inc_run`: Theorem 2.6 for one group, given the constants (`IHyp`): if the conclusion failed there would
  be runs of every length, against the bound of `cap_run`.

The transition table and the proof are those of Proposition 6 of repeated-smoothing (`Prop6Run.lean`); the
bounded branch also returns `v ≤ vA = B₀ + log(1/(1-η₀))`, and the budgets are `m ≥ m₀ ≥ U`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IterScalar
open LeanProofs.IncrRS

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : IPar}

/-- The real objects behind a state of the scalar machine. -/
def IReal (Q : IPar) (f₀ : G → ℝ) (Γ : Finset (AddChar G ℂ)) (ρ β : ℝ) : CState → Prop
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

theorem inc_progress (H : IHyp G Q) (hodd : Odd (Fintype.card G)) {f₀ : G → ℝ}
    {Γ : Finset (AddChar G ℂ)} {ρ β : ℝ} (hf₀ : IsSubdensity f₀) (hV : IsBohrPresentation Γ ρ)
    (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1) {v0 m0 : ℝ} (hv0 : Q.P.vstar ≤ v0)
    (hm0U : Q.P.U ≤ m0) (hm03 : m0 ≤ Q.P.U ^ 3) {σ : CState}
    (hI : CInv Q.P v0 m0 σ) (hidx : (idxOf σ : ℝ) ≤ Q.P.U)
    (hR : IReal Q f₀ Γ ρ β σ) :
    IncGoal f₀ Γ ρ β Q.P.U Q.P.τ Q.P.vstar (Q.P.φ ^ Q.P.J / 2) v0 m0 Q.K6 Q.K6' ∨
      ∃ σ', CStep Q.P σ σ' ∧ IReal Q f₀ Γ ρ β σ' := by
  have hv0p : 0 < v0 := lt_of_lt_of_le H.capc.vstar_pos hv0
  have hm0p : 0 < m0 := lt_of_lt_of_le H.U_pos hm0U
  cases σ with
  | ord k v m idx =>
    obtain ⟨hvpos, hvcap, hUm, hmb, hmb6, hφ⟩ := H.ord_facts hv0 hm0U hm03 hI
    obtain ⟨θ, q, hθ, hq, hc, hcap, rfl⟩ := hR
    have hidx' : (idx : ℝ) ≤ Q.P.U := hidx
    have hfd : IsSubdensity (conv f₀ θ) := hf₀.conv hθ
    have hE : 0 < β * l2sq (conv (conv f₀ θ) q) :=
      energy_pos_of_log_pos (mul_nonneg hβ.le (l2sq_nonneg _)) hvpos
    by_cases hA : (𝔼 x, conv (conv f₀ θ) q x * (β * conv (conv f₀ θ) q x) *
          (if Real.exp Q.P.B0 ≤ β * conv (conv f₀ θ) q x then (1 : ℝ) else 0))
        < Q.η₀ * (β * l2sq (conv (conv f₀ θ) q))
    · -- the bounded branch
      rcases inc_branchA H hf₀ hV hreg hβ hβ1 hv0 hm0U hm03 hθ hq hc hcap hI hidx' hA with
        hg | ⟨θ', hθ', hcap', hen, hvA⟩
      · exact Or.inl hg
      · refine Or.inr ⟨.ord (k + 1) (Real.log (β * l2sq (conv (conv f₀ θ') q))) m idx,
          CStep.A_fail k _ m idx _ hvA hen ?_, ⟨θ', q, hθ', hq, hc, hcap', rfl⟩⟩
        exact log_energy_le_cap' hβ.le (hf₀.conv hθ') hcap' hq (cap_pos H.capc _).le
    · -- the shell of eq. (9)
      rw [not_lt] at hA
      obtain ⟨b, Sh, hb, hba, hbH, hhD, hpair, hhi, hvb, w, hlo, hw⟩ :=
        H.e9 β (Q.P.cap k) _ (conv f₀ θ) q hβ hfd hcap hq (Real.exp_log hE) hvpos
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
      have hvb2 : Real.log (β * l2sq (conv (conv f₀ θ) q)) ≤ 2 * b := by
        have := H.capc.C9_le; linarith
      by_cases hs : Q.P.s0 * b ≤ Real.log (β * l2sq (conv (conv f₀ θ) q))
      · -- Section 5.1
        rcases inc_case1 H hodd hf₀ hV hreg hβ hβ1 hθ hq hc hcap hUm hmb hmb6 hidx' hb hba hbH hhD
            hpair hlogH hvpos.le hs hv0p hm0p hφ hvb2 hvcap with
          hg | ⟨Y, m', hYd, hYc, hmm', hm'Cs, hKb⟩ |
          ⟨θ', q', m', idx', hθ', hcap', hq', hc', hmm', hm'Cs, hidx'', hen⟩
        · exact Or.inl hg
        · refine Or.inr ⟨.ord k (Real.log (β * l2sq (conv (conv f₀ θ) Y))) m' (idx + 1),
            CStep.B_same k _ m idx b _ m' hb hba hvb hs hKb ?_ hmm' hm'Cs,
            ⟨θ, Y, hθ, hYd, hYc, hcap, rfl⟩⟩
          exact log_energy_le_cap' hβ.le hfd hcap hYd (cap_pos H.capc _).le
        · refine Or.inr ⟨.ord (k + 1) (Real.log (β * l2sq (conv (conv f₀ θ') q'))) m' idx',
            CStep.C_fail k _ m idx b _ m' idx' hb hba hvb hs hen ?_ hmm' hm'Cs hidx'',
            ⟨θ', q', hθ', hq', hc', hcap', rfl⟩⟩
          exact log_energy_le_cap' hβ.le (hf₀.conv hθ') hcap' hq' (cap_pos H.capc _).le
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
    obtain ⟨hvpos, hvcap, hUm, hmb, hmb6, hφ⟩ := H.ord_facts hv0 hm0U hm03 hO
    have hvb1 : v ≤ b := by
      have h1 : Q.P.s0 * b ≤ 1 * b :=
        mul_le_mul_of_nonneg_right (by linarith [H.capc.s0_le, s0_le_aux H.capc])
          (by linarith [H.B0_gt])
      linarith
    obtain ⟨θ, q, θi, Sh, hθ, hq, hc, hbH, hhD, hlogH, hθi, hcapi, hpairi⟩ := hR
    have hidx' : (idx : ℝ) ≤ Q.P.U := hidx
    rcases inc_case2 H hodd hf₀ hV hreg hβ hβ1 hθ hq hc hUm hmb hmb6 hidx' hb hba hbH hhD hlogH
        hvpos.le (by omega) hθi hcapi hpairi hv0p hm0p hφ hvb1 with
      hg | ⟨Y, m', hYd, hYc, hmm', hm'C, hζb⟩ | ⟨θi', hθi', hcapi', hpairi'⟩
    · exact Or.inl hg
    · refine Or.inr ⟨.ord (k + i) (Real.log (β * l2sq (conv (conv f₀ θi) Y))) m' (idx + 1),
        CStep.D_return k i b v m idx _ m' hζb ?_ hmm' hm'C, ⟨θi, Y, hθi, hYd, hYc, hcapi, rfl⟩⟩
      exact log_energy_le_cap' hβ.le (hf₀.conv hθi) hcapi hYd (cap_pos H.capc _).le
    · obtain ⟨hSh, -⟩ := p6_shell_basic hβ hbH
      refine Or.inr ⟨.str k (i + 1) b v m idx,
        CStep.D_next k i b v m idx (p6_target_le_cap hcapi' hq (isDensity_mu hSh) hpairi'),
        ⟨θ, q, θi', Sh, hθ, hq, hc, hbH, hhD, hlogH, hθi', hcapi', hpairi'⟩⟩
  | done k v m b br => exact hR.elim

/-- **Theorem 2.6 for one group, given the constants.** -/
theorem inc_run (H : IHyp G Q) (hodd : Odd (Fintype.card G)) {f₀ q₀ : G → ℝ}
    {Γ : Finset (AddChar G ℂ)} {ρ β m0 : ℝ} (hf₀ : IsSubdensity f₀) (hq₀ : IsDensity q₀)
    (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hc₀ : HasPointCost q₀ Γ ρ Q.P.U m0 0) (hm0U : Q.P.U ≤ m0) (hm03 : m0 ≤ Q.P.U ^ 3)
    (hcap₀ : ∀ x, β * f₀ x ≤ Real.exp Q.P.U)
    (hE₀ : Q.P.vstar ≤ Real.log (β * l2sq (conv f₀ q₀))) :
    IncGoal f₀ Γ ρ β Q.P.U Q.P.τ Q.P.vstar (Q.P.φ ^ Q.P.J / 2)
      (Real.log (β * l2sq (conv f₀ q₀))) m0 Q.K6 Q.K6' := by
  by_contra hG
  have hU0 := H.U_pos
  have hm0 : 0 < m0 := lt_of_lt_of_le hU0 hm0U
  have hvs := H.capc.vstar_pos
  have hv0U : Real.log (β * l2sq (conv f₀ q₀)) ≤ Q.P.cap 0 := by
    rw [cap_zero_eq H.capc]
    exact log_energy_le_cap' hβ.le hf₀ hcap₀ hq₀ hU0.le
  have hlen : ∀ {n : ℕ} {σ : CState},
      Run (CStep Q.P) n (.ord 0 (Real.log (β * l2sq (conv f₀ q₀))) m0 0) σ → (n : ℝ) ≤ Q.P.U := by
    intro n σ hrun
    obtain ⟨_, h2, _⟩ := cap_run H.capc hE₀ hv0U hm0 hrun
    have h3 : Real.log Q.P.vstar ≤ Real.log (Real.log (β * l2sq (conv f₀ q₀))) :=
      Real.log_le_log hvs hE₀
    have h4 : (n : ℝ) * Real.log 2 ≤ Q.P.U * Real.log 2 := by linarith [H.steps]
    exact le_of_mul_le_mul_right h4 log2_pos
  have hreach : ∀ n : ℕ, ∃ σ,
      Run (CStep Q.P) n (.ord 0 (Real.log (β * l2sq (conv f₀ q₀))) m0 0) σ ∧
      IReal Q f₀ Γ ρ β σ := by
    intro n
    induction n with
    | zero =>
      have e : conv f₀ pointMass = f₀ := funext fun y => conv_pointMass f₀ y
      refine ⟨_, Run.refl _, ⟨pointMass, q₀, isDensity_pointMass, hq₀, hc₀, ?_, ?_⟩⟩
      · intro x; rw [e, cap_zero_eq H.capc]; exact hcap₀ x
      · rw [e]
    | succ n ih =>
      obtain ⟨σ, hrun, hR⟩ := ih
      obtain ⟨hI, _, hidx⟩ := cap_run H.capc hE₀ hv0U hm0 hrun
      have hidx' : (idxOf σ : ℝ) ≤ Q.P.U :=
        le_trans (by exact_mod_cast hidx) (hlen hrun)
      rcases inc_progress H hodd hf₀ hV hreg hβ hβ1 hE₀ hm0U hm03 hI hidx' hR with
        hg | ⟨σ', hstep, hR'⟩
      · exact absurd hg hG
      · exact ⟨σ', Run.tail hrun hstep, hR'⟩
  obtain ⟨σ, hrun, _⟩ := hreach (⌈Q.P.U⌉₊ + 1)
  have h1 := hlen hrun
  have h2 : Q.P.U ≤ (⌈Q.P.U⌉₊ : ℝ) := Nat.le_ceil _
  push_cast at h1
  linarith

end LeanProofs.Incr
