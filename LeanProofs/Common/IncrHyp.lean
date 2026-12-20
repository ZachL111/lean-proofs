import LeanProofs.Common.IncrDefs

/-!
# Theorem 2.6 of `replica-permutation` and `coupled-skipping`: the constants and what is asked of them

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 727-794.

`IPar` lists every constant of the proof: the scalar ones of `CapReduction.CapPar` (with
`vA = B₀ + log(1/(1-η₀))`), `η₀`, the constant `K9'` of `w ≪ log(2 + min(ℓ, t))` in (sec2-shell-props), the
constant of Lemma 2.5 at `(B₀, η₀)`, the constants of the final assertion of Lemma 2.4 at the two fixed
parameter sets of Cases 1 and 2, the constant `Cm` of (sec2-ord-invariants) and the final constants.
Unlike in Proposition 6 of repeated-smoothing, the initial budget `m₀ ∈ [U, U³]` and `v₀` are data, not
constants: they are arguments of the lemmas.

`IHyp G Q` lists, for one group, everything the proof asks of these constants. `IncrMain.lean` shows that
they can be chosen, in the paper's order, so that `IHyp` holds for every large `U` and every group of odd
order.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.CapReduction LeanProofs.IncrRS

/-- The constants of the proof of Theorem 2.6. -/
structure IPar where
  P : CapPar
  η₀ : ℝ
  K9' : ℝ
  K5 : ℝ
  vha : ℝ
  Ka : ℝ
  vhb : ℝ
  Kb : ℝ
  Cm : ℝ
  K6 : ℝ
  K6' : ℝ

namespace IPar

variable (Q : IPar)

/-- `m_X ≤ CX1 · m a/ℓ` in Case 1 (line 761). -/
noncomputable def CX1 : ℝ := 5 + 100 / Q.P.s0

/-- `m₁ ≤ CA · m a/ℓ` for the input of Lemma 2.4 in Case 1 (line 765). -/
noncomputable def CA : ℝ := (14 + Q.P.K + 100 * (Q.P.K + 10) / Q.P.s0) * Q.CX1

/-- `max(m, m_X) ≤ CB · m a_{k+i}/ℓ` for the input of Lemma 2.4 in Case 2 (line 782). -/
noncomputable def CB : ℝ := 6 + 100 / Q.P.ζ

end IPar

/-- Everything the proof of Theorem 2.6 asks of its constants, for one group. -/
structure IHyp (G : Type) [AddCommGroup G] [Fintype G] (Q : IPar) : Prop where
  capc : CapCond Q.P
  τ_lt : Q.P.τ < 1 / 10
  /-- line 754: in the bounded branch `v ≤ B₀ + log(1/(1-η₀))`. -/
  vA_eq : Q.P.vA = Q.P.B0 - Real.log (1 - Q.η₀)
  η₀_pos : 0 < Q.η₀
  η₀_lt : Q.η₀ < 1 / 100
  Cs_ge : 6 + 101 / Q.P.s0 ≤ Q.P.Cs
  Cζ_ge : 6 + 200 / Q.P.ζ ≤ Q.P.Cζ
  /-- `δ0 = 2|log(1 - 2η₀)|`. -/
  η₀_eq : 1 - 2 * Q.η₀ = Real.exp (-(Q.P.δ0 / 2))
  /-- (sec2-shell-props) at `η₀`, `B₀`. -/
  e9 : Eq9At G Q.η₀ Q.P.C9 Q.K9' Q.P.B0
  K9'_nonneg : 0 ≤ Q.K9'
  /-- Lemma 2.5 at `B₀`, `η₀`. -/
  l5 : BddAt G Q.P.B0 Q.η₀ Q.K5 Q.P.U
  K5_nonneg : 0 ≤ Q.K5
  /-- The final assertion of Lemma 2.4 as used in Case 1 (line 767). -/
  l4a : HighAt G (Q.P.s0 / (4 * (Q.P.K + 10))) (1 / 8) Q.P.τ (Q.P.K + 10) Q.vha Q.Ka Q.P.U
  Ka_nonneg : 0 ≤ Q.Ka
  /-- The final assertion of Lemma 2.4 as used in Case 2 (line 782). -/
  l4b : HighAt G (1 / 8) Q.P.ζ Q.P.τ 1 Q.vhb Q.Kb Q.P.U
  Kb_nonneg : 0 ≤ Q.Kb
  -- "`B₀` sufficiently large"
  B0_gt : 1 < Q.P.B0
  w_le : ∀ b, Q.P.B0 ≤ b → Q.K9' * Real.log (2 + b) ≤ Q.P.s0 * b / 100
  log4_le : Real.log 4 ≤ Q.P.s0 * Q.P.B0 / 10
  vha_le : Q.vha ≤ Q.P.s0 * Q.P.B0 / 3
  vhb_le : Q.vhb ≤ 3 / 4 * Q.P.B0
  -- "`U` sufficiently large"
  logU_ge : 10 ≤ Real.log Q.P.U
  /-- (sec2-ord-invariants): `m ≤ C₁ m₀ U^τ`. -/
  Cm_ge : Q.P.F ^ Q.P.J * (Q.P.U / Q.P.vstar) ^ Q.P.τ ≤ Q.Cm * Q.P.U ^ Q.P.τ
  Cm_nonneg : 0 ≤ Q.Cm
  /-- "every intermediate budget stays `O(m₀U^{1+τ}) ≤ U⁵ ≤ U⁶`" (line 793), with `m₀ ≤ U³`. -/
  six : Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ) ≤ Q.P.U ^ 6
  sixA : Q.CA * (Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ) * Q.P.U) ≤ Q.P.U ^ 6
  sixB : Q.CB * (Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ) * Q.P.U) ≤ Q.P.U ^ 6
  /-- "every intermediate support index stays `O_τ(log U) ≤ U/2`": the number of transitions is at most
  `U`. -/
  steps : Q.P.J * (2 * Q.P.D + 3 * Real.log 2) + 2 * (Real.log Q.P.U - Real.log Q.P.vstar)
    + Real.log 2 ≤ Q.P.U * Real.log 2
  -- the final constants
  K6A : Q.K5 * ((1 + 4 / Q.P.vstar) * (1 + Q.P.vA / Q.P.φ ^ Q.P.J)) * Q.Cm ≤ Q.K6
  K6C : Q.Ka * (Q.CA * (1 + 2 / Q.P.φ ^ Q.P.J)) * Q.Cm ≤ Q.K6
  K6D : Q.Kb * (Q.CB * (1 + 2 / Q.P.φ ^ Q.P.J)) * Q.Cm ≤ Q.K6
  K6'A : Q.K5 ≤ Q.K6'
  K6'C : Q.Ka + 6 ≤ Q.K6'
  K6'D : Q.Kb + 3 ≤ Q.K6'

namespace IHyp

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : IPar}

theorem U_ge (H : IHyp G Q) : 1 ≤ Q.P.U := H.capc.U_ge

theorem U_pos (H : IHyp G Q) : 0 < Q.P.U := by linarith [H.U_ge]

theorem U_ge_two (H : IHyp G Q) : 2 ≤ Q.P.U := by
  have h1 := H.logU_ge
  have h2 := Real.log_le_sub_one_of_pos H.U_pos
  linarith

theorem φJ_pos (H : IHyp G Q) : 0 < Q.P.φ ^ Q.P.J := by
  have := (φ_bounds H.capc).1; positivity

/-- `CX1 ≥ 1`, `CA ≥ 1`, `CB ≥ 1`. -/
theorem consts_ge (H : IHyp G Q) : 1 ≤ Q.CX1 ∧ 1 ≤ Q.CA ∧ 1 ≤ Q.CB := by
  have hs0 := H.capc.s0_pos
  have hζ := H.capc.ζ_pos
  have hK := H.capc.K_ge
  have h1 : 0 ≤ 100 / Q.P.s0 := by positivity
  have h2 : 0 ≤ 100 * (Q.P.K + 10) / Q.P.s0 := by positivity
  have h3 : 0 ≤ 100 / Q.P.ζ := by positivity
  have hX : 1 ≤ Q.CX1 := by unfold IPar.CX1; linarith
  refine ⟨hX, ?_, by unfold IPar.CB; linarith⟩
  unfold IPar.CA
  nlinarith

/-- (sec2-aux-cost) and (sec2-ord-invariants) give the rank bound of the theorem with the final constant
(lines 745-749). -/
theorem rank_final (H : IHyp G Q) {v0 m0 : ℝ} (hv0 : 0 < v0) (hm0 : 0 < m0) {Kb m : ℝ}
    (hKb : 0 ≤ Kb) (hK : Kb * Q.Cm ≤ Q.K6) (hm : 0 ≤ m) (hmb : m ≤ Q.Cm * (m0 * Q.P.U ^ Q.P.τ))
    (k : ℕ) :
    Kb * (m * Q.P.cap k * Q.P.U ^ Q.P.τ / (1 + v0))
      ≤ Q.K6 * (Q.P.cap (k + 1) * m0 * Q.P.U ^ (3 * Q.P.τ) / (1 + v0)) := by
  have h1 := LeanProofs.IncrRP.final_cost H.capc hv0 hm0 hm hmb k
  have h2 : 0 ≤ Q.P.cap (k + 1) * m0 * Q.P.U ^ (3 * Q.P.τ) / (1 + v0) :=
    div_nonneg (mul_nonneg (mul_nonneg (cap_pos H.capc _).le hm0.le)
      (Real.rpow_nonneg H.U_pos.le _)) (by linarith)
  calc Kb * (m * Q.P.cap k * Q.P.U ^ Q.P.τ / (1 + v0))
      ≤ Kb * (Q.Cm * (Q.P.cap (k + 1) * m0 * Q.P.U ^ (3 * Q.P.τ) / (1 + v0))) :=
        mul_le_mul_of_nonneg_left h1 hKb
    _ = Kb * Q.Cm * (Q.P.cap (k + 1) * m0 * Q.P.U ^ (3 * Q.P.τ) / (1 + v0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK h2

/-- Conclusion (i): if `(φ^J/2) v₀ ≤ a_k` then `(φ^J/2) v₀ U^{-τ} ≤ a_{k+1}` (line 745). -/
theorem cc_le (H : IHyp G Q) {v0 : ℝ} {k : ℕ} (h1 : Q.P.φ ^ Q.P.J / 2 * v0 ≤ Q.P.cap k) :
    Q.P.φ ^ Q.P.J / 2 * v0 * Q.P.U ^ (-Q.P.τ) ≤ Q.P.cap (k + 1) := by
  have h2 := cap_ratio H.capc k
  have hU0 := H.U_pos
  have hUτ : 0 < Q.P.U ^ Q.P.τ := Real.rpow_pos_of_pos hU0 _
  rw [Real.rpow_neg hU0.le, ← div_eq_mul_inv, div_le_iff₀ hUτ]
  linarith

/-- `log(2dU) ≥ log U ≥ 10`. -/
theorem log_two_d (H : IHyp G Q) {d : ℕ} (hd : 0 < d) :
    Real.log Q.P.U ≤ Real.log (2 * (d : ℝ) * Q.P.U) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply Real.log_le_log H.U_pos
  nlinarith [H.U_pos]

/-- One regular dilation by a factor `s ≥ ω/2` costs `log(1/s) ≤ 3 log U log(2dU)` in the radius. -/
theorem log_dilate (H : IHyp G Q) {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : omega d Q.P.U / 2 ≤ s) :
    -Real.log s ≤ 3 * (Real.log Q.P.U * Real.log (2 * (d : ℝ) * Q.P.U)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hU := H.U_pos
  have hω : 0 < omega d Q.P.U := omega_pos hd hU
  have hl := H.logU_ge
  have hl2 := H.log_two_d hd
  have h1 : Real.log (omega d Q.P.U / 2) ≤ Real.log s := Real.log_le_log (by positivity) hs
  have h2 : Real.log (omega d Q.P.U / 2)
      = -(Real.log (10 ^ 4) + Real.log (2 * (d : ℝ) * Q.P.U) + Real.log Q.P.U) := by
    have e : omega d Q.P.U / 2 = (10 ^ 4 * (2 * (d : ℝ) * Q.P.U) * Q.P.U)⁻¹ := by
      unfold omega; field_simp
    rw [e, Real.log_inv, Real.log_mul (by positivity) hU.ne', Real.log_mul (by positivity)
      (by positivity)]
  have h3 : Real.log ((10 : ℝ) ^ 4) ≤ 36 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    rw [Real.log_pow]; push_cast; linarith
  have hAB : 10 * Real.log (2 * (d : ℝ) * Q.P.U) ≤ Real.log Q.P.U * Real.log (2 * (d : ℝ) * Q.P.U) :=
    mul_le_mul_of_nonneg_right hl (by linarith)
  rw [h2] at h1
  generalize Real.log ((10 : ℝ) ^ 4) = c at h1 h3
  linarith

/-- What the scalar invariant gives at an ordinary state: `v > 0`, `v ≤ a_k`, `U ≤ m`,
(sec2-ord-invariants) in both forms used, and `φ^J v₀ ≤ v`. -/
theorem ord_facts (H : IHyp G Q) {v0 m0 : ℝ} (hv0 : Q.P.vstar ≤ v0) (hm0U : Q.P.U ≤ m0)
    (hm03 : m0 ≤ Q.P.U ^ 3) {k : ℕ} {v m : ℝ} (hI : OrdInv Q.P v0 m0 k v m) :
    0 < v ∧ v ≤ Q.P.cap k ∧ Q.P.U ≤ m ∧ m ≤ Q.Cm * (m0 * Q.P.U ^ Q.P.τ) ∧
    m ≤ Q.Cm * (Q.P.U ^ 3 * Q.P.U ^ Q.P.τ) ∧ Q.P.φ ^ Q.P.J * v0 ≤ v := by
  have hU0 := H.U_pos
  have hm0 : 0 < m0 := lt_of_lt_of_le hU0 hm0U
  have hv := hI.v_ge H.capc
  have hvs := H.capc.vstar_pos
  have hv0pos : 0 < v0 := lt_of_lt_of_le hvs hv0
  have hUτ : 0 < Q.P.U ^ Q.P.τ := Real.rpow_pos_of_pos hU0 _
  have hb : m ≤ Q.Cm * (m0 * Q.P.U ^ Q.P.τ) := by
    have h1 := budget_le H.capc hv0 hm0 (s := .ord k v m 0) hI
    have h2 := mul_le_mul_of_nonneg_left H.Cm_ge hm0.le
    have h3 : Q.P.F ^ Q.P.J * m0 * (Q.P.U / Q.P.vstar) ^ Q.P.τ
        = m0 * (Q.P.F ^ Q.P.J * (Q.P.U / Q.P.vstar) ^ Q.P.τ) := by ring
    have h4 : m ≤ Q.P.F ^ Q.P.J * m0 * (Q.P.U / Q.P.vstar) ^ Q.P.τ := h1
    have h5 : m0 * (Q.Cm * Q.P.U ^ Q.P.τ) = Q.Cm * (m0 * Q.P.U ^ Q.P.τ) := by ring
    linarith
  refine ⟨by linarith, hI.2.2.1, hm0U.trans hI.2.2.2.1, hb, hb.trans ?_,
    (hI.toDone H.capc hv0pos hm0).2.2.2.2.2⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm03 hUτ.le) H.Cm_nonneg

end IHyp

end LeanProofs.Incr
