import LeanProofs.E142.RepeatedSmoothing.Prop6Sift
import LeanProofs.E142.RepeatedSmoothing.Prop6Scalar
import LeanProofs.E142.RepeatedSmoothing.Prop6ScalarClaims
import LeanProofs.E142.RepeatedSmoothing.Numerics

/-!
# repeated-smoothing, Proposition 6: the constants and what is asked of them

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 663-863.

`P6Par` lists every constant of the proof: the scalar ones of `CapReduction.CapPar` (with `U = L`), `C₀`,
`η₀`, the constant `K9'` of `w ≪ log(2 + min(b, t))` in eq. (9), the constants of Lemma 5 at `(B₀, η₀)`, the
constants of Lemma 4 at the two fixed parameter sets of Sections 5.1 and 5.2, the constant `Cm` of eq. (20)
and the final constants `K6, K6'` of (18).

`P6Hyp G Q` lists, for one group, everything the proof asks of these constants: `CapCond`, the three called
results in per-group form, what "`B₀` sufficiently large" means (five inequalities) and what "`L`
sufficiently large" means (six inequalities). `Prop6Main.lean` shows that the constants can be chosen, in
the paper's order, so that `P6Hyp` holds for every large `L` and every group of odd order.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.CapReduction

/-- The constants of the proof of Proposition 6. `P.U` is the large parameter `L`. -/
structure P6Par where
  P : CapPar
  C₀ : ℝ
  η₀ : ℝ
  K9' : ℝ
  K5 : ℝ
  K5' : ℝ
  vha : ℝ
  Ka : ℝ
  Ka' : ℝ
  vhb : ℝ
  Kb : ℝ
  Kb' : ℝ
  Cm : ℝ
  K6 : ℝ
  K6' : ℝ

namespace P6Par

variable (Q : P6Par)

/-- `m_X ≤ CX1 · m a/b` in eq. (22). -/
noncomputable def CX1 : ℝ := 5 + 100 / Q.P.s0

/-- `m₁ ≤ CA · m a/b` for the input of Lemma 4 in Section 5.1 (line 760). -/
noncomputable def CA : ℝ := (14 + Q.P.K + 100 * (Q.P.K + 10) / Q.P.s0) * Q.CX1

/-- `max(m, m_X) ≤ CB · m a_{j+i}/b` for the input of Lemma 4 in Section 5.2 (eq. (25)). -/
noncomputable def CB : ℝ := 6 + 100 / Q.P.ζ

end P6Par

/-- Everything the proof of Proposition 6 asks of its constants, for one group. -/
structure P6Hyp (G : Type) [AddCommGroup G] [Fintype G] (Q : P6Par) : Prop where
  capc : CapCond Q.P
  τ_lt : Q.P.τ < 1 / 10
  /-- `vA = L`: the paper states no upper bound for `v` in the bounded branch beyond `v ≤ a_k ≤ L`. -/
  vA_ge : Q.P.U ≤ Q.P.vA
  vstar_eq : Q.P.vstar = Real.log (1 + (2 : ℝ)⁻¹ ^ 7)
  C₀_ge : 1 ≤ Q.C₀
  Cs_ge : 6 + 101 / Q.P.s0 ≤ Q.P.Cs
  Cζ_ge : 6 + 200 / Q.P.ζ ≤ Q.P.Cζ
  /-- `δ0 = 2|log(1 - 2η₀)|`. -/
  η₀_eq : 1 - 2 * Q.η₀ = Real.exp (-(Q.P.δ0 / 2))
  /-- eq. (9) at `η₀`, `B₀`. -/
  e9 : Eq9At G Q.η₀ Q.P.C9 Q.K9' Q.P.B0
  K9'_nonneg : 0 ≤ Q.K9'
  /-- Lemma 5 at `B₀`, `η₀`. -/
  l5 : Lemma5At G Q.P.B0 Q.η₀ Q.K5 Q.K5' Q.P.U
  K5_nonneg : 0 ≤ Q.K5
  K5'_nonneg : 0 ≤ Q.K5'
  /-- Lemma 4 as used in Section 5.1 (line 764). -/
  l4a : Lemma4At G (Q.P.s0 / (4 * (Q.P.K + 10))) (1 / 8) Q.P.τ (Q.P.K + 10) Q.vha Q.Ka Q.Ka' Q.P.U
  Ka_nonneg : 0 ≤ Q.Ka
  Ka'_nonneg : 0 ≤ Q.Ka'
  /-- Lemma 4 as used in Section 5.2 (line 819). -/
  l4b : Lemma4At G (1 / 8) Q.P.ζ Q.P.τ 1 Q.vhb Q.Kb Q.Kb' Q.P.U
  Kb_nonneg : 0 ≤ Q.Kb
  Kb'_nonneg : 0 ≤ Q.Kb'
  -- "`B₀` sufficiently large"
  B0_gt : 1 < Q.P.B0
  /-- "the `w` of (9) will be at most `min(ζ, s₀) b/100` for every `b ≥ B₀`" (`s₀ ≤ ζ`). -/
  w_le : ∀ b, Q.P.B0 ≤ b → Q.K9' * Real.log (2 + b) ≤ Q.P.s0 * b / 100
  /-- "the constant factor `1/4` in (8) is absorbed by taking `B₀` large". -/
  log4_le : Real.log 4 ≤ Q.P.s0 * Q.P.B0 / 10
  /-- "we choose `B₀` so that all its lower thresholds for log energy are met". -/
  vha_le : Q.vha ≤ Q.P.s0 * Q.P.B0 / 3
  vhb_le : Q.vhb ≤ 3 / 4 * Q.P.B0
  -- "`L` sufficiently large"
  logU_ge : 10 ≤ Real.log Q.P.U
  /-- eq. (20). -/
  Cm_ge : Q.P.F ^ Q.P.J * (Q.C₀ * Q.P.U ^ 2) * (Q.P.U / Q.P.vstar) ^ Q.P.τ ≤ Q.Cm * Q.P.U ^ (2 + Q.P.τ)
  Cm_nonneg : 0 ≤ Q.Cm
  /-- "All auxiliary budgets ... meet the required polynomial bounds" (lines 857-859). -/
  six : Q.Cm * Q.P.U ^ (2 + Q.P.τ) ≤ Q.P.U ^ 6
  sixA : Q.CA * (Q.Cm * Q.P.U ^ (2 + Q.P.τ) * Q.P.U) ≤ Q.P.U ^ 6
  sixB : Q.CB * (Q.Cm * Q.P.U ^ (2 + Q.P.τ) * Q.P.U) ≤ Q.P.U ^ 6
  /-- "all applications of (5) are within the asserted index range": the number of transitions is at most
  `U`. -/
  steps : Q.P.J * (2 * Q.P.D + 3 * Real.log 2) + 2 * (Real.log Q.P.U - Real.log Q.P.vstar)
    + Real.log 2 ≤ Q.P.U * Real.log 2
  -- the constants of (18)
  K6A : Q.K5 * (1 + 4 / Q.P.vstar) * Q.Cm ≤ Q.K6
  K6C : Q.Ka * (Q.CA * (Q.P.K + 10) ^ (1 + Q.P.τ)) * Q.Cm ≤ Q.K6
  K6D : Q.Kb * Q.CB * Q.Cm ≤ Q.K6
  K6'A : Q.K5' ≤ Q.K6'
  K6'C : Q.Ka' + 6 ≤ Q.K6'
  K6'D : Q.Kb' + 3 ≤ Q.K6'

namespace P6Hyp

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : P6Par}

theorem U_ge (H : P6Hyp G Q) : 1 ≤ Q.P.U := H.capc.U_ge

theorem U_pos (H : P6Hyp G Q) : 0 < Q.P.U := by linarith [H.U_ge]

/-- `2^{-10} ≤ a_k` for every `k` (line 670). -/
theorem cap_floor (H : P6Hyp G Q) (k : ℕ) : (2 : ℝ)⁻¹ ^ 10 ≤ Q.P.cap k := by
  have h1 := cap_ge Q.P k
  have h2 := LeanProofs.E142.RepeatedSmoothing.cap_floor
  rw [H.vstar_eq] at h1
  linarith

/-- (20) and (21) give the rank bound of (18) with the final constant `K6`. -/
theorem rank_final (H : P6Hyp G Q) {Kb m : ℝ} (hKb : 0 ≤ Kb) (hK : Kb * Q.Cm ≤ Q.K6) (hm : 0 ≤ m)
    (hmb : m ≤ Q.Cm * Q.P.U ^ (2 + Q.P.τ)) (k : ℕ) :
    Kb * (m * Q.P.cap k * Q.P.U ^ (2 * Q.P.τ)) ≤ Q.K6 * (Q.P.cap (k + 1) * Q.P.U ^ (2 + 4 * Q.P.τ)) := by
  have h1 := final_cost H.capc hm hmb k
  have h2 : 0 ≤ Q.P.cap (k + 1) * Q.P.U ^ (2 + 4 * Q.P.τ) :=
    mul_nonneg (cap_pos H.capc _).le (Real.rpow_nonneg H.U_pos.le _)
  calc Kb * (m * Q.P.cap k * Q.P.U ^ (2 * Q.P.τ))
      ≤ Kb * (Q.Cm * Q.P.cap (k + 1) * Q.P.U ^ (2 + 4 * Q.P.τ)) := mul_le_mul_of_nonneg_left h1 hKb
    _ = Kb * Q.Cm * (Q.P.cap (k + 1) * Q.P.U ^ (2 + 4 * Q.P.τ)) := by ring
    _ ≤ Q.K6 * (Q.P.cap (k + 1) * Q.P.U ^ (2 + 4 * Q.P.τ)) := mul_le_mul_of_nonneg_right hK h2

/-- `log(2dL) ≥ log L ≥ 10`. -/
theorem log_two_d (H : P6Hyp G Q) {d : ℕ} (hd : 0 < d) :
    Real.log Q.P.U ≤ Real.log (2 * (d : ℝ) * Q.P.U) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply Real.log_le_log H.U_pos
  nlinarith [H.U_pos]

/-- One regular dilation by a factor `s ≥ ω/2` costs `log(1/s) ≤ 3 log L log(2dL)` in the radius. -/
theorem log_dilate (H : P6Hyp G Q) {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : omega d Q.P.U / 2 ≤ s) :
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

end P6Hyp

end LeanProofs.E142.RepeatedSmoothing
