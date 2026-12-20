import LeanProofs.Common.CapReductionRun


/-!
# replica-permutation, Theorem 2.6: conclusions (i) and (ii) from the invariants, over the real numbers

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, l.710-795. The state machine, its
invariants and its termination are in `LeanProofs/Common/CapReduction*.lean` (with `v_* = log(1+ξ)`,
`m₀ ∈ [U, U³]`, `vA = B₀ + log(1/(1-η₀))`). Differences from Proposition 6 of repeated-smoothing: two more
conclusions, `R ≥ c(τ,ξ) v₀ U^{-τ}` and `r_* ≤ C(τ,ξ) R m₀ U^{4τ}/(1+v₀)`; they need the invariant
`v ≥ φ^J v₀` and the candidate cost (eq. "aux-cost") `r_* ≤ C₂ m a_k U^τ/(1+v₀)`.
* `R_ge`: conclusion (i), `a_{k+1} ≥ v_*/4` and `a_{k+1} ≥ (φ^J/2) v₀ U^{-τ}`, at every successful test.
* `aux_cost_A`, `aux_cost_CD`: eq. "aux-cost" in the three branches, from the rank bounds of Lemma 2.5
  (`≤ K₅ m(1+a)`) and of the final assertion of Lemma 2.4 (`≤ K₄ m₁ U^τ`, `m₁ ≤ C m a_k/ℓ`).
* `final_cost`: with eq. "ord-invariants" (`m ≤ C₁ m₀ U^τ`), `m a_k U^τ/(1+v₀) ≤ C₁ a_{k+1} m₀ U^{3τ}/(1+v₀)`.
-/

namespace LeanProofs.IncrRP

open LeanProofs.CapReduction

variable {P : CapPar} {v0 m0 : ℝ}

/-- At a successful cap test the cap is at least a fixed multiple of `v₀` (RP l.746: "`a_k ≥ v ≥ c₁ v₀`, or
`a_k ≥ 0.9 ℓ ≫ v₀` in Case 2"). -/
theorem cap_ge_v0 (hC : CapCond P) (hv0 : 0 < v0) {k : ℕ} {v m b : ℝ} {br : Branch}
    (hI : CInv P v0 m0 (.done k v m b br)) : P.φ ^ P.J / 2 * v0 ≤ P.cap k := by
  simp only [CInv] at hI
  obtain ⟨_, hv, _, _, _, hφ, hbr⟩ := hI
  have hvs := hC.vstar_pos
  have hφpos : 0 < P.φ ^ P.J * v0 := by have := (φ_bounds hC).1; positivity
  cases br with
  | A => simp only at hbr; linarith [hbr.2]
  | C => simp only at hbr; linarith [hbr.2.1, hbr.2.2.1]
  | D => simp only at hbr; linarith [hbr.2.1, hbr.2.2]

/-- **Conclusion (i) of Theorem 2.6**: `R = a_{k+1}` satisfies `R ≥ v_*/4` and `R ≥ (φ^J/2) v₀ U^{-τ}`. -/
theorem R_ge (hC : CapCond P) (hv0 : 0 < v0) {k : ℕ} {v m b : ℝ} {br : Branch}
    (hI : CInv P v0 m0 (.done k v m b br)) :
    P.vstar / 4 ≤ P.cap (k + 1) ∧ P.φ ^ P.J / 2 * v0 * P.U ^ (-P.τ) ≤ P.cap (k + 1) := by
  refine ⟨cap_ge P (k + 1), ?_⟩
  have h1 := cap_ge_v0 hC hv0 hI
  have h2 := cap_ratio hC k
  have hU0 : 0 < P.U := by linarith [hC.U_ge]
  have hUτ : 0 < P.U ^ P.τ := Real.rpow_pos_of_pos hU0 _
  rw [Real.rpow_neg hU0.le, ← div_eq_mul_inv, div_le_iff₀ hUτ]
  linarith

/-- `1 + v₀ ≤ (1 + 2/φ^J) ℓ` at a shell of height `ℓ ≥ 1` with `v ≤ 2ℓ` (RP l.756: "`ℓ ≥ c₂(1+v₀)`"). -/
theorem one_add_v0_le (hC : CapCond P) (hv0 : 0 < v0) {v b : ℝ} (hφ : P.φ ^ P.J * v0 ≤ v)
    (hb : 1 ≤ b) (hvb : v ≤ 2 * b) : 1 + v0 ≤ (1 + 2 / P.φ ^ P.J) * b := by
  have hφpos : 0 < P.φ ^ P.J := by have := (φ_bounds hC).1; positivity
  have h1 : v0 ≤ 2 / P.φ ^ P.J * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hφpos]; linarith
  linarith

/-- Eq. "aux-cost" in the bounded branch (RP l.754): there `v ≤ vA`, so `1 + v₀ ≤ 1 + vA/φ^J`, and
`m(1+a) ≤ (1+4/v_*)(1 + vA/φ^J) · m a U^τ/(1+v₀)`. -/
theorem aux_cost_A (hC : CapCond P) (hv0 : 0 < v0) {k : ℕ} {v m b : ℝ} (hm : 0 ≤ m)
    (hI : CInv P v0 m0 (.done k v m b .A)) :
    m * (1 + P.cap k) ≤ (1 + 4 / P.vstar) * (1 + P.vA / P.φ ^ P.J) * (m * P.cap k * P.U ^ P.τ / (1 + v0)) := by
  simp only [CInv] at hI
  obtain ⟨_, hv, _, _, _, hφ, hA, _⟩ := hI
  have hvs := hC.vstar_pos
  have hφpos : 0 < P.φ ^ P.J := by have := (φ_bounds hC).1; positivity
  have hcap := cap_ge P k
  have hcappos := cap_pos hC k
  have hUτ : 1 ≤ P.U ^ P.τ := Real.one_le_rpow hC.U_ge hC.τ_pos.le
  have h1 : 1 ≤ 4 / P.vstar * P.cap k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hvs]; linarith
  have h2 : m * (1 + P.cap k) ≤ (1 + 4 / P.vstar) * (m * P.cap k) := by
    have := mul_le_mul_of_nonneg_left h1 hm
    nlinarith
  have h3 : 1 + v0 ≤ 1 + P.vA / P.φ ^ P.J := by
    have : v0 ≤ P.vA / P.φ ^ P.J := by rw [le_div_iff₀ hφpos]; nlinarith
    linarith
  have hX : 0 ≤ m * P.cap k := by positivity
  have h4 : m * P.cap k ≤ (1 + P.vA / P.φ ^ P.J) * (m * P.cap k * P.U ^ P.τ / (1 + v0)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    calc m * P.cap k * (1 + v0) ≤ m * P.cap k * (1 + P.vA / P.φ ^ P.J) :=
          mul_le_mul_of_nonneg_left h3 hX
      _ = (1 + P.vA / P.φ ^ P.J) * (m * P.cap k) * 1 := by ring
      _ ≤ (1 + P.vA / P.φ ^ P.J) * (m * P.cap k) * P.U ^ P.τ :=
          mul_le_mul_of_nonneg_left hUτ (mul_nonneg (by linarith) hX)
      _ = _ := by ring
  calc m * (1 + P.cap k) ≤ (1 + 4 / P.vstar) * (m * P.cap k) := h2
    _ ≤ (1 + 4 / P.vstar) * ((1 + P.vA / P.φ ^ P.J) * (m * P.cap k * P.U ^ P.τ / (1 + v0))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- Eq. "aux-cost" in Case 1 and Case 2 (RP l.766, l.784): the final assertion of Lemma 2.4 gives rank
`≤ K₄ m₁ U^τ` with `m₁ ≤ Cm1 · m a_k/ℓ`, and `ℓ ≥ (1+v₀)/(1+2/φ^J)`. -/
theorem aux_cost_CD (hC : CapCond P) (hv0 : 0 < v0) {k : ℕ} {v m b m1 Cm1 : ℝ} (hm : 0 ≤ m)
    (hCm1 : 0 ≤ Cm1) (hφ : P.φ ^ P.J * v0 ≤ v) (hb : 1 ≤ b) (hvb : v ≤ 2 * b)
    (hm1 : m1 ≤ Cm1 * (m * P.cap k / b)) :
    m1 * P.U ^ P.τ ≤ Cm1 * (1 + 2 / P.φ ^ P.J) * (m * P.cap k * P.U ^ P.τ / (1 + v0)) := by
  have h1 := one_add_v0_le hC hv0 hφ hb hvb
  have hφpos : 0 < P.φ ^ P.J := by have := (φ_bounds hC).1; positivity
  have hcappos := cap_pos hC k
  have hU0 : 0 < P.U := by linarith [hC.U_ge]
  have hUτ : 0 < P.U ^ P.τ := Real.rpow_pos_of_pos hU0 _
  have hb0 : 0 < b := by linarith
  have hX : 0 ≤ m * P.cap k := by positivity
  have h2 : m * P.cap k / b ≤ (1 + 2 / P.φ ^ P.J) * (m * P.cap k / (1 + v0)) := by
    have e : (1 + 2 / P.φ ^ P.J) * (m * P.cap k / (1 + v0)) * b
        = m * P.cap k * ((1 + 2 / P.φ ^ P.J) * b) / (1 + v0) := by ring
    rw [div_le_iff₀ hb0, e, le_div_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left h1 hX
  calc m1 * P.U ^ P.τ ≤ Cm1 * (m * P.cap k / b) * P.U ^ P.τ := mul_le_mul_of_nonneg_right hm1 hUτ.le
    _ ≤ Cm1 * ((1 + 2 / P.φ ^ P.J) * (m * P.cap k / (1 + v0))) * P.U ^ P.τ := by
        apply mul_le_mul_of_nonneg_right _ hUτ.le
        exact mul_le_mul_of_nonneg_left h2 hCm1
    _ = _ := by ring

/-- **Conclusion (ii) of Theorem 2.6 from "aux-cost" and "ord-invariants"** (RP l.747-749):
if `m ≤ C₁ m₀ U^τ` then `m a_k U^τ/(1+v₀) ≤ C₁ a_{k+1} m₀ U^{3τ}/(1+v₀)`. -/
theorem final_cost (hC : CapCond P) (hv0 : 0 < v0) (hm0 : 0 < m0) {m C1 : ℝ} (hm : 0 ≤ m)
    (hmb : m ≤ C1 * (m0 * P.U ^ P.τ)) (k : ℕ) :
    m * P.cap k * P.U ^ P.τ / (1 + v0) ≤ C1 * (P.cap (k + 1) * m0 * P.U ^ (3 * P.τ) / (1 + v0)) := by
  have hU0 : 0 < P.U := by linarith [hC.U_ge]
  have hr := cap_ratio hC k
  have hcap := cap_pos hC k
  have hUτ : 0 < P.U ^ P.τ := Real.rpow_pos_of_pos hU0 _
  have e : P.U ^ (3 * P.τ) = P.U ^ P.τ * (P.U ^ P.τ * P.U ^ P.τ) := by
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]; congr 1; ring
  rw [e, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith)
  calc m * P.cap k * P.U ^ P.τ
      ≤ (C1 * (m0 * P.U ^ P.τ)) * (P.U ^ P.τ * P.cap (k + 1)) * P.U ^ P.τ := by
        apply mul_le_mul_of_nonneg_right _ hUτ.le
        exact mul_le_mul hmb hr hcap.le (le_trans hm hmb)
    _ = _ := by ring

end LeanProofs.IncrRP
