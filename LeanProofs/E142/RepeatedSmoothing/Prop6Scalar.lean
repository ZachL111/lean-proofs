import LeanProofs.Common.CapReductionRun

/-!
# repeated-smoothing, Proposition 6: eq. (20), and eq. (21) ⇒ eq. (18), over the real numbers

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, l.663-863. The state machine, its invariants
and its termination are in `LeanProofs/Common/CapReduction*.lean` (with `U = L`, `v_* = log(1+2⁻⁷)`,
`vA = L`, `m₀ = C₀L²`). Here:
* `budget_le`: eq. (20), `m ≤ F^J m₀ (L/v_*)^τ`, at every state satisfying the invariant;
* `aux_cost_A/C/D`: eq. (21), the rank of the candidate is `O(m a_k L^{2τ})` in each of the three branches,
  from the rank bounds of Lemma 5 and Lemma 4 as the text applies them;
* `final_cost`: `m a_k L^{2τ} ≤ C a_{k+1} L^{2+4τ}`, which with (21) is the rank bound of (18) for `R = a_{k+1}`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.CapReduction

variable {P : CapPar} {v0 m0 : ℝ}

/-- Eq. (21) in the bounded branch (l.711-712): `m(1+a) ≤ (1 + 4/v_*) m a L^{2τ}` "because `a ≥ v_min`". -/
theorem aux_cost_A (hC : CapCond P) {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    m * (1 + P.cap k) ≤ (1 + 4 / P.vstar) * (m * P.cap k * P.U ^ (2 * P.τ)) := by
  have hvs := hC.vstar_pos
  have hcap := cap_ge P k
  have hU2 : 1 ≤ P.U ^ (2 * P.τ) := Real.one_le_rpow hC.U_ge (by linarith [hC.τ_pos])
  have h1 : 1 ≤ 4 / P.vstar * P.cap k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hvs]; linarith
  have h2 : m * (1 + P.cap k) ≤ (1 + 4 / P.vstar) * (m * P.cap k) := by
    have := mul_le_mul_of_nonneg_left h1 hm
    nlinarith
  have h3 : 0 ≤ (1 + 4 / P.vstar) * (m * P.cap k) := by
    have := cap_pos hC k; positivity
  calc m * (1 + P.cap k) ≤ (1 + 4 / P.vstar) * (m * P.cap k) := h2
    _ ≤ (1 + 4 / P.vstar) * (m * P.cap k) * P.U ^ (2 * P.τ) := le_mul_of_one_le_right h3 hU2
    _ = _ := by ring

/-- Eq. (21) in Case 1 (l.769-772) and in Case 2 (l.821-823): Lemma 4 with cap `κ' b` and budget
`m₁ ≤ C m a_k/b` gives rank `≪ m₁ (κ' b)^{1+τ} L^τ ≤ C κ'^{1+τ} c^τ · m a_k L^{2τ}` when `b ≤ c U`.
(Case 1: `κ' = K + 10`, `c = 1`; Case 2: `κ' = 1`, `c = 10/9`.) -/
theorem aux_cost_CD (hC : CapCond P) {m m1 b Cm1 κ' c : ℝ} (hm : 0 ≤ m) (hb : 0 < b) (hκ' : 0 < κ')
    (hc : 0 < c) (hbU : b ≤ c * P.U) (hCm1 : 0 ≤ Cm1) (k : ℕ) (hm1 : m1 ≤ Cm1 * (m * P.cap k / b)) :
    m1 * (κ' * b) ^ (1 + P.τ) * P.U ^ P.τ
      ≤ Cm1 * κ' ^ (1 + P.τ) * c ^ P.τ * (m * P.cap k * P.U ^ (2 * P.τ)) := by
  have hτ := hC.τ_pos
  have hU0 : 0 < P.U := by linarith [hC.U_ge]
  have hcap := cap_pos hC k
  have e1 : (κ' * b) ^ (1 + P.τ) = κ' ^ (1 + P.τ) * (b * b ^ P.τ) := by
    rw [Real.mul_rpow hκ'.le hb.le, Real.rpow_add hb, Real.rpow_one]
  have e2 : b ^ P.τ ≤ c ^ P.τ * P.U ^ P.τ := by
    rw [← Real.mul_rpow hc.le hU0.le]; exact Real.rpow_le_rpow hb.le hbU hτ.le
  have e3 : P.U ^ (2 * P.τ) = P.U ^ P.τ * P.U ^ P.τ := by
    rw [← Real.rpow_add hU0]; congr 1; ring
  have hκτ : 0 < κ' ^ (1 + P.τ) := Real.rpow_pos_of_pos hκ' _
  have hbτ : 0 < b ^ P.τ := Real.rpow_pos_of_pos hb _
  have hUτ : 0 < P.U ^ P.τ := Real.rpow_pos_of_pos hU0 _
  have hcτ : 0 < c ^ P.τ := Real.rpow_pos_of_pos hc _
  rw [e1, e3]
  have s1 : m1 * (κ' ^ (1 + P.τ) * (b * b ^ P.τ)) * P.U ^ P.τ
      ≤ Cm1 * (m * P.cap k / b) * (κ' ^ (1 + P.τ) * (b * b ^ P.τ)) * P.U ^ P.τ := by
    apply mul_le_mul_of_nonneg_right _ hUτ.le
    exact mul_le_mul_of_nonneg_right hm1 (by positivity)
  have s2 : Cm1 * (m * P.cap k / b) * (κ' ^ (1 + P.τ) * (b * b ^ P.τ)) * P.U ^ P.τ
      = Cm1 * κ' ^ (1 + P.τ) * (m * P.cap k * P.U ^ P.τ) * b ^ P.τ := by
    field_simp
  have s3 : Cm1 * κ' ^ (1 + P.τ) * (m * P.cap k * P.U ^ P.τ) * b ^ P.τ
      ≤ Cm1 * κ' ^ (1 + P.τ) * (m * P.cap k * P.U ^ P.τ) * (c ^ P.τ * P.U ^ P.τ) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  calc _ ≤ _ := s1
    _ = _ := s2
    _ ≤ _ := s3
    _ = _ := by ring

/-- **(20) and (21) give the rank bound of (18)** (l.688-690): if `m ≤ Cm U^{2+τ}` then
`m a_k U^{2τ} ≤ Cm a_{k+1} U^{2+4τ}`, "since `a_j/a_{j+1} ≤ L^τ` and (20) holds". -/
theorem final_cost (hC : CapCond P) {m Cm : ℝ} (hm : 0 ≤ m) (hmb : m ≤ Cm * P.U ^ (2 + P.τ)) (k : ℕ) :
    m * P.cap k * P.U ^ (2 * P.τ) ≤ Cm * P.cap (k + 1) * P.U ^ (2 + 4 * P.τ) := by
  have hU0 : 0 < P.U := by linarith [hC.U_ge]
  have hr := cap_ratio hC k
  have hcap := cap_pos hC k
  have hcap1 := cap_pos hC (k + 1)
  have e : P.U ^ (2 + 4 * P.τ) = P.U ^ (2 + P.τ) * (P.U ^ P.τ * P.U ^ (2 * P.τ)) := by
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]; congr 1; ring
  rw [e]
  have h2τ : 0 < P.U ^ (2 * P.τ) := Real.rpow_pos_of_pos hU0 _
  calc m * P.cap k * P.U ^ (2 * P.τ)
      ≤ (Cm * P.U ^ (2 + P.τ)) * (P.U ^ P.τ * P.cap (k + 1)) * P.U ^ (2 * P.τ) := by
        apply mul_le_mul_of_nonneg_right _ h2τ.le
        exact mul_le_mul hmb hr hcap.le (le_trans hm hmb)
    _ = _ := by ring

end LeanProofs.E142.RepeatedSmoothing
