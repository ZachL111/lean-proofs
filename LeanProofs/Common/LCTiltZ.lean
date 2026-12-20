import LeanProofs.Common.LCTiltInst
import LeanProofs.Common.WeightedSiftDefs

/-!
# The local contraction claim, Step 4: the normalising constant of the tilted law (RP lines 594-596)

For `φ = βf e^{-a}`, `ψ = 1_T` (`= βh e^{-u}` with `h = μ_T`, `u = log(β/b_T)`), `A = V_*`, `Bs = V_+`:
`Z = (b_T e^{-a})^N M_N` with `M_N = 𝔼 ρ J^N`, `ρ = μ_{V_*} ∘ μ_{V_+}`, `J = β(f ∘ μ_T)` (`Z_eq`); the text writes
the density of `P` as `e^{-X_n - Y_n}/[(β e^{-a'-u})^n M_n]`, the same constant.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis.LC

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.WSift

variable {G : Type*} [AddCommGroup G] [Fintype G]

open scoped Classical in
theorem expect_mu_mul {A : Finset G} (hA : A.Nonempty) (F : G → ℝ) :
    𝔼 x, mu A x * F x = 𝔼 x ∈ A, F x := by
  have e : ∀ x, mu A x * F x = (if x ∈ A then (beta A)⁻¹ * F x else 0) := by
    intro x; rw [mu_apply]; split_ifs <;> simp
  simp_rw [e]
  rw [Tilt.expect_indicator_mul, ← Finset.mul_expect, ← mul_assoc, mul_inv_cancel₀ (beta_pos hA).ne', one_mul]

/-- `𝔼_z (μ_A ∘ μ_B)(z) F(z) = 𝔼_{v ∈ A} 𝔼_{v' ∈ B} F(v' - v)`. -/
theorem expect_corr_mu {A Bs : Finset G} (hA : A.Nonempty) (hB : Bs.Nonempty) (F : G → ℝ) :
    𝔼 z, corr (mu A) (mu Bs) z * F z = 𝔼 v ∈ A, 𝔼 v' ∈ Bs, F (v' - v) := by
  unfold corr
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]
  rw [← expect_mu_mul hA]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← expect_mu_mul hB, Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun z => ?_
  simp only [Equiv.coe_addLeft]
  rw [show x + z - x = z by abel]; ring

open scoped Classical in
/-- `Z = (b_T e^{-a})^N M_N`. -/
theorem Z_eq {β a : ℝ} {f : G → ℝ} {T A Bs : Finset G} (hT : T.Nonempty) (hA : A.Nonempty)
    (hB : Bs.Nonempty) (N : ℕ) :
    (⟨fun x => β * f x * Real.exp (-a), fun x => if x ∈ T then 1 else 0, A, Bs, N⟩ : Tilt G).Z =
      (beta T * Real.exp (-a)) ^ N * siftMoment (corr (mu A) (mu Bs)) (siftJ β f (mu T)) N := by
  unfold Tilt.Z Tilt.W siftMoment
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.sub_zero]
  rw [expect_corr_mu hA hB, Finset.mul_expect]
  refine Finset.expect_congr rfl fun v _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun v' _ => ?_
  rw [← mul_pow]
  congr 1
  unfold Tilt.Jp siftJ corr
  simp only
  rw [Finset.mul_expect, Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight v) _ _ fun y => ?_
  simp only [Equiv.coe_addRight]
  rw [mu_apply, show y + v + (v' - v) = v' + y by abel, add_comm v y]
  have hbT := (beta_pos hT).ne'
  split_ifs <;> simp <;> field_simp

end LeanProofs.FinAnalysis.LC
