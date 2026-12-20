import LeanProofs.E142.RepeatedSmoothing.StatementsSift
import LeanProofs.Common.BohrBasic
import LeanProofs.Common.FourierNorms

/-!
# repeated-smoothing, Section 2: the weight `ρ = μ_{V_*} ∘ μ_{V_+}` and the function `J = β (f ∘ h)`

Facts used by equation (6) and Lemma 3 (lines 255-325 of `main.tex`): the identity
`𝔼_{z∼q} J(z) = β 𝔼 (f*q) h`, the bounds `0 ≤ J ≤ min(e^a, e^{a_h})`, `ρ = 1/β_{V_+}` where `z + V_* ⊆ V_+`
(node S1), and the formula of `𝔼 ρ φ` as an average over pairs `(x, y) ∈ V_* × V_+` of `φ(y - x)`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `𝔼_{z∼q} J(z) = β 𝔼 (f*q) h` (line 257). -/
theorem expect_mul_siftJ (β : ℝ) (f h q : G → ℝ) :
    𝔼 z, q z * siftJ β f h z = β * 𝔼 x, conv f q x * h x := by
  unfold siftJ corr conv
  have h1 : ∀ z, q z * (β * 𝔼 y, f y * h (y + z)) = β * 𝔼 y, f y * (q z * h (y + z)) := by
    intro z; rw [Finset.mul_expect, Finset.mul_expect, Finset.mul_expect]
    exact Finset.expect_congr rfl fun y _ => by ring
  have h2 : ∀ x, (𝔼 y, f y * q (x - y)) * h x = 𝔼 y, f y * (q (x - y) * h x) := by
    intro x; rw [Finset.expect_mul]; exact Finset.expect_congr rfl fun y _ => by ring
  simp_rw [h1, h2]
  rw [← Finset.mul_expect]
  congr 1
  rw [Finset.expect_comm, Finset.expect_comm (f := fun x y => f y * (q (x - y) * h x))]
  refine Finset.expect_congr rfl fun y _ => ?_
  exact Fintype.expect_equiv (Equiv.addRight y) _ _ fun z => by simp [add_comm]

theorem siftJ_nonneg {β : ℝ} {f h : G → ℝ} (hβ : 0 ≤ β) (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x)
    (z : G) : 0 ≤ siftJ β f h z :=
  mul_nonneg hβ (Finset.expect_nonneg fun y _ => mul_nonneg (hf y) (hh _))

/-- `J ≤ e^a` (line 321). -/
theorem siftJ_le_left {β a : ℝ} {f h : G → ℝ} (hfa : ∀ x, β * f x ≤ Real.exp a) (hh : IsSubdensity h)
    (z : G) : siftJ β f h z ≤ Real.exp a := by
  unfold siftJ corr
  rw [Finset.mul_expect]
  calc 𝔼 y, β * (f y * h (y + z)) ≤ 𝔼 y, Real.exp a * h (y + z) :=
        Finset.expect_le_expect fun y _ => by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hfa y) (hh.1 _)
    _ = Real.exp a * 𝔼 y, h y := by
        rw [← Finset.mul_expect]; congr 1
        exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun y => rfl
    _ ≤ Real.exp a * 1 := mul_le_mul_of_nonneg_left hh.2 (Real.exp_pos a).le
    _ = Real.exp a := mul_one _

/-- `J ≤ e^{a_h}` (line 321). -/
theorem siftJ_le_right {β aₕ : ℝ} {f h : G → ℝ} (hha : ∀ x, β * h x ≤ Real.exp aₕ)
    (hf : IsSubdensity f) (z : G) : siftJ β f h z ≤ Real.exp aₕ := by
  unfold siftJ corr
  rw [Finset.mul_expect]
  calc 𝔼 y, β * (f y * h (y + z)) ≤ 𝔼 y, f y * Real.exp aₕ :=
        Finset.expect_le_expect fun y _ => by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hha _) (hf.1 y)
    _ = (𝔼 y, f y) * Real.exp aₕ := by rw [Finset.expect_mul]
    _ ≤ 1 * Real.exp aₕ := mul_le_mul_of_nonneg_right hf.2 (Real.exp_pos aₕ).le
    _ = Real.exp aₕ := one_mul _

theorem corr_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (z : G) :
    0 ≤ corr f g z :=
  Finset.expect_nonneg fun y _ => mul_nonneg (hf y) (hg _)

/-- `𝔼 (f ∘ g) = (𝔼 f)(𝔼 g)`. -/
theorem expect_corr (f g : G → ℝ) : 𝔼 z, corr f g z = (𝔼 x, f x) * 𝔼 x, g x := by
  unfold corr
  rw [Finset.expect_comm, Finset.expect_mul]
  refine Finset.expect_congr rfl fun y _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  exact Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => rfl

/-- S1 (line 261): if `z + V_* ⊆ V_+` then `ρ(z) = 1/β_{V_+}`. -/
theorem corr_mu_of_add_mem {S T : Finset G} (hS : S.Nonempty) (z : G) (hz : ∀ x ∈ S, x + z ∈ T) :
    corr (mu S) (mu T) z = (beta T)⁻¹ := by
  classical
  unfold corr
  have : ∀ x, mu S x * mu T (x + z) = mu S x * (beta T)⁻¹ := by
    intro x
    by_cases hx : x ∈ S
    · rw [mu_apply T (x + z), if_pos (hz x hx)]
    · rw [mu_apply S x, if_neg hx, zero_mul, zero_mul]
  simp_rw [this]
  rw [← Finset.expect_mul, expect_mu hS, one_mul]

/-- `M_k` as an average over pairs: `𝔼 ρ φ = (|S||T|)^{-1} ∑_{x∈S, y∈T} φ(y - x)`. -/
theorem expect_corr_mu_mul (S T : Finset G) (φ : G → ℝ) :
    𝔼 z, corr (mu S) (mu T) z * φ z =
      (∑ x ∈ S, ∑ y ∈ T, φ (y - x)) / ((S.card : ℝ) * (T.card : ℝ)) := by
  classical
  have hN : (0 : ℝ) < Fintype.card G := card_pos_real
  unfold corr
  have h1 : ∀ z, (𝔼 x, mu S x * mu T (x + z)) * φ z = 𝔼 x, mu S x * (mu T (x + z) * φ z) := by
    intro z; rw [Finset.expect_mul]; exact Finset.expect_congr rfl fun x _ => by ring
  simp_rw [h1]
  rw [Finset.expect_comm]
  have h2 : ∀ x, 𝔼 z, mu S x * (mu T (x + z) * φ z) = mu S x * 𝔼 y, mu T y * φ (y - x) := by
    intro x
    rw [← Finset.mul_expect]; congr 1
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun z => by simp
  simp_rw [h2]
  simp only [mu_apply, beta]
  simp only [ite_mul, zero_mul, Fintype.expect_eq_sum_div_card]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [Finset.sum_ite_mem, Finset.univ_inter]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp [hT]
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  simp only [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  field_simp

end LeanProofs.E142.RepeatedSmoothing
