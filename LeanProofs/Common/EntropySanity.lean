import LeanProofs.Common.Entropy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


open Finset
open scoped BigOperators

namespace LeanProofs.Entropy

variable {α : Type*} [Fintype α]

lemma entropy_pointLaw (a₀ : α) : entropy (pointLaw a₀) = 0 := by
  classical
  unfold entropy pointLaw
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs <;> simp

lemma isLaw_pointLaw (a₀ : α) : IsLaw (pointLaw a₀) := by
  classical
  refine ⟨fun a => ?_, ?_⟩
  · unfold pointLaw; split_ifs <;> norm_num
  · unfold pointLaw
    rw [Fintype.sum_eq_single a₀ (fun b hb => if_neg hb)]
    exact if_pos rfl

lemma entropy_uniformOn (S : Finset α) (hS : S.Nonempty) :
    entropy (uniformOn S) = Real.log S.card := by
  classical
  unfold entropy uniformOn
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by simp [ha])]
  rw [Finset.sum_congr rfl (fun a ha => by rw [if_pos ha])]
  simp only [Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp

lemma isLaw_uniformOn (S : Finset α) (hS : S.Nonempty) : IsLaw (uniformOn S) := by
  classical
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine ⟨fun a => ?_, ?_⟩
  · unfold uniformOn; split_ifs <;> positivity
  · unfold uniformOn
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by simp [ha])]
    rw [Finset.sum_congr rfl (fun a ha => by rw [if_pos ha])]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- A fair coin has entropy `log 2`. -/
example : entropy (uniformOn (Finset.univ : Finset Bool)) = Real.log 2 := by
  rw [entropy_uniformOn _ Finset.univ_nonempty]; simp

lemma entropy_nonneg {p : α → ℝ} (hp : IsLaw p) : 0 ≤ entropy p := by
  unfold entropy
  refine Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (hp.1 a) ?_
  calc p a = ∑ b ∈ {a}, p b := by simp
    _ ≤ ∑ b, p b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hp.1 b)
    _ = 1 := hp.2

lemma klDiv_self (p : α → ℝ) : klDiv p p = 0 := by
  classical
  unfold klDiv
  rw [if_neg (by rintro ⟨a, h1, h2⟩; exact h1 h2)]
  have : ∑ a, p a * Real.log (p a / p a) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h : p a = 0 <;> simp [h]
  rw [this]; rfl

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma isLaw_lawConv {p q : G → ℝ} (hp : IsLaw p) (hq : IsLaw q) : IsLaw (lawConv p q) := by
  refine ⟨fun a => Finset.sum_nonneg fun b _ => mul_nonneg (hp.1 b) (hq.1 _), ?_⟩
  unfold lawConv
  rw [Finset.sum_comm]
  have : ∀ b, ∑ a, p b * q (a - b) = p b := by
    intro b
    rw [← Finset.mul_sum]
    rw [show (∑ a, q (a - b)) = ∑ a, q a from
      Fintype.sum_equiv (Equiv.subRight b) _ _ (fun a => rfl), hq.2, mul_one]
  simp_rw [this]; exact hp.2

lemma lawConv_pointLaw_zero (p : G → ℝ) : lawConv p (pointLaw 0) = p := by
  classical
  funext a
  unfold lawConv pointLaw
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; rw [if_neg (sub_ne_zero.mpr (Ne.symm hb))]; ring
  · simp

/-- With the trivial noise `N = δ_0` the noisy score is the entropy: `h_{δ_0}(p) = H(p)`. -/
lemma noiseScore_pointLaw_zero (p : G → ℝ) : noiseScore (pointLaw 0) p = entropy p := by
  unfold noiseScore
  rw [lawConv_pointLaw_zero, entropy_pointLaw, sub_zero]

end Group

end LeanProofs.Entropy
