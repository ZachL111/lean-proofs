import LeanProofs.Standalone.NonuniformCrootSisask.StatementsMain
import LeanProofs.Common.Fourier
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The bilinear form `⟨f, Q * g⟩` of a symmetric PSD distribution

Used in Theorem 2 (source lines 432-436: "Because `Q` is symmetric PSD, the bilinear form
`(f, g) ↦ ⟨f, Q * g⟩` is symmetric and positive semidefinite on `ℝ^G`"). Positivity is proved with the Fourier
inversion formula of `LeanProofs/Common/Fourier.lean` (`ft_inversion`), Cauchy-Schwarz by the discriminant.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The bilinear form `⟨f, Q * g⟩ = ∑ₓ f(x) (Q * g)(x)`. -/
noncomputable def bil (Q f g : G → ℝ) : ℝ := ∑ x, f x * conv Q g x

lemma corr_eq_bil (Q h : G → ℝ) : corr Q h = bil Q h h := rfl

lemma bil_eq (Q f g : G → ℝ) : bil Q f g = ∑ x, ∑ z, f x * g z * Q (x - z) := by
  unfold bil conv
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun y => by simp [Equiv.subLeft]; ring)

lemma bil_sum_left {ι : Type*} (Q : G → ℝ) (s : Finset ι) (F : ι → G → ℝ) (g : G → ℝ) :
    bil Q (fun x => ∑ j ∈ s, F j x) g = ∑ j ∈ s, bil Q (F j) g := by
  unfold bil
  simp_rw [sum_mul]
  exact sum_comm

lemma bil_sum_right {ι : Type*} (Q : G → ℝ) (s : Finset ι) (f : G → ℝ) (F : ι → G → ℝ) :
    bil Q f (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, bil Q f (F j) := by
  simp only [bil_eq]
  simp_rw [mul_sum, sum_mul]
  calc _ = ∑ x, ∑ j ∈ s, ∑ z, f x * F j z * Q (x - z) := sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma bil_smul (Q f g : G → ℝ) (a b : ℝ) :
    bil Q (fun x => a * f x) (fun x => b * g x) = a * b * bil Q f g := by
  simp only [bil_eq, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

lemma bil_mono {Q f f' g g' : G → ℝ} (hQ : ∀ x, 0 ≤ Q x) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hff : ∀ x, f x ≤ f' x) (hgg : ∀ x, g x ≤ g' x) : bil Q f g ≤ bil Q f' g' := by
  simp only [bil_eq]
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  have h1 : f x * g z ≤ f' x * g' z := mul_le_mul (hff x) (hgg z) (hg z) ((hf x).trans (hff x))
  exact mul_le_mul_of_nonneg_right h1 (hQ _)

lemma bil_nonneg_of_nonneg {Q f g : G → ℝ} (hQ : ∀ x, 0 ≤ Q x) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ bil Q f g := by
  simp only [bil_eq]
  exact sum_nonneg fun x _ => sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hf x) (hg z)) (hQ _)

lemma bil_comm {Q : G → ℝ} (hQ : ∀ x, Q (-x) = Q x) (f g : G → ℝ) : bil Q f g = bil Q g f := by
  simp only [bil_eq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  rw [← hQ (z - x), neg_sub]
  ring

/-- `|conv Q g| ≤ max g` for a probability distribution `Q` and `g ≤ c`. -/
lemma conv_le_of_le {Q g : G → ℝ} (hQ : IsProbDist Q) {c : ℝ} (hg : ∀ x, g x ≤ c) (x : G) :
    conv Q g x ≤ c := by
  unfold conv
  calc ∑ y, Q y * g (x - y) ≤ ∑ y, Q y * c :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg _) (hQ.1 y)
    _ = c := by rw [← sum_mul, hQ.2, one_mul]

lemma sum_sub_eq_one {Q : G → ℝ} (hQ : IsProbDist Q) (x : G) : ∑ z, Q (x - z) = 1 := by
  rw [← hQ.2]
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun z => by simp [Equiv.subLeft])

lemma sum_sub_right_eq_one {Q : G → ℝ} (hQ : IsProbDist Q) (z : G) : ∑ x, Q (x - z) = 1 := by
  rw [← hQ.2]
  exact Fintype.sum_equiv (Equiv.subRight z) _ _ (fun x => by simp [Equiv.subRight])

/-- `⟨f, Q * f⟩ ≤ ‖f‖₂²` for a probability distribution `Q`. -/
lemma bil_self_le {Q : G → ℝ} (hQ : IsProbDist Q) (f : G → ℝ) : bil Q f f ≤ ∑ x, f x ^ 2 := by
  rw [bil_eq]
  have key : ∀ x z, f x * f z * Q (x - z) ≤ (f x ^ 2 * Q (x - z) + f z ^ 2 * Q (x - z)) / 2 := by
    intro x z
    have h1 : f x * f z ≤ (f x ^ 2 + f z ^ 2) / 2 := by nlinarith [sq_nonneg (f x - f z)]
    nlinarith [hQ.1 (x - z)]
  have e1 : ∑ x, ∑ z, f x ^ 2 * Q (x - z) = ∑ x, f x ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, sum_sub_eq_one hQ, mul_one]
  have e2 : ∑ x, ∑ z, f z ^ 2 * Q (x - z) = ∑ z, f z ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum, sum_sub_right_eq_one hQ, mul_one]
  calc ∑ x, ∑ z, f x * f z * Q (x - z)
      ≤ ∑ x, ∑ z, (f x ^ 2 * Q (x - z) + f z ^ 2 * Q (x - z)) / 2 :=
        sum_le_sum fun x _ => sum_le_sum fun z _ => key x z
    _ = (∑ x, ∑ z, f x ^ 2 * Q (x - z) + ∑ x, ∑ z, f z ^ 2 * Q (x - z)) / 2 := by
        simp only [← sum_div, ← sum_add_distrib]
    _ = ∑ x, f x ^ 2 := by rw [e1, e2]; ring

end LeanProofs.Standalone.NonuniformCrootSisask
