import LeanProofs.Standalone.NonuniformCrootSisask.PSDForm

/-!
# Positivity and Cauchy-Schwarz for `⟨f, Q * g⟩` when `Q` is symmetric PSD

`⟨f, Q * f⟩ = ∑_χ Q̂(χ)/N · |∑ₓ f(x) χ(x)|² ≥ 0` by Fourier inversion, hence Cauchy-Schwarz; and
`Q(0) ≥ 1/N` (source lines 196-200).
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset ComplexConjugate
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- For a symmetric PSD `Q`, the normalized transform `ft Q χ = Q̂(χ)/N` is the real number
`(Q̂ χ).re / N`. -/
lemma ft_eq_real {Q : G → ℝ} (hQ : IsSymmPSD Q) (χ : AddChar G ℂ) :
    LeanProofs.FinAnalysis.ft Q χ = (((fourier Q χ).re / (Fintype.card G : ℝ) : ℝ) : ℂ) := by
  unfold LeanProofs.FinAnalysis.ft
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  have h : (∑ x, (Q x : ℂ) * conj (χ x)) = fourier Q χ := rfl
  rw [h]
  apply Complex.ext
  · simp [Complex.div_natCast_re]
  · simp [Complex.div_natCast_im, (hQ.2 χ).1]

lemma ft_re_nonneg {Q : G → ℝ} (hQ : IsSymmPSD Q) (χ : AddChar G ℂ) :
    0 ≤ (fourier Q χ).re / (Fintype.card G : ℝ) :=
  div_nonneg (hQ.2 χ).2 (by positivity)

lemma bil_self_eq {Q : G → ℝ} (hQ : IsSymmPSD Q) (f : G → ℝ) :
    bil Q f f = ∑ χ : AddChar G ℂ, (fourier Q χ).re / (Fintype.card G : ℝ) *
      Complex.normSq (∑ x, (f x : ℂ) * χ x) := by
  classical
  set S : AddChar G ℂ → ℂ := fun χ => ∑ x, (f x : ℂ) * χ x with hSdef
  have hchar : ∀ (χ : AddChar G ℂ) (x z : G), χ (x - z) = χ x * conj (χ z) := by
    intro χ x z
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have hS : ∀ χ : AddChar G ℂ, S χ * conj (S χ) =
      ∑ x, ∑ z, (f x : ℂ) * (f z : ℂ) * (χ x * conj (χ z)) := by
    intro χ
    simp only [hSdef, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
  have key : ((bil Q f f : ℝ) : ℂ) = ∑ χ : AddChar G ℂ, LeanProofs.FinAnalysis.ft Q χ * (S χ * conj (S χ)) := by
    calc ((bil Q f f : ℝ) : ℂ) = ∑ x, ∑ z, (f x : ℂ) * (f z : ℂ) * ((Q (x - z) : ℝ) : ℂ) := by
          rw [bil_eq]; push_cast; rfl
      _ = ∑ x, ∑ z, (f x : ℂ) * (f z : ℂ) *
            ∑ χ : AddChar G ℂ, LeanProofs.FinAnalysis.ft Q χ * χ (x - z) := by
          simp_rw [← LeanProofs.FinAnalysis.ft_inversion]
      _ = ∑ x, ∑ z, ∑ χ : AddChar G ℂ,
            LeanProofs.FinAnalysis.ft Q χ * ((f x : ℂ) * (f z : ℂ) * (χ x * conj (χ z))) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun χ _ => by rw [hchar]; ring
      _ = ∑ x, ∑ χ : AddChar G ℂ, ∑ z,
            LeanProofs.FinAnalysis.ft Q χ * ((f x : ℂ) * (f z : ℂ) * (χ x * conj (χ z))) :=
          sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ χ : AddChar G ℂ, ∑ x, ∑ z,
            LeanProofs.FinAnalysis.ft Q χ * ((f x : ℂ) * (f z : ℂ) * (χ x * conj (χ z))) :=
          Finset.sum_comm
      _ = ∑ χ : AddChar G ℂ, LeanProofs.FinAnalysis.ft Q χ * (S χ * conj (S χ)) := by
          refine sum_congr rfl fun χ _ => ?_
          rw [hS, mul_sum]
          exact sum_congr rfl fun x _ => by rw [mul_sum]
  have key2 : ∑ χ : AddChar G ℂ, LeanProofs.FinAnalysis.ft Q χ * (S χ * conj (S χ)) =
      ((∑ χ : AddChar G ℂ, (fourier Q χ).re / (Fintype.card G : ℝ) * Complex.normSq (S χ) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun χ _ => ?_
    rw [ft_eq_real hQ, Complex.mul_conj]
    push_cast
    ring
  exact_mod_cast key.trans key2

lemma bil_self_nonneg {Q : G → ℝ} (hQ : IsSymmPSD Q) (f : G → ℝ) : 0 ≤ bil Q f f := by
  rw [bil_self_eq hQ]
  exact sum_nonneg fun χ _ => mul_nonneg (ft_re_nonneg hQ χ) (Complex.normSq_nonneg _)

/-- Cauchy-Schwarz for the symmetric positive semidefinite form `⟨f, Q * g⟩`. -/
lemma bil_sq_le {Q : G → ℝ} (hQ : IsSymmPSD Q) (f g : G → ℝ) :
    bil Q f g ^ 2 ≤ bil Q f f * bil Q g g := by
  have hc := bil_comm hQ.1 f g
  have hexp : ∀ t : ℝ, bil Q (fun x => f x + t * g x) (fun x => f x + t * g x) =
      bil Q g g * (t * t) + 2 * bil Q f g * t + bil Q f f := by
    intro t
    have : bil Q (fun x => f x + t * g x) (fun x => f x + t * g x) =
        bil Q f f + t * bil Q f g + t * bil Q g f + t * t * bil Q g g := by
      simp only [bil_eq, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
    rw [this, ← hc]; ring
  have hd := discrim_le_zero (fun t => (hexp t) ▸ bil_self_nonneg hQ (fun x => f x + t * g x))
  unfold discrim at hd
  nlinarith

/-- `Q(0) ≥ 1/N` for a symmetric PSD probability distribution. -/
lemma one_div_card_le_Q_zero {Q : G → ℝ} (hQp : IsProbDist Q) (hQ : IsSymmPSD Q) :
    1 / (Fintype.card G : ℝ) ≤ Q 0 := by
  classical
  have hinv := LeanProofs.FinAnalysis.ft_inversion Q 0
  simp only [AddChar.map_zero_eq_one, mul_one] at hinv
  have hre : Q 0 = ∑ χ : AddChar G ℂ, (fourier Q χ).re / (Fintype.card G : ℝ) := by
    have : ((Q 0 : ℝ) : ℂ) = ((∑ χ : AddChar G ℂ, (fourier Q χ).re / (Fintype.card G : ℝ) : ℝ) : ℂ) := by
      rw [hinv]; push_cast
      exact sum_congr rfl fun χ _ => by rw [ft_eq_real hQ]; push_cast; ring
    exact_mod_cast this
  have h0 : (fourier Q 0).re / (Fintype.card G : ℝ) = 1 / (Fintype.card G : ℝ) := by
    have := ft_eq_real hQ (0 : AddChar G ℂ)
    rw [LeanProofs.FinAnalysis.ft_zero_char] at this
    have h2 : (𝔼 x, Q x) = 1 / (Fintype.card G : ℝ) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hQp.2]
    rw [h2] at this
    exact_mod_cast this.symm
  rw [hre, ← h0]
  exact single_le_sum (f := fun χ : AddChar G ℂ => (fourier Q χ).re / (Fintype.card G : ℝ))
    (fun χ _ => ft_re_nonneg hQ χ) (mem_univ _)

end LeanProofs.Standalone.NonuniformCrootSisask
