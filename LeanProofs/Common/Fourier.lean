import LeanProofs.Common.BohrAnalysis
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality


open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Orthogonality of characters, averaged over `G`. -/
theorem expect_char_mul_conj (ψ χ : AddChar G ℂ) :
    𝔼 x, ψ x * conj (χ x) = if ψ = χ then 1 else 0 := by
  have h := AddChar.wInner_cWeight_eq_boole χ ψ
  rw [RCLike.wInner_cWeight_eq_expect] at h
  simp only [RCLike.inner_apply] at h
  rw [show (if ψ = χ then (1 : ℂ) else 0) = if χ = ψ then 1 else 0 by
    by_cases hc : ψ = χ <;> simp [hc, eq_comm]]
  rw [← h]

/-- Orthogonality of characters, summed over the dual group. -/
theorem sum_char_mul_conj [DecidableEq G] (x y : G) :
    ∑ χ : AddChar G ℂ, χ x * conj (χ y) = if x = y then (Fintype.card G : ℂ) else 0 := by
  classical
  have : ∀ χ : AddChar G ℂ, χ x * conj (χ y) = χ (x - y) := fun χ => by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp_rw [this]
  rw [AddChar.sum_apply_eq_ite]
  simp [sub_eq_zero]

theorem conj_char_mul_char (χ : AddChar G ℂ) (x : G) : conj (χ x) * χ x = 1 := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

theorem card_ne_zero_complex : (Fintype.card G : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

/-- Pointwise inversion against a sum over the dual group: `𝔼_y h(y) ∑_χ χ(x) conj χ(y) = h(x)`. -/
theorem expect_mul_sum_char (h : G → ℂ) (x : G) :
    𝔼 y, h y * ∑ χ : AddChar G ℂ, χ x * conj (χ y) = h x := by
  classical
  simp_rw [sum_char_mul_conj]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp


/-- `conj (f̂(χ)) = 𝔼_x f(x) χ(x)` for real `f`. -/
theorem conj_ft (f : G → ℝ) (χ : AddChar G ℂ) : conj (ft f χ) = 𝔼 x, (f x : ℂ) * χ x := by
  unfold ft
  rw [map_expect (starRingEnd ℂ)]
  refine Finset.expect_congr rfl fun x _ => ?_
  simp

/-- The convolution rule `(f * g)^ = f̂ ĝ` (`repeated-smoothing` line 156). -/
theorem ft_conv (f g : G → ℝ) (χ : AddChar G ℂ) : ft (conv f g) χ = ft f χ * ft g χ := by
  unfold ft conv
  calc 𝔼 x, ((𝔼 y, f y * g (x - y) : ℝ) : ℂ) * conj (χ x)
      = 𝔼 x, 𝔼 y, (f y : ℂ) * g (x - y) * conj (χ x) := by
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [Complex.ofReal_expect, Finset.expect_mul]
        push_cast; rfl
    _ = 𝔼 y, 𝔼 x, (f y : ℂ) * g (x - y) * conj (χ x) := Finset.expect_comm _ _ _
    _ = 𝔼 y, 𝔼 z, ((f y : ℂ) * conj (χ y)) * ((g z : ℂ) * conj (χ z)) := by
        refine Finset.expect_congr rfl fun y _ => ?_
        refine Fintype.expect_equiv (Equiv.subRight y) _ _ fun x => ?_
        simp only [Equiv.subRight_apply]
        have hx : χ x = χ y * χ (x - y) := by
          rw [← AddChar.map_add_eq_mul, add_sub_cancel]
        rw [hx, map_mul]; ring
    _ = (𝔼 y, (f y : ℂ) * conj (χ y)) * 𝔼 z, (g z : ℂ) * conj (χ z) := by
        rw [Finset.expect_mul_expect]

/-- The correlation rule `(f ∘ g)^ = conj(f̂) ĝ` for real `f, g` (`repeated-smoothing` line 156). -/
theorem ft_corr (f g : G → ℝ) (χ : AddChar G ℂ) : ft (corr f g) χ = conj (ft f χ) * ft g χ := by
  rw [conj_ft]
  unfold ft corr
  calc 𝔼 x, ((𝔼 y, f y * g (y + x) : ℝ) : ℂ) * conj (χ x)
      = 𝔼 x, 𝔼 y, (f y : ℂ) * g (y + x) * conj (χ x) := by
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [Complex.ofReal_expect, Finset.expect_mul]
        push_cast; rfl
    _ = 𝔼 y, 𝔼 x, (f y : ℂ) * g (y + x) * conj (χ x) := Finset.expect_comm _ _ _
    _ = 𝔼 y, 𝔼 z, ((f y : ℂ) * χ y) * ((g z : ℂ) * conj (χ z)) := by
        refine Finset.expect_congr rfl fun y _ => ?_
        refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => ?_
        simp only [Equiv.coe_addLeft]
        have h1 : conj (χ (y + x)) = conj (χ y) * conj (χ x) := by
          rw [AddChar.map_add_eq_mul, map_mul]
        have h2 : χ y * conj (χ y) = 1 := by rw [mul_comm]; exact conj_char_mul_char χ y
        rw [h1]
        linear_combination (-(f y : ℂ) * g (y + x) * conj (χ x)) * h2
    _ = (𝔼 y, (f y : ℂ) * χ y) * 𝔼 z, (g z : ℂ) * conj (χ z) := by
        rw [Finset.expect_mul_expect]

/-- Fourier inversion `f(x) = ∑_χ f̂(χ) χ(x)` (dual sums use counting measure). -/
theorem ft_inversion (f : G → ℝ) (x : G) : (f x : ℂ) = ∑ χ : AddChar G ℂ, ft f χ * χ x := by
  unfold ft
  calc (f x : ℂ) = 𝔼 y, (f y : ℂ) * ∑ χ : AddChar G ℂ, χ x * conj (χ y) :=
        (expect_mul_sum_char (fun y => (f y : ℂ)) x).symm
    _ = 𝔼 y, ∑ χ : AddChar G ℂ, (f y : ℂ) * conj (χ y) * χ x := by
        refine Finset.expect_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by ring
    _ = ∑ χ : AddChar G ℂ, 𝔼 y, (f y : ℂ) * conj (χ y) * χ x := Finset.expect_sum_comm _ _ _
    _ = ∑ χ : AddChar G ℂ, (𝔼 y, (f y : ℂ) * conj (χ y)) * χ x := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.expect_mul]

/-- Parseval, polarised: `𝔼 f g = ∑_χ f̂(χ) conj(ĝ(χ))` for real `f, g`. -/
theorem expect_mul_eq_sum_ft (f g : G → ℝ) :
    ((𝔼 x, f x * g x : ℝ) : ℂ) = ∑ χ : AddChar G ℂ, ft f χ * conj (ft g χ) := by
  simp_rw [conj_ft]
  calc ((𝔼 x, f x * g x : ℝ) : ℂ) = 𝔼 x, (g x : ℂ) * (f x : ℂ) := by
        rw [Complex.ofReal_expect]
        refine Finset.expect_congr rfl fun x _ => ?_
        push_cast; ring
    _ = 𝔼 x, (g x : ℂ) * ∑ χ : AddChar G ℂ, ft f χ * χ x := by
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [← ft_inversion]
    _ = 𝔼 x, ∑ χ : AddChar G ℂ, ft f χ * ((g x : ℂ) * χ x) := by
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by ring
    _ = ∑ χ : AddChar G ℂ, 𝔼 x, ft f χ * ((g x : ℂ) * χ x) := Finset.expect_sum_comm _ _ _
    _ = ∑ χ : AddChar G ℂ, ft f χ * 𝔼 x, (g x : ℂ) * χ x := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.mul_expect]

/-- Parseval `𝔼 f^2 = ∑_χ |f̂(χ)|^2` (`repeated-smoothing` line 156; dual sums use counting measure). -/
theorem parseval (f : G → ℝ) : l2sq f = ∑ χ : AddChar G ℂ, ‖ft f χ‖ ^ 2 := by
  have h := expect_mul_eq_sum_ft f f
  simp_rw [Complex.mul_conj'] at h
  unfold l2sq
  have h' : ((𝔼 x, f x ^ 2 : ℝ) : ℂ) = ((∑ χ : AddChar G ℂ, ‖ft f χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (fun x => f x ^ 2) = fun x => f x * f x from funext fun x => sq (f x), h]
    push_cast; rfl
  exact_mod_cast h'


/-! ## Basic properties of `ft` (for the local spectrum argument, `repeated-smoothing` lines 201-235) -/

theorem ft_add (f g : G → ℝ) (χ : AddChar G ℂ) : ft (f + g) χ = ft f χ + ft g χ := by
  unfold ft
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun x _ => by push_cast [Pi.add_apply]; ring

theorem ft_sub (f g : G → ℝ) (χ : AddChar G ℂ) : ft (f - g) χ = ft f χ - ft g χ := by
  unfold ft
  rw [← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun x _ => by push_cast [Pi.sub_apply]; ring

theorem ft_smul (c : ℝ) (f : G → ℝ) (χ : AddChar G ℂ) : ft (c • f) χ = c * ft f χ := by
  unfold ft
  rw [Finset.mul_expect]
  exact Finset.expect_congr rfl fun x _ => by push_cast [Pi.smul_apply, smul_eq_mul]; ring

/-- At the trivial character, `f̂(0) = 𝔼 f`. -/
theorem ft_zero_char (f : G → ℝ) : ft f 0 = ((𝔼 x, f x : ℝ) : ℂ) := by
  unfold ft
  rw [Complex.ofReal_expect]
  exact Finset.expect_congr rfl fun x _ => by simp

/-- `|f̂(χ)| ≤ ‖f‖_1`. -/
theorem norm_ft_le (f : G → ℝ) (χ : AddChar G ℂ) : ‖ft f χ‖ ≤ 𝔼 x, |f x| := by
  unfold ft
  refine (RCLike.norm_expect_le (K := ℝ)).trans (le_of_eq (Finset.expect_congr rfl fun x _ => ?_))
  rw [norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- `|q̂(χ)| ≤ 1` for a density `q`. -/
theorem norm_ft_le_one {q : G → ℝ} (hq : IsDensity q) (χ : AddChar G ℂ) : ‖ft q χ‖ ≤ 1 := by
  refine (norm_ft_le q χ).trans (le_of_eq ?_)
  rw [← hq.2]
  exact Finset.expect_congr rfl fun x _ => abs_of_nonneg (hq.1 x)

/-- Translation: `(f(· + y))^(χ) = χ(y) f̂(χ)`. -/
theorem ft_translate (f : G → ℝ) (y : G) (χ : AddChar G ℂ) :
    ft (fun x => f (x + y)) χ = χ y * ft f χ := by
  unfold ft
  rw [Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight y) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [AddChar.map_add_eq_mul, map_mul]
  have h := conj_char_mul_char χ y
  linear_combination (-(f (x + y) : ℂ) * conj (χ x)) * h

/-- For real `f`, `f̂(χ⁻¹) = conj(f̂(χ))`. -/
theorem ft_inv_char (f : G → ℝ) (χ : AddChar G ℂ) : ft f χ⁻¹ = conj (ft f χ) := by
  rw [conj_ft]
  unfold ft
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [AddChar.inv_apply', AddChar.inv_apply_eq_conj, Complex.conj_conj]

/-- `|1 - χ(y)| |f̂(χ)| ≤ ‖f(· + y) - f‖_1` (`repeated-smoothing` line 230). -/
theorem norm_one_sub_char_mul_norm_ft_le (f : G → ℝ) (y : G) (χ : AddChar G ℂ) :
    ‖1 - χ y‖ * ‖ft f χ‖ ≤ 𝔼 x, |f (x + y) - f x| := by
  have h : ft ((fun x => f (x + y)) - f) χ = (χ y - 1) * ft f χ := by
    rw [ft_sub, ft_translate]; ring
  rw [← norm_neg (1 - χ y), neg_sub, ← norm_mul, ← h]
  exact norm_ft_le _ χ

end LeanProofs.FinAnalysis
