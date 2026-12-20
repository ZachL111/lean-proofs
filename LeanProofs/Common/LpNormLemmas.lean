import LeanProofs.Common.FourierNorms

/-!
# More on `L^p` norms under the uniform probability measure

Used by the sampling argument of `repeated-smoothing` Lemma 5 and `replica-permutation` Lemma 2.5:
translation invariance, Minkowski's inequality, even exponents, and the Hölder step
`|𝔼 f D| ≤ (e^a/β)^{1/p} ‖D‖_p` for a subdensity `f` with `βf ≤ e^a` (RS line 619, RP line 693).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem expect_comp_add (h : G → ℝ) (z : G) : 𝔼 x, h (x + z) = 𝔼 x, h x :=
  Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ => rfl)

theorem lpNorm_comp_add (p : ℝ) (f : G → ℝ) (z : G) :
    lpNorm p (fun x => f (x + z)) = lpNorm p f := by
  unfold lpNorm; rw [expect_comp_add (fun x => |f x| ^ p) z]

theorem lpNorm_sub_comm (p : ℝ) (f g : G → ℝ) :
    lpNorm p (fun x => f x - g x) = lpNorm p (fun x => g x - f x) := by
  unfold lpNorm; simp_rw [abs_sub_comm]

theorem lpNorm_eq_div (p : ℝ) (f : G → ℝ) :
    lpNorm p f = (∑ x, |f x| ^ p) ^ (1 / p) / (Fintype.card G : ℝ) ^ (1 / p) := by
  unfold lpNorm
  rw [expect_eq_sum_div_card', ← Finset.sum_div,
    Real.div_rpow (Finset.sum_nonneg (fun x _ => Real.rpow_nonneg (abs_nonneg _) _))
      card_pos_real.le, one_div]

/-- Minkowski's inequality. -/
theorem lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (f g : G → ℝ) :
    lpNorm p (fun x => f x + g x) ≤ lpNorm p f + lpNorm p g := by
  rw [lpNorm_eq_div, lpNorm_eq_div p f, lpNorm_eq_div p g, ← add_div]
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos card_pos_real _
  exact (div_le_div_iff_of_pos_right hpos).2 (Real.Lp_add_le univ f g hp)

theorem lpNorm_sub_le_add {p : ℝ} (hp : 1 ≤ p) (f g h : G → ℝ) :
    lpNorm p (fun x => f x - h x) ≤
      lpNorm p (fun x => f x - g x) + lpNorm p (fun x => g x - h x) := by
  have := lpNorm_add_le hp (fun x => f x - g x) (fun x => g x - h x)
  simpa using this

theorem rpow_abs_even (x : ℝ) (n : ℕ) : |x| ^ ((2 * n : ℕ) : ℝ) = x ^ (2 * n) := by
  rw [Real.rpow_natCast, Even.pow_abs (even_two_mul n)]

theorem lpNorm_even_eq (n : ℕ) (f : G → ℝ) :
    lpNorm ((2 * n : ℕ) : ℝ) f = (𝔼 x, f x ^ (2 * n)) ^ (((2 * n : ℕ) : ℝ))⁻¹ := by
  unfold lpNorm; simp_rw [rpow_abs_even]

/-- An even moment bound gives a norm bound. -/
theorem lpNorm_even_le {n : ℕ} (hn : 1 ≤ n) {f : G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : 𝔼 x, f x ^ (2 * n) ≤ c ^ (2 * n)) : lpNorm ((2 * n : ℕ) : ℝ) f ≤ c := by
  rw [lpNorm_even_eq]
  have h0 : 0 ≤ 𝔼 x, f x ^ (2 * n) :=
    Finset.expect_nonneg (fun x _ => Even.pow_nonneg (even_two_mul n) _)
  have hp : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have : 0 < 2 * n := by omega
    exact_mod_cast this
  calc (𝔼 x, f x ^ (2 * n)) ^ (((2 * n : ℕ) : ℝ))⁻¹
      ≤ (c ^ (2 * n)) ^ (((2 * n : ℕ) : ℝ))⁻¹ := Real.rpow_le_rpow h0 h (inv_nonneg.2 hp.le)
    _ = c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- The Hölder step: for a subdensity `f` with `βf ≤ e^a` and `p > 1`,
`|𝔼 f D| ≤ (e^a/β)^{1/p} ‖D‖_p` (this is `‖f‖_{p/(p-1)} ≤ (e^a/β)^{1/p}` combined with Hölder). -/
theorem abs_expect_mul_le_lpNorm {f D : G → ℝ} {β a : ℝ} (hβ : 0 < β) (hf : IsSubdensity f)
    (hfa : ∀ x, β * f x ≤ Real.exp a) {p : ℝ} (hp : 1 < p) :
    |𝔼 x, f x * D x| ≤ (Real.exp a / β) ^ (1 / p) * lpNorm p D := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  have h1 := holder_weighted f D (fun _ => 1) hf.1 hpq
  simp only [mul_one, abs_one, Real.one_rpow] at h1
  have hE0 : 0 ≤ 𝔼 x, f x := Finset.expect_nonneg (fun x _ => hf.1 x)
  have h2 : (𝔼 x, f x) ^ (1 / p.conjExponent) ≤ 1 :=
    Real.rpow_le_one hE0 hf.2 (by positivity)
  have hfle : ∀ x, f x ≤ Real.exp a / β := fun x => by
    rw [le_div_iff₀ hβ, mul_comm]; exact hfa x
  have h3 : 𝔼 x, f x * |D x| ^ p ≤ Real.exp a / β * 𝔼 x, |D x| ^ p := by
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect (fun x _ =>
      mul_le_mul_of_nonneg_right (hfle x) (Real.rpow_nonneg (abs_nonneg _) _))
  have hA0 : 0 ≤ 𝔼 x, f x * |D x| ^ p :=
    Finset.expect_nonneg (fun x _ => mul_nonneg (hf.1 x) (Real.rpow_nonneg (abs_nonneg _) _))
  have hB0 : 0 ≤ (𝔼 x, f x * |D x| ^ p) ^ (1 / p) := Real.rpow_nonneg hA0 _
  calc |𝔼 x, f x * D x| ≤ 𝔼 x, |f x * D x| := Finset.abs_expect_le _ _
    _ = 𝔼 x, f x * |D x| := by
        refine Finset.expect_congr rfl (fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (hf.1 x)]
    _ ≤ (𝔼 x, f x * |D x| ^ p) ^ (1 / p) * (𝔼 x, f x) ^ (1 / p.conjExponent) := h1
    _ ≤ (𝔼 x, f x * |D x| ^ p) ^ (1 / p) * 1 := mul_le_mul_of_nonneg_left h2 hB0
    _ ≤ (Real.exp a / β * 𝔼 x, |D x| ^ p) ^ (1 / p) := by
        rw [mul_one]; exact Real.rpow_le_rpow hA0 h3 (by positivity)
    _ = (Real.exp a / β) ^ (1 / p) * lpNorm p D := by
        unfold lpNorm
        rw [Real.mul_rpow (by positivity)
          (Finset.expect_nonneg (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)), one_div]

end LeanProofs.FinAnalysis
