import LeanProofs.Common.BohrBasic
import LeanProofs.Common.BohrAnalysisSanity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow


open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem expect_eq_sum_div_card' (h : G → ℝ) :
    𝔼 x, h x = ∑ x, h x / (Fintype.card G : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]

/-- Jensen's inequality for `t ↦ t^p`, `p ≥ 1`, under a density `w`:
`(𝔼 w z)^p ≤ 𝔼 w z^p` for `z ≥ 0`. -/
theorem rpow_expect_mul_le (w z : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : 𝔼 x, w x = 1)
    (hz : ∀ x, 0 ≤ z x) {p : ℝ} (hp : 1 ≤ p) :
    (𝔼 x, w x * z x) ^ p ≤ 𝔼 x, w x * z x ^ p := by
  have hn : (0 : ℝ) < Fintype.card G := card_pos_real
  have key := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset G)
    (fun x => w x / (Fintype.card G : ℝ)) z (fun x _ => div_nonneg (hw x) hn.le)
    (by rw [← expect_eq_sum_div_card', hw1]) (fun x _ => hz x) hp
  have h1 : 𝔼 x, w x * z x = ∑ x, w x / (Fintype.card G : ℝ) * z x := by
    rw [expect_eq_sum_div_card']; exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : 𝔼 x, w x * z x ^ p = ∑ x, w x / (Fintype.card G : ℝ) * z x ^ p := by
    rw [expect_eq_sum_div_card']; exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]; exact key

omit [AddCommGroup G] in
theorem lpNorm_nonneg (p : ℝ) (f : G → ℝ) : 0 ≤ lpNorm p f := by
  unfold lpNorm
  exact Real.rpow_nonneg (Finset.expect_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _) _

/-- **Young's inequality for a density**: `‖f * q‖_p ≤ ‖f‖_p` for `p ≥ 1` and a density `q`
("Convolution with a density contracts every `L^p` norm for `p ≥ 1`", `repeated-smoothing` line 158).
The case `p = ∞` is `supNorm_conv_le` in `ConvAssoc.lean`. -/
theorem lpNorm_conv_le (f : G → ℝ) {q : G → ℝ} (hq : IsDensity q) {p : ℝ} (hp : 1 ≤ p) :
    lpNorm p (conv f q) ≤ lpNorm p f := by
  unfold lpNorm
  refine Real.rpow_le_rpow (Finset.expect_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
    (inv_nonneg.2 (by linarith))
  have pt : ∀ x, |conv f q x| ^ p ≤ 𝔼 y, q y * |f (x - y)| ^ p := by
    intro x
    have h1 : |conv f q x| ≤ 𝔼 y, q y * |f (x - y)| := by
      rw [conv_comm]
      unfold conv
      refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun y _ => ?_)
      rw [abs_mul, abs_of_nonneg (hq.1 y)]
    calc |conv f q x| ^ p ≤ (𝔼 y, q y * |f (x - y)|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
      _ ≤ 𝔼 y, q y * |f (x - y)| ^ p :=
          rpow_expect_mul_le q (fun y => |f (x - y)|) hq.1 hq.2 (fun y => abs_nonneg _) hp
  calc 𝔼 x, |conv f q x| ^ p ≤ 𝔼 x, 𝔼 y, q y * |f (x - y)| ^ p :=
        Finset.expect_le_expect fun x _ => pt x
    _ = 𝔼 y, 𝔼 x, q y * |f (x - y)| ^ p := Finset.expect_comm _ _ _
    _ = 𝔼 y, q y * 𝔼 x, |f x| ^ p := by
        refine Finset.expect_congr rfl fun y _ => ?_
        rw [Finset.mul_expect]
        exact Fintype.expect_equiv (Equiv.subRight y) _ _ fun x => rfl
    _ = 𝔼 x, |f x| ^ p := by rw [← Finset.expect_mul, hq.2, one_mul]

/-- **Hölder's inequality** with a nonnegative weight `w`:
`𝔼 w |f g| ≤ (𝔼 w |f|^p)^(1/p) (𝔼 w |g|^q)^(1/q)` for conjugate exponents `1/p + 1/q = 1`. -/
theorem holder_weighted (w f g : G → ℝ) (hw : ∀ x, 0 ≤ w x) {p q : ℝ} (hpq : p.HolderConjugate q) :
    𝔼 x, w x * |f x * g x| ≤
      (𝔼 x, w x * |f x| ^ p) ^ (1 / p) * (𝔼 x, w x * |g x| ^ q) ^ (1 / q) := by
  have hn : (0 : ℝ) < Fintype.card G := card_pos_real
  set v : G → ℝ := fun x => w x / (Fintype.card G : ℝ) with hv
  have hv0 : ∀ x, 0 ≤ v x := fun x => div_nonneg (hw x) hn.le
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have key := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset G) hpq
    (f := fun x => v x ^ (1 / p) * |f x|) (g := fun x => v x ^ (1 / q) * |g x|)
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hv0 x) _) (abs_nonneg _))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hv0 x) _) (abs_nonneg _))
  have e1 : ∀ x, v x ^ (1 / p) * |f x| * (v x ^ (1 / q) * |g x|) = v x * |f x * g x| := by
    intro x
    have hsum : 1 / p + 1 / q = 1 := by rw [one_div, one_div, hpq.inv_add_inv_eq_one]
    have : v x ^ (1 / p) * v x ^ (1 / q) = v x := by
      rw [← Real.rpow_add' (hv0 x) (by rw [hsum]; exact one_ne_zero), hsum, Real.rpow_one]
    rw [abs_mul]
    calc v x ^ (1 / p) * |f x| * (v x ^ (1 / q) * |g x|)
        = (v x ^ (1 / p) * v x ^ (1 / q)) * (|f x| * |g x|) := by ring
      _ = v x * (|f x| * |g x|) := by rw [this]
  have e2 : ∀ (r : ℝ) (h : G → ℝ), 0 < r → ∀ x, (v x ^ (1 / r) * |h x|) ^ r = v x * |h x| ^ r := by
    intro r h hr x
    rw [Real.mul_rpow (Real.rpow_nonneg (hv0 x) _) (abs_nonneg _), ← Real.rpow_mul (hv0 x),
      one_div_mul_cancel hr.ne', Real.rpow_one]
  simp only [e1, e2 p f hp0, e2 q g hq0] at key
  have hc : ∀ h : G → ℝ, 𝔼 x, w x * h x = ∑ x, v x * h x := fun h => by
    rw [expect_eq_sum_div_card']; exact Finset.sum_congr rfl fun x _ => by rw [hv]; ring
  rw [hc, hc, hc]; exact key

/-- **Hölder's inequality** under the uniform probability measure:
`𝔼 |f g| ≤ ‖f‖_p ‖g‖_q` for conjugate exponents. -/
theorem holder (f g : G → ℝ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    𝔼 x, |f x * g x| ≤ lpNorm p f * lpNorm q g := by
  have h := holder_weighted (fun _ => (1 : ℝ)) f g (fun _ => zero_le_one) hpq
  simp only [one_mul] at h
  unfold lpNorm
  rw [← one_div, ← one_div]
  exact h

/-- **Monotonicity of moment norms** under a density `w`: for `0 < p ≤ r`,
`(𝔼 w |f|^p)^(1/p) ≤ (𝔼 w |f|^r)^(1/r)`. -/
theorem moment_norm_mono (w f : G → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : 𝔼 x, w x = 1) {p r : ℝ}
    (hp : 0 < p) (hpr : p ≤ r) :
    (𝔼 x, w x * |f x| ^ p) ^ (1 / p) ≤ (𝔼 x, w x * |f x| ^ r) ^ (1 / r) := by
  have hr : 0 < r := hp.trans_le hpr
  have hA : 0 ≤ 𝔼 x, w x * |f x| ^ p :=
    Finset.expect_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hJ := rpow_expect_mul_le w (fun x => |f x| ^ p) hw hw1
    (fun x => Real.rpow_nonneg (abs_nonneg _) _) (p := r / p) (by rw [le_div_iff₀ hp]; linarith)
  have e : ∀ x, (|f x| ^ p) ^ (r / p) = |f x| ^ r := fun x => by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne']
  simp only [e] at hJ
  calc (𝔼 x, w x * |f x| ^ p) ^ (1 / p)
      = ((𝔼 x, w x * |f x| ^ p) ^ (r / p)) ^ (1 / r) := by
        rw [← Real.rpow_mul hA]; congr 1; field_simp
    _ ≤ (𝔼 x, w x * |f x| ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hA _) hJ (by positivity)

/-- **Monotonicity of `L^p` norms** under the uniform probability measure: `‖f‖_p ≤ ‖f‖_r` for
`0 < p ≤ r`. -/
theorem lpNorm_mono_exponent (f : G → ℝ) {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) :
    lpNorm p f ≤ lpNorm r f := by
  have h := moment_norm_mono (fun _ => (1 : ℝ)) f (fun _ => zero_le_one) (by simp) hp hpr
  simp only [one_mul] at h
  unfold lpNorm
  rw [← one_div, ← one_div]
  exact h

/-- `‖f‖_p ≤ ‖f‖_∞` for `p > 0`. -/
theorem lpNorm_le_supNorm (f : G → ℝ) {p : ℝ} (hp : 0 < p) : lpNorm p f ≤ supNorm f := by
  have hs : 0 ≤ supNorm f := (abs_nonneg _).trans (abs_le_supNorm f (Classical.arbitrary G))
  unfold lpNorm
  calc (𝔼 x, |f x| ^ p) ^ p⁻¹ ≤ (𝔼 _x : G, supNorm f ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (Finset.expect_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
          (Finset.expect_le_expect fun x _ =>
            Real.rpow_le_rpow (abs_nonneg _) (abs_le_supNorm f x) hp.le) (inv_nonneg.2 hp.le)
    _ = supNorm f := by
        rw [Finset.expect_const Finset.univ_nonempty, ← Real.rpow_mul hs, mul_inv_cancel₀ hp.ne', Real.rpow_one]

end LeanProofs.FinAnalysis
