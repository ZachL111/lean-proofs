import LeanProofs.Common.FourierNorms
import LeanProofs.Common.ConvAssoc
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# repeated-smoothing, Lemma 4: elementary facts about the second moment `β‖f*q‖₂²`

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`. These are the "standard inequalities" the
proof of Lemma 4 (lines 362-565) quotes without proof: `L²` contraction under convolution with a density
(line 158), positivity of convolution, Cauchy-Schwarz, and the bound `β‖f*q‖₂² ≤ β‖f‖_∞ 𝔼 f ≤ e^a`
(line 331).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `L²` contraction: `‖f*q‖₂² ≤ ‖f‖₂²` for a density `q` (line 158). -/
theorem l4_l2sq_conv_le (f : G → ℝ) {q : G → ℝ} (hq : IsDensity q) : l2sq (conv f q) ≤ l2sq f := by
  rw [l2sq_eq_lpNorm_two, l2sq_eq_lpNorm_two]
  exact pow_le_pow_left₀ (lpNorm_nonneg _ _) (lpNorm_conv_le f hq (by norm_num)) 2

omit [AddCommGroup G] in
theorem l4_l2sq_mono {u v : G → ℝ} (hu : ∀ x, 0 ≤ u x) (huv : ∀ x, u x ≤ v x) : l2sq u ≤ l2sq v :=
  Finset.expect_le_expect fun x _ => pow_le_pow_left₀ (hu x) (huv x) 2

omit [AddCommGroup G] in
theorem l4_l2sq_const_mul (c : ℝ) (u : G → ℝ) : l2sq (fun x => c * u x) = c ^ 2 * l2sq u := by
  unfold l2sq; rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun x _ => by ring

theorem l4_conv_const_mul (c : ℝ) (u θ : G → ℝ) (x : G) :
    conv (fun y => c * u y) θ x = c * conv u θ x := by
  unfold conv; rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun y _ => by ring

theorem l4_conv_mul_const (c : ℝ) (u θ : G → ℝ) (x : G) :
    conv u (fun y => c * θ y) x = c * conv u θ x := by
  unfold conv; rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun y _ => by ring

/-- Positivity of convolution for the second moment: `0 ≤ u ≤ c v` and `θ ≥ 0` give
`‖u*θ‖₂² ≤ c² ‖v*θ‖₂²`. -/
theorem l4_l2sq_conv_le_of_le {u v θ : G → ℝ} {c : ℝ} (hu : ∀ x, 0 ≤ u x) (hθ : ∀ x, 0 ≤ θ x)
    (huv : ∀ x, u x ≤ c * v x) : l2sq (conv u θ) ≤ c ^ 2 * l2sq (conv v θ) := by
  rw [← l4_l2sq_const_mul]
  refine l4_l2sq_mono (conv_nonneg hu hθ) fun x => ?_
  rw [← l4_conv_const_mul]
  exact conv_le_conv huv hθ x

/-- The same on the right factor: `0 ≤ f`, `0 ≤ q ≤ c q'` give `‖f*q‖₂² ≤ c² ‖f*q'‖₂²`. -/
theorem l4_l2sq_conv_le_of_le_right {f q q' : G → ℝ} {c : ℝ} (hf : ∀ x, 0 ≤ f x) (hq : ∀ x, 0 ≤ q x)
    (hqq : ∀ x, q x ≤ c * q' x) : l2sq (conv f q) ≤ c ^ 2 * l2sq (conv f q') := by
  rw [← l4_l2sq_const_mul]
  refine l4_l2sq_mono (conv_nonneg hf hq) fun x => ?_
  rw [← l4_conv_mul_const, conv_comm f q, conv_comm f]
  exact conv_le_conv hqq hf x

omit [AddCommGroup G] in
/-- Cauchy-Schwarz: `(𝔼 u v)² ≤ ‖u‖₂² ‖v‖₂²`. -/
theorem l4_expect_mul_sq_le (u v : G → ℝ) : (𝔼 x, u x * v x) ^ 2 ≤ l2sq u * l2sq v :=
  Finset.expect_mul_sq_le_sq_mul_sq _ _ _

omit [AddCommGroup G] in
/-- `β‖g‖₂² ≤ e^a` for a subdensity `g` with `βg ≤ e^a`. -/
theorem l4_mul_l2sq_le_exp {β a : ℝ} {g : G → ℝ} (hg : IsSubdensity g)
    (hcap : ∀ x, β * g x ≤ Real.exp a) : β * l2sq g ≤ Real.exp a := by
  unfold l2sq
  rw [Finset.mul_expect]
  calc 𝔼 x, β * g x ^ 2 ≤ 𝔼 x, Real.exp a * g x :=
        Finset.expect_le_expect fun x _ => by
          have := mul_le_mul_of_nonneg_right (hcap x) (hg.1 x); nlinarith
    _ = Real.exp a * 𝔼 x, g x := by rw [Finset.mul_expect]
    _ ≤ Real.exp a := by
        have := mul_le_mul_of_nonneg_left hg.2 (Real.exp_pos a).le; linarith

/-- The cap passes to smoothings: `β (f*q) ≤ e^a` if `βf ≤ e^a` and `q` is a density. -/
theorem l4_mul_conv_le_exp {β a : ℝ} {f q : G → ℝ} (hcap : ∀ x, β * f x ≤ Real.exp a)
    (hq : IsDensity q) (x : G) : β * conv f q x ≤ Real.exp a := by
  rw [← l4_conv_const_mul]
  exact conv_le_of_le hcap hq x

/-- "Since `β‖f*q‖₂² ≤ β‖f‖_∞ 𝔼 f ≤ e^a`, the gap between `a` and the logarithm of this second moment is
nonnegative" (line 331). -/
theorem l4_mul_l2sq_conv_le_exp {β a : ℝ} {f q : G → ℝ} (hf : IsSubdensity f)
    (hcap : ∀ x, β * f x ≤ Real.exp a) (hq : IsDensity q) : β * l2sq (conv f q) ≤ Real.exp a :=
  l4_mul_l2sq_le_exp (hf.conv hq) (l4_mul_conv_le_exp hcap hq)

/-- The log energy is at most the cap, as soon as the energy is positive. -/
theorem l4_log_energy_le_cap {β a : ℝ} {f q : G → ℝ} (hf : IsSubdensity f)
    (hcap : ∀ x, β * f x ≤ Real.exp a) (hq : IsDensity q) (hpos : 0 < β * l2sq (conv f q)) :
    Real.log (β * l2sq (conv f q)) ≤ a := by
  have := Real.log_le_log hpos (l4_mul_l2sq_conv_le_exp hf hcap hq)
  rwa [Real.log_exp] at this

/-- Invariant (11) through a smoothing: `β‖(f*q)*θ‖₂² ≤ β‖f*θ‖₂²` (line 432). -/
theorem l4_l2sq_conv_conv_le (f : G → ℝ) {q : G → ℝ} (hq : IsDensity q) (θ : G → ℝ) :
    l2sq (conv (conv f q) θ) ≤ l2sq (conv f θ) := by
  have h : conv (conv f q) θ = conv (conv f θ) q := funext fun x => conv_right_comm f q θ x
  rw [h]; exact l4_l2sq_conv_le _ hq

end LeanProofs.E142.RepeatedSmoothing
