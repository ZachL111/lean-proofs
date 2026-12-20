import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Copied from open-conjectures-public problems/graph-hunt-2/triplet-sombor/lean/Triplet/Balance.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Scalar estimates for the maximum triplet Sombor index.
The quartic differences are checked with exact three-point identities. -/
namespace LeanProofs.OCP.GraphHunt2TripletSombor
noncomputable section

def rad (x y : ℝ) := Real.sqrt (x^2 + 2*y^2)

def W (n x : ℝ) := (x-1) * rad x (n-x)

def pair (x y : ℝ) := x*y*((x-1)*rad x y + (y-1)*rad y x)

variable {n x y t : ℝ}

theorem rad_sq (x y : ℝ) : rad x y ^ 2 = x^2 + 2*y^2 :=
  Real.sq_sqrt (by positivity)

theorem rad_pos (hx : 0 < x) (y : ℝ) : 0 < rad x y := by
  unfold rad
  positivity

theorem W_nonneg (hx : 1 ≤ x) (n : ℝ) : 0 ≤ W n x :=
  mul_nonneg (by linarith) (Real.sqrt_nonneg _)

theorem pair_symm (x y : ℝ) : pair x y = pair y x := by
  unfold pair
  ring

theorem pair_pos (hx : 1 < x) (hy : 1 ≤ y) : 0 < pair x y := by
  unfold pair
  have r := rad_pos (by linarith : 0 < x) y
  have s := rad_pos (by linarith : 0 < y) x
  have : 0 < x-1 := by linarith
  have : 0 ≤ y-1 := by linarith
  positivity

private def stepW (n t : ℝ) :=
  2*(t-1)*(6*(t-n/2-1/4)^2+(n^2+n)/2-3/8)

private theorem stepW_nn (hn : 1 ≤ n) (ht : 1 ≤ t) : 0 ≤ stepW n t := by
  unfold stepW
  exact mul_nonneg (by linarith)
    (by nlinarith [sq_nonneg (t-n/2-1/4), sq_nonneg (n-1)])

theorem W_mono (hn : 1 ≤ n) (hx : 1 ≤ x) (h : x ≤ y) : W n x ≤ W n y := by
  have e : W n y ^ 2 - W n x ^ 2 =
      (y-x)/6 * (stepW n x + 4*stepW n ((x+y)/2) + stepW n y) := by
    unfold W stepW
    rw [mul_pow, mul_pow, rad_sq, rad_sq]
    ring
  have h₁ := stepW_nn hn hx
  have h₂ := stepW_nn hn (show 1 ≤ (x+y)/2 by linarith)
  have h₃ := stepW_nn hn (hx.trans h)
  have h₄ : 0 ≤ y-x := by linarith
  have s : 0 ≤ W n y ^ 2 - W n x ^ 2 := by rw [e]; positivity
  nlinarith only [s, W_nonneg (hx.trans h) n, W_nonneg hx n]

private def A (n p : ℝ) :=
  p^2*(n^4-2*n^3+3*n^2+(-4*n^2+2*n-6)*p+6*p^2)

private def stepA (n p : ℝ) :=
  p*(24*(p-n^2/4+(n-3)/8)^2+n^3*(n-5)/2+3*n^2/2-3*(n-3)^2/8)

private theorem stepA_pos (hn : 5 ≤ n) (ht : 0 < t) : 0 < stepA n t := by
  have a : 0 ≤ n^3*(n-5) := mul_nonneg (by positivity) (by linarith)
  exact mul_pos ht (by nlinarith only [hn, a, sq_nonneg n, sq_nonneg (t-n^2/4+(n-3)/8)])

private theorem A_inc (hn : 5 ≤ n) (hx : 0 < x) (h : x < y) : A n x < A n y := by
  have e : A n y - A n x =
      (y-x)/6 * (stepA n x + 4*stepA n ((x+y)/2) + stepA n y) := by
    unfold A stepA
    ring
  have h₁ := stepA_pos hn hx
  have h₂ := stepA_pos hn (show 0 < (x+y)/2 by linarith)
  have h₃ := stepA_pos hn (hx.trans h)
  have h₄ : 0 < y-x := by linarith
  apply sub_pos.mp
  rw [e]
  positivity

-- Splitting the radical in (7) this way avoids differentiating a square root.
private def R (n p : ℝ) :=
  Real.sqrt (2*(p^2*(n^2-2*p))^2+(p^3)^2)

private theorem R_nonneg (n p : ℝ) : 0 ≤ R n p := Real.sqrt_nonneg _

private theorem R_mono (hx : 0 < x) (h : x < y) (hy : 4*y ≤ n^2) :
    R n x ≤ R n y := by
  have h' : x^2*(n^2-2*x) ≤ y^2*(n^2-2*y) := by
    have e : y^2*(n^2-2*y)-x^2*(n^2-2*x) =
        (y-x)*((x+y)*(n^2-4*y)+2*((y-x)*x+y^2)) := by ring
    apply sub_nonneg.mp
    rw [e]
    have : 0 ≤ n^2-4*y := by linarith
    have : 0 < y-x := by linarith
    have := hx.trans h
    positivity
  have nn : 0 ≤ x^2*(n^2-2*x) := mul_nonneg (sq_nonneg x) (by linarith)
  apply Real.sqrt_le_sqrt
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn h' 2) (by norm_num))
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hx.le h.le 3) 2)

private theorem mixed (x y : ℝ) :
    R (x+y) (x*y) = (x*y)^2 * rad x y * rad y x := by
  have h : 2*((x*y)^2*((x+y)^2-2*(x*y)))^2+((x*y)^3)^2 =
      ((x*y)^2 * rad x y * rad y x)^2 := by
    rw [mul_pow ((x*y)^2 * _), mul_pow ((x*y)^2) (rad x y), rad_sq, rad_sq]
    ring
  unfold R
  rw [h, Real.sqrt_sq (by unfold rad; positivity)]

private theorem pair_sq (x y : ℝ) :
    pair x y ^ 2 = A (x+y) (x*y) + 2*(x*y-(x+y)+1)*R (x+y) (x*y) := by
  rw [mixed]
  unfold pair A
  rw [mul_pow (x*y),add_sq,mul_pow (x-1),mul_pow (y-1),rad_sq,rad_sq]
  ring

theorem pair_inc {a b : ℝ} (hn : 5 ≤ x+y) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (e : x+y = a+b) (p : x*y < a*b) :
    pair x y < pair a b := by
  have nn : 0 < x*y := by positivity
  have r := R_mono (n := a+b) nn p (by nlinarith [sq_nonneg (a-b)])
  have ne : 0 ≤ 2*(x*y-(a+b)+1) := by
    nlinarith only [e, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have s := add_lt_add_of_lt_of_le (A_inc (n := a+b) (by linarith) nn p)
    (mul_le_mul (show 2*(x*y-(a+b)+1) ≤ 2*(a*b-(a+b)+1) by linarith)
      r (R_nonneg _ _) (by linarith))
  have sq : pair x y ^ 2 < pair a b ^ 2 := by rw [pair_sq,pair_sq,e]; exact s
  have pos : 0 ≤ pair a b := by
    have : 0 ≤ a-1 := by linarith
    have : 0 ≤ b-1 := by linarith
    unfold pair rad
    positivity
  by_contra! h
  exact (not_lt.mpr (pow_le_pow_left₀ pos h 2)) sq

end
end LeanProofs.OCP.GraphHunt2TripletSombor
