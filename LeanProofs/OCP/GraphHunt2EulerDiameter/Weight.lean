import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Copied from open-conjectures-public problems/graph-hunt-2/euler-diameter/lean/Euler/Weight.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Elementary inequalities for the Euler–Sombor family. -/

noncomputable section
namespace LeanProofs.OCP.GraphHunt2EulerDiameter

def W (l x y : ℝ) := Real.sqrt (x^2 + l*x*y + y^2)

structure Range (l : ℝ) : Prop where
  lo : 0 ≤ l
  hi : l < 2

variable {l x y u v : ℝ}

theorem flip (l x y : ℝ) : W l x y = W l y x := by
  unfold W
  congr 1
  ring

theorem nn (l x y : ℝ) : 0 ≤ W l x y := Real.sqrt_nonneg _

theorem positive (h : Range l) (hx : 0 < x) (hy : 0 ≤ y) : 0 < W l x y := by
  have := h.lo
  unfold W
  positivity

theorem square (h : Range l) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    W l x y ^ 2 = x^2 + l*x*y + y^2 := by
  have := h.lo
  exact Real.sq_sqrt (by positivity)

theorem scale (l x y : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    W l (k*x) (k*y) = k * W l x y := by
  unfold W
  rw [show (k*x)^2 + l*(k*x)*(k*y) + (k*y)^2 = k^2*(x^2+l*x*y+y^2) by ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

theorem diag (l : ℝ) (hx : 0 ≤ x) : W l x x = x * W l 1 1 := by
  simpa using scale l 1 1 hx

theorem mono (h : Range l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : y ≤ v) :
    W l x y ≤ W l u v := by
  apply Real.sqrt_le_sqrt
  have h1 := mul_self_le_mul_self hx hu
  have h2 := mul_self_le_mul_self hy hv
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hu hv hy (hx.trans hu)) h.lo
  nlinarith only [h1,h2,h3]

theorem inc (h : Range l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x < u) (hv : y ≤ v) :
    W l x y < W l u v := by
  have := h.lo
  unfold W
  apply Real.sqrt_lt_sqrt (by positivity)
  have h1 := mul_self_lt_mul_self hx hu
  have h2 := mul_self_le_mul_self hy hv
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul hu.le hv hy (hx.trans hu.le)) h.lo
  nlinarith only [h1,h2,h3]

private def dot (l x y u v : ℝ) := 2*x*u + l*(x*v+y*u) + 2*y*v

private theorem determinant (h : Range l) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (2*W l x y * W l u v)^2 - (dot l x y u v)^2 =
      (4-l^2)*(x*v-y*u)^2 := by
  rw [mul_pow, mul_pow, square h hx hy, square h hu hv]
  unfold dot
  ring

private theorem factor (h : Range l) : 0 < 4 - l^2 := by
  nlinarith [h.lo,h.hi]

private theorem cross_term (h : Range l) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (W l x y + W l u v)^2 - (W l (x+u) (y+v))^2 =
      2*W l x y * W l u v - dot l x y u v := by
  rw [add_sq, square h hx hy, square h hu hv, square h (add_nonneg hx hu) (add_nonneg hy hv)]
  unfold dot
  ring

theorem triangle (h : Range l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    W l (x+u) (y+v) ≤ W l x y + W l u v := by
  have det := determinant h hx hy hu hv
  have p := mul_nonneg (factor h).le (sq_nonneg (x*v-y*u))
  have q : 0 ≤ 2*W l x y*W l u v :=
    mul_nonneg (mul_nonneg (by norm_num) (nn ..)) (nn ..)
  have a : dot l x y u v ≤ 2*W l x y*W l u v := by
    by_contra! he
    nlinarith only [det,p,mul_self_lt_mul_self q he]
  have s := add_nonneg (nn l x y) (nn l u v)
  by_contra! he
  nlinarith only [cross_term h hx hy hu hv, a, mul_self_lt_mul_self s he]

theorem triangle_strict (h : Range l) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ne : x*v ≠ y*u) :
    W l (x+u) (y+v) < W l x y + W l u v := by
  have det := determinant h hx hy hu hv
  have p := mul_pos (factor h) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  have q : 0 ≤ 2*W l x y*W l u v :=
    mul_nonneg (mul_nonneg (by norm_num) (nn ..)) (nn ..)
  have a : dot l x y u v < 2*W l x y*W l u v := by
    by_contra! he
    nlinarith only [det,p,mul_self_le_mul_self q he]
  have s := add_nonneg (nn l x y) (nn l u v)
  by_contra! he
  nlinarith only [cross_term h hx hy hu hv, a, mul_self_le_mul_self s he]

theorem midpoint (h : Range l) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {a b : ℝ} (ha : x+u=2*a) (hb : y+v=2*b) :
    2 * W l a b ≤ W l x y + W l u v := by
  have r := triangle h hx hy hu hv
  rw [ha,hb,scale _ _ _ (by norm_num : (0:ℝ) ≤ 2)] at r
  exact r

end LeanProofs.OCP.GraphHunt2EulerDiameter
end
