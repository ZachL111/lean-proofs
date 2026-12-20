import LeanProofs.OCP.GraphHunt2EulerDiameter.Statements
import LeanProofs.Common.GreedyTreeMixed
import LeanProofs.Common.GreedyTreeMain

/-!
# The Euler-Sombor weight `f(x,y) = √(x² + xy + y²)`: symmetry and `f_xy < 0` in discrete form

eq. (derivatives) of the paper: `f_xy = -3xy/(4f³) < 0`. We use it as: `f_x = (2x+y)/(2f)` is strictly decreasing
in `y`, since `(2t+z)²(t²+ty+y²) - (2t+y)²(t²+tz+z²) = 3t(y-z)(t(y+z)+yz)`.
-/

namespace LeanProofs.OCP.GraphHunt2EulerLeaves

open LeanProofs.OCP.GraphHunt2EulerDiameter.Paper (I fl)

theorem fl1_symm (x y : ℕ) : fl 1 x y = fl 1 y x := by
  unfold fl; congr 1; ring

/-- `f_x(t, y) = (2t + y) / (2 f(t,y))`. -/
noncomputable def flx (t y : ℝ) : ℝ := (2 * t + y) / (2 * Real.sqrt (t ^ 2 + 1 * t * y + y ^ 2))

theorem fl_hasDerivAt (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (fun s => Real.sqrt (s ^ 2 + 1 * s * y + y ^ 2)) (flx t y) t := by
  have hg : HasDerivAt (fun s : ℝ => s ^ 2 + 1 * s * y + y ^ 2) (2 * t + y) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ => 1 * s * y) y t := by simpa using (hasDerivAt_id t).mul_const y
    exact (h1.add h2).add_const (y ^ 2)
  have hpos : t ^ 2 + 1 * t * y + y ^ 2 ≠ 0 := by positivity
  exact hg.sqrt hpos

theorem flx_anti (t y z : ℝ) (ht : 0 < t) (hz : 0 < z) (hzy : z < y) : flx t y < flx t z := by
  have hy : 0 < y := lt_trans hz hzy
  unfold flx
  have hA : 0 < t ^ 2 + 1 * t * y + y ^ 2 := by positivity
  have hB : 0 < t ^ 2 + 1 * t * z + z ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e1 : (2 * t + y) * Real.sqrt (t ^ 2 + 1 * t * z + z ^ 2) =
      Real.sqrt ((2 * t + y) ^ 2 * (t ^ 2 + 1 * t * z + z ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have e2 : (2 * t + z) * Real.sqrt (t ^ 2 + 1 * t * y + y ^ 2) =
      Real.sqrt ((2 * t + z) ^ 2 * (t ^ 2 + 1 * t * y + y ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have key : (2 * t + y) ^ 2 * (t ^ 2 + 1 * t * z + z ^ 2) < (2 * t + z) ^ 2 * (t ^ 2 + 1 * t * y + y ^ 2) := by
    have h3 : 0 < 3 * t * (y - z) * (t * (y + z) + y * z) := by
      have : 0 < y - z := by linarith
      positivity
    nlinarith [h3]
  have := Real.sqrt_lt_sqrt (by positivity) key
  rw [← e1, ← e2] at this
  linarith

/-- `f_xy < 0` in discrete form: `f` is strictly submodular on positive integers. -/
theorem fl1_submod : LeanProofs.GreedyPosSubmod (fl 1) := by
  intro a a' c c' ha' hc' haa hcc
  have h := LeanProofs.GreedyTree.mixed_lt_of_deriv (fun s y => Real.sqrt (s ^ 2 + 1 * s * y + y ^ 2)) flx
    fl_hasDerivAt flx_anti (a := (a : ℝ)) (a' := (a' : ℝ)) (y := (c : ℝ)) (z := (c' : ℝ))
    (by exact_mod_cast ha') (by exact_mod_cast haa) (by exact_mod_cast hc') (by exact_mod_cast hcc)
  simpa [fl] using h

end LeanProofs.OCP.GraphHunt2EulerLeaves
