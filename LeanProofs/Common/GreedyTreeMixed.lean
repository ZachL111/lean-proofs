import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Mixed differences from a monotone partial derivative

If `t ↦ F(t, y)` has derivative `F_x(t, y)` for `t, y > 0` and `F_x(t, y)` is strictly decreasing in `y`, then
`F(a,y) + F(a',z) < F(a,z) + F(a',y)` for `a > a' > 0`, `y > z > 0` (the discrete form of `F_xy < 0`, by
"integration of `f_xy` over the rectangle"). Used for the greedy theorem in graph-hunt-2.
-/

namespace LeanProofs.GreedyTree

theorem mixed_lt_of_deriv (F Fx : ℝ → ℝ → ℝ)
    (hder : ∀ t y : ℝ, 0 < t → 0 < y → HasDerivAt (fun s => F s y) (Fx t y) t)
    (hmono : ∀ t y z : ℝ, 0 < t → 0 < z → z < y → Fx t y < Fx t z)
    {a a' y z : ℝ} (ha' : 0 < a') (ha : a' < a) (hz : 0 < z) (hy : z < y) :
    F a y + F a' z < F a z + F a' y := by
  have hy0 : 0 < y := lt_trans hz hy
  set φ : ℝ → ℝ := fun t => F t y - F t z with hφ
  have hd : ∀ t, 0 < t → HasDerivAt φ (Fx t y - Fx t z) t := fun t ht =>
    (hder t y ht hy0).sub (hder t z ht hz)
  have hcont : ContinuousOn φ (Set.Icc a' a) := fun t ht =>
    (hd t (lt_of_lt_of_le ha' ht.1)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn φ (Set.Icc a' a) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a' a) hcont fun t ht => ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans ha' ht.1
    rw [(hd t ht0).deriv]
    linarith [hmono t y z ht0 hz hy]
  have := hanti ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha
  simp only [hφ] at this
  linarith

theorem mixed_gt_of_deriv (F Fx : ℝ → ℝ → ℝ)
    (hder : ∀ t y : ℝ, 0 < t → 0 < y → HasDerivAt (fun s => F s y) (Fx t y) t)
    (hmono : ∀ t y z : ℝ, 0 < t → 0 < z → z < y → Fx t z < Fx t y)
    {a a' y z : ℝ} (ha' : 0 < a') (ha : a' < a) (hz : 0 < z) (hy : z < y) :
    F a z + F a' y < F a y + F a' z := by
  have := mixed_lt_of_deriv (fun s y => -F s y) (fun s y => -Fx s y)
    (fun t y ht hy => (hder t y ht hy).neg) (fun t y z ht hz hy => by linarith [hmono t y z ht hz hy])
    ha' ha hz hy
  linarith

end LeanProofs.GreedyTree
