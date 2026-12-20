import LeanProofs.OCP.Erdos470IStructure.Statements
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Eligible pairs of Lemma 3 of `erdos470-i/structure` are finitely many

`seed_not_eligible`: the eligibility product is decreasing in `p` and in `q`, so a single evaluation at
`(X, Y)` excludes every pair with `p ≥ X`, `q ≥ Y`.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

theorem seed_ratio_anti {x y : ℕ} (hy : 2 ≤ y) (hxy : y ≤ x) :
    (x : ℚ) / ((x : ℚ) - 1) ≤ (y : ℚ) / ((y : ℚ) - 1) := by
  have hy' : (2 : ℚ) ≤ y := by exact_mod_cast hy
  have hxy' : (y : ℚ) ≤ x := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem seed_ratio_nonneg {x : ℕ} (hx : 2 ≤ x) : 0 ≤ (x : ℚ) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  exact div_nonneg (by linarith) (by linarith)

theorem seed_prod_anti (k : ℕ) {x y : ℕ} (hy : 2 ≤ y) (hxy : y ≤ x) :
    (∏ i ∈ range k, ((x : ℚ) + 2 * i) / ((x : ℚ) + 2 * i - 1)) ≤
      ∏ i ∈ range k, ((y : ℚ) + 2 * i) / ((y : ℚ) + 2 * i - 1) := by
  apply prod_le_prod
  · intro i _
    have := seed_ratio_nonneg (x := x + 2 * i) (by omega)
    push_cast at this; exact this
  · intro i _
    have := seed_ratio_anti (x := x + 2 * i) (y := y + 2 * i) (by omega) (by omega)
    push_cast at this; exact this

theorem seed_prod_nonneg (k : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    0 ≤ ∏ i ∈ range k, ((x : ℚ) + 2 * i) / ((x : ℚ) + 2 * i - 1) := by
  apply prod_nonneg
  intro i _
  have := seed_ratio_nonneg (x := x + 2 * i) (by omega)
  push_cast at this; exact this

/-- No pair with `p ≥ X`, `q ≥ Y` is eligible once the eligibility product at `(X, Y)` is at most `1`. -/
theorem seed_not_eligible {h k x y X Y : ℕ} (hX : 2 ≤ X) (hY : 2 ≤ Y) (hx : X ≤ x) (hy : Y ≤ y)
    (hc : 0 ≤ ((h - 3) / 3 : ℚ) / ((h - 3) / 3 + 1))
    (hb : ((h - 3) / 3 : ℚ) / ((h - 3) / 3 + 1) * ((X : ℚ) / (X - 1)) *
      (∏ i ∈ range (k - 1), ((Y : ℚ) + 2 * i) / ((Y : ℚ) + 2 * i - 1)) ≤ 1) : ¬ Eligible h k x y := by
  unfold Eligible
  rw [not_lt]
  refine le_trans ?_ hb
  apply mul_le_mul _ (seed_prod_anti _ hY hy) (seed_prod_nonneg _ (le_trans hY hy))
    (mul_nonneg hc (seed_ratio_nonneg hX))
  exact mul_le_mul_of_nonneg_left (seed_ratio_anti hX hx) hc

end LeanProofs.OCP.Erdos470IStructure
