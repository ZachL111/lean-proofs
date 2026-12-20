import LeanProofs.E142.SignedTower.Geometry

/-!
# signed-tower: the inactive endpoints `A, B, D, E` of (5) on the four regions

For row `i` the inactive formulas switch at `z = 0`, `z = 1/(4a_i)` and `z = 1/(4(a_i + g/(2w)))` (the paper's
"possible additional breakpoints"). On each closed region `A, B, D, E` are affine in `z`:
* R1 `z ≤ 0`: `p = 0`, `min(0, s) = s`, `max(0, min(1/4, s)) = 0`;
* R2 `0 ≤ z`, `a_i z ≤ 1/4`: `p = 0`, `min(0, s) = 0`, `max(0, min(1/4, s)) = s`;
* R3 `1/4 ≤ a_i z`, `a_i z - 1/4 ≤ -g z/(2w)`: `p = a_i z - 1/4`, `min = 0`, `max = 1/4`;
* R4 `0 ≤ z`, `-g z/(2w) ≤ a_i z - 1/4`: `p = -g z/(2w)`, `min = 0`, `max = 1/4`.
-/

namespace LeanProofs.E142.SignedTower

variable {i : Fin 2} {z : ℝ}

theorem neg_g_div_nonneg (hz : 0 ≤ z) : 0 ≤ -g * z / (2 * w) := by
  apply div_nonneg _ (by norm_num [w]); norm_num [g]; linarith

theorem R1_forms (hz : z ≤ 0) :
    eA i z = g * z - w / 3 ∧ eB i z = g * z - w / 3 + w + 2 * w * (a i * z) ∧
    eD i z = -2 * (g * z - w / 3) ∧ eE i z = -2 * (g * z - w / 3) := by
  have ha := a_pos i
  have hs : a i * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hz
  have hp : pIn i z = 0 := by
    unfold pIn; apply max_eq_left; exact (min_le_left _ _).trans (by linarith)
  have hm : min 0 (a i * z) = a i * z := min_eq_right hs
  have hM : max 0 (min (1 / 4) (a i * z)) = 0 := max_eq_left (by rw [min_eq_right (by linarith)]; exact hs)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [eA, eB, eD, eE, hp, hm, hM] <;> ring

theorem R2_forms (h0 : 0 ≤ z) (h1 : a i * z ≤ 1 / 4) :
    eA i z = g * z - w / 3 ∧ eB i z = g * z - w / 3 + w ∧
    eD i z = -2 * (g * z - w / 3) - 4 * w * (a i * z) ∧ eE i z = -2 * (g * z - w / 3) := by
  have ha := a_pos i
  have hs : 0 ≤ a i * z := mul_nonneg ha.le h0
  have hp : pIn i z = 0 := by
    unfold pIn; apply max_eq_left; exact (min_le_left _ _).trans (by linarith)
  have hm : min 0 (a i * z) = 0 := min_eq_left hs
  have hM : max 0 (min (1 / 4) (a i * z)) = a i * z := by rw [min_eq_right h1, max_eq_right hs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [eA, eB, eD, eE, hp, hm, hM] <;> ring

theorem R3_forms (h1 : 1 / 4 ≤ a i * z) (h2 : a i * z - 1 / 4 ≤ -g * z / (2 * w)) :
    eA i z = g * z + 2 * w * (a i * z - 1 / 4) - w / 3 ∧
    eB i z = g * z + 2 * w * (a i * z - 1 / 4) - w / 3 + w ∧
    eD i z = -2 * (g * z + 2 * w * (a i * z - 1 / 4) - w / 3) - w ∧
    eE i z = -2 * (g * z + 2 * w * (a i * z - 1 / 4) - w / 3) := by
  have ha := a_pos i
  have hp : pIn i z = a i * z - 1 / 4 := by
    unfold pIn; rw [min_eq_left h2, max_eq_right (by linarith)]
  have hm : min 0 (a i * z) = 0 := min_eq_left (by linarith)
  have hM : max 0 (min (1 / 4) (a i * z)) = 1 / 4 := by rw [min_eq_left h1, max_eq_right (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [eA, eB, eD, eE, hp, hm, hM] <;> ring

theorem R4_forms (h0 : 0 ≤ z) (h2 : -g * z / (2 * w) ≤ a i * z - 1 / 4) :
    eA i z = -w / 3 ∧ eB i z = 2 * w / 3 ∧ eD i z = -w / 3 ∧ eE i z = 2 * w / 3 := by
  have ha := a_pos i
  have hg := neg_g_div_nonneg h0
  have hp : pIn i z = -g * z / (2 * w) := by
    unfold pIn; rw [min_eq_right h2, max_eq_right hg]
  have hm : min 0 (a i * z) = 0 := min_eq_left (by linarith)
  have hM : max 0 (min (1 / 4) (a i * z)) = 1 / 4 := by
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hw : w ≠ 0 := by norm_num [w]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [eA, eB, eD, eE, hp, hm, hM] <;> field_simp <;> ring

end LeanProofs.E142.SignedTower
