import LeanProofs.E142.SignedTower.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# signed-tower: linear interpolation on the grid `-3/8 + j/n` (the analysis behind Lemma 5)

For a sequence `u`, `pl u` is the interpolant of the paper (`fW i = pl (wit i)`).
* `pl_cell`: on `[x_j, x_{j+1}]` (`j < n`) it is the affine function through `(x_j, u_j)`, `(x_{j+1}, u_{j+1})`;
* `pl_lip`: slopes `|u_{k+1} - u_k| ≤ D` give the Lipschitz constant `n D` on `I`;
* `pl_pos`: positive data give a positive interpolant on `I`;
* `pl_integral`: the paper's primitive formula
  `2n ∫_{-3/8}^{z} f = ∑_{l<j}(u_l + u_{l+1}) + 2x u_j + x²(u_{j+1} - u_j)` from prefix sums `P`.
-/

namespace LeanProofs.E142.SignedTower

open MeasureTheory

/-- Linear interpolation of `u` on the grid `-3/8 + j/n`. -/
noncomputable def pl (u : ℕ → ℝ) (z : ℝ) : ℝ :=
  let x := (z + 3 / 8) * n
  let j := min (n - 1) ⌊x⌋₊
  u j + (x - j) * (u (j + 1) - u j)

theorem n_real : (n : ℝ) = 32000 := by norm_num [n]

theorem gridPt_zero : gridPt 0 = -3 / 8 := by simp [gridPt]
theorem gridPt_n : gridPt n = 5 / 8 := by norm_num [gridPt, n]
theorem gridPt_succ (j : ℕ) : gridPt (j + 1) = gridPt j + 1 / 32000 := by
  simp only [gridPt, n]; push_cast; ring
theorem gridPt_mono {j k : ℕ} (h : j ≤ k) : gridPt j ≤ gridPt k := by
  simp only [gridPt, n]; have : (j : ℝ) ≤ k := by exact_mod_cast h
  linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 32000)]
theorem pos_gridPt (j : ℕ) : (gridPt j + 3 / 8) * n = j := by
  simp only [gridPt, n]; push_cast; ring

/-- On the cell `[x_j, x_{j+1}]` the interpolant is affine. -/
theorem pl_cell (u : ℕ → ℝ) {j : ℕ} (hj : j < n) {z : ℝ} (h1 : gridPt j ≤ z) (h2 : z ≤ gridPt (j + 1)) :
    pl u z = u j + ((z + 3 / 8) * n - j) * (u (j + 1) - u j) := by
  have hx1 : (j : ℝ) ≤ (z + 3 / 8) * n := by
    rw [← pos_gridPt j]; exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num [n])
  have hx2 : (z + 3 / 8) * n ≤ (j : ℝ) + 1 := by
    have := pos_gridPt (j + 1); push_cast at this; rw [← this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num [n])
  unfold pl
  dsimp only
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · have hf : ⌊(z + 3 / 8) * (n : ℝ)⌋₊ = j :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hx1)).2 ⟨hx1, hlt⟩
    rw [hf, min_eq_right (by omega)]
  · have hf : ⌊(z + 3 / 8) * (n : ℝ)⌋₊ = j + 1 := by
      rw [heq]; exact_mod_cast Nat.floor_natCast (R := ℝ) (j + 1)
    rw [hf]
    by_cases hjn : j + 1 < n
    · rw [min_eq_right (by omega : j + 1 ≤ n - 1), heq]; push_cast; ring
    · rw [min_eq_left (by omega : n - 1 ≤ j + 1), show n - 1 = j by omega]

/-- The cell index of a point of `I`. -/
theorem exists_cell {z : ℝ} (hz : z ∈ I) : ∃ j < n, gridPt j ≤ z ∧ z ≤ gridPt (j + 1) := by
  obtain ⟨h1, h2⟩ := hz
  set x := (z + 3 / 8) * (n : ℝ) with hx
  have hx0 : 0 ≤ x := by rw [hx, n_real]; nlinarith
  have hxn : x ≤ 32000 := by rw [hx, n_real]; nlinarith
  refine ⟨min (n - 1) ⌊x⌋₊, by simp [n], ?_, ?_⟩
  · have hle : ((min (n - 1) ⌊x⌋₊ : ℕ) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le hx0)
    have := pos_gridPt (min (n - 1) ⌊x⌋₊)
    rw [n_real] at this hx
    nlinarith
  · have hge : x ≤ ((min (n - 1) ⌊x⌋₊ : ℕ) : ℝ) + 1 := by
      rcases le_total ⌊x⌋₊ (n - 1) with h | h
      · rw [min_eq_right h]; exact (Nat.lt_floor_add_one x).le
      · rw [min_eq_left h]
        have : ((n - 1 : ℕ) : ℝ) = 31999 := by norm_num [n]
        rw [this]; linarith
    have := pos_gridPt (min (n - 1) ⌊x⌋₊ + 1)
    rw [Nat.cast_add, Nat.cast_one, n_real] at this
    rw [n_real] at hx
    linarith

/-- Positive data give a positive interpolant on `I`. -/
theorem pl_pos (u : ℕ → ℝ) (hu : ∀ k ≤ n, 0 < u k) {z : ℝ} (hz : z ∈ I) : 0 < pl u z := by
  obtain ⟨j, hj, h1, h2⟩ := exists_cell hz
  rw [pl_cell u hj h1 h2]
  have hx1 : (j : ℝ) ≤ (z + 3 / 8) * n := by
    rw [← pos_gridPt j]; exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num [n])
  have hx2 : (z + 3 / 8) * n ≤ (j : ℝ) + 1 := by
    have := pos_gridPt (j + 1); push_cast at this; rw [← this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num [n])
  have a := hu j hj.le
  have b := hu (j + 1) hj
  have hθ0 : 0 ≤ (z + 3 / 8) * (n : ℝ) - j := by linarith
  have hθ1 : (z + 3 / 8) * (n : ℝ) - j ≤ 1 := by linarith
  set θ := (z + 3 / 8) * (n : ℝ) - j
  have : u j + θ * (u (j + 1) - u j) = (1 - θ) * u j + θ * u (j + 1) := by ring
  rw [this]
  rcases eq_or_lt_of_le hθ0 with h | h
  · rw [← h]; simpa using a
  · nlinarith [mul_pos h b, mul_nonneg (sub_nonneg.2 hθ1) a.le]

/-- Slopes `|u_{k+1} - u_k| ≤ D` give the Lipschitz constant `n D` on `I`. -/
theorem pl_lip (u : ℕ → ℝ) {D : ℝ} (hD : ∀ k < n, |u (k + 1) - u k| ≤ D) :
    ∀ x ∈ I, ∀ y ∈ I, |pl u x - pl u y| ≤ n * D * |x - y| := by
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD 0 (by norm_num [n]))
  -- Lipschitz on `[x_0, x_k]` by induction on `k`
  have key : ∀ k ≤ n, ∀ x ∈ Set.Icc (gridPt 0) (gridPt k), ∀ y ∈ Set.Icc (gridPt 0) (gridPt k),
      x ≤ y → |pl u y - pl u x| ≤ n * D * (y - x) := by
    intro k
    induction k with
    | zero =>
      intro _ x hx y hy _
      have : x = y := le_antisymm (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2])
      subst this; simp
    | succ k ih =>
      intro hk x hx y hy hxy
      have hcell : ∀ a b, gridPt k ≤ a → a ≤ b → b ≤ gridPt (k + 1) →
          |pl u b - pl u a| ≤ n * D * (b - a) := by
        intro a b ha hab hb
        rw [pl_cell u (by omega) ha (hab.trans hb), pl_cell u (by omega) (ha.trans hab) hb]
        have : u k + ((b + 3 / 8) * n - k) * (u (k + 1) - u k) -
            (u k + ((a + 3 / 8) * n - k) * (u (k + 1) - u k)) = n * (b - a) * (u (k + 1) - u k) := by ring
        have hn : (0 : ℝ) ≤ n * (b - a) := mul_nonneg (by norm_num [n]) (by linarith)
        rw [this, abs_mul, abs_of_nonneg hn]
        have := hD k (by omega)
        calc n * (b - a) * |u (k + 1) - u k| ≤ n * (b - a) * D := mul_le_mul_of_nonneg_left this hn
          _ = n * D * (b - a) := by ring
      have hkk := gridPt_mono (Nat.le_succ k)
      by_cases hyk : y ≤ gridPt k
      · exact ih (by omega) x ⟨hx.1, hxy.trans hyk⟩ y ⟨hy.1, hyk⟩ hxy
      · push Not at hyk
        by_cases hxk : gridPt k ≤ x
        · exact hcell x y hxk hxy hy.2
        · push Not at hxk
          have h1 := ih (by omega) x ⟨hx.1, hxk.le⟩ (gridPt k) ⟨gridPt_mono (Nat.zero_le k), le_rfl⟩ hxk.le
          have h2 := hcell (gridPt k) y le_rfl hyk.le hy.2
          calc |pl u y - pl u x| ≤ |pl u y - pl u (gridPt k)| + |pl u (gridPt k) - pl u x| :=
                abs_sub_le _ _ _
            _ ≤ n * D * (y - gridPt k) + n * D * (gridPt k - x) := add_le_add h2 h1
            _ = n * D * (y - x) := by ring
  intro x hx y hy
  have hI : ∀ v ∈ I, v ∈ Set.Icc (gridPt 0) (gridPt n) := by
    intro v hv; rw [gridPt_zero, gridPt_n]; exact hv
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonpos (by linarith : x - y ≤ 0)]
    have := key n le_rfl x (hI x hx) y (hI y hy) h; linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact key n le_rfl y (hI y hy) x (hI x hx) h

/-- The interpolant is continuous on `I` (slopes are bounded by the largest entry). -/
theorem pl_continuousOn (u : ℕ → ℝ) {D : ℝ} (hD : ∀ k < n, |u (k + 1) - u k| ≤ D) :
    ContinuousOn (pl u) I := by
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD 0 (by norm_num [n]))
  have hL := pl_lip u hD
  have hlip : LipschitzOnWith (Real.toNNReal (n * D)) (pl u) I := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg (by norm_num [n]) hD0)]
    exact hL x hx y hy
  exact hlip.continuousOn

/-- The integral over a partial cell. -/
theorem pl_integral_cell (u : ℕ → ℝ) {j : ℕ} (hj : j < n) {v : ℝ} (h1 : gridPt j ≤ v)
    (h2 : v ≤ gridPt (j + 1)) :
    ∫ x in gridPt j..v, pl u x =
      (2 * ((v + 3 / 8) * n - j) * u j + ((v + 3 / 8) * n - j) ^ 2 * (u (j + 1) - u j)) / (2 * n) := by
  have hcongr : Set.EqOn (pl u) (fun x => u j + ((x + 3 / 8) * n - j) * (u (j + 1) - u j))
      (Set.uIcc (gridPt j) v) := by
    intro x hx
    rw [Set.uIcc_of_le h1] at hx
    exact pl_cell u hj hx.1 (hx.2.trans h2)
  rw [intervalIntegral.integral_congr hcongr]
  have hn : (n : ℝ) ≠ 0 := by norm_num [n]
  set F : ℝ → ℝ := fun x => u j * x + (u (j + 1) - u j) / (2 * n) * ((x + 3 / 8) * n - j) ^ 2 with hF
  have hd : ∀ x, HasDerivAt F (u j + ((x + 3 / 8) * n - j) * (u (j + 1) - u j)) x := by
    intro x
    have e1 : HasDerivAt (fun x : ℝ => (x + 3 / 8) * (n : ℝ) - j) (1 * (n : ℝ)) x :=
      HasDerivAt.sub_const (j : ℝ) (HasDerivAt.mul_const (HasDerivAt.add_const (3 / 8 : ℝ) (hasDerivAt_id x)) (n : ℝ))
    have e2 := HasDerivAt.const_mul ((u (j + 1) - u j) / (2 * n)) (HasDerivAt.pow e1 2)
    have e3 := HasDerivAt.add (HasDerivAt.const_mul (u j) (hasDerivAt_id x)) e2
    exact e3.congr_deriv (by field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · simp only [hF]
    rw [← pos_gridPt j]
    field_simp
    ring
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The primitive at grid points: `2n ∫_{-3/8}^{x_k} f = P_k`. -/
theorem pl_integral_grid (u P : ℕ → ℝ) (hP0 : P 0 = 0) (hP : ∀ k < n, P (k + 1) = P k + u k + u (k + 1))
    (hc : ContinuousOn (pl u) I) : ∀ k ≤ n, ∫ x in (-3 / 8 : ℝ)..gridPt k, pl u x = P k / (2 * n) := by
  have hint : ∀ a b, a ∈ I → b ∈ I → IntervalIntegrable (pl u) volume a b := by
    intro a b ha hb
    exact (hc.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hgI : ∀ k ≤ n, gridPt k ∈ I := by
    intro k hk
    exact ⟨by rw [← gridPt_zero]; exact gridPt_mono (Nat.zero_le k), by rw [← gridPt_n]; exact gridPt_mono hk⟩
  intro k
  induction k with
  | zero => intro _; simp [gridPt_zero, hP0]
  | succ k ih =>
    intro hk
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := gridPt k)
      (hint _ _ ⟨le_rfl, by norm_num⟩ (hgI k (by omega))) (hint _ _ (hgI k (by omega)) (hgI (k + 1) hk)),
      ih (by omega), pl_integral_cell u (j := k) (by omega) (gridPt_mono (Nat.le_succ k)) le_rfl, hP k (by omega),
      pos_gridPt (k + 1)]
    push_cast
    field_simp
    ring

/-- The paper's primitive formula on `I`. -/
theorem pl_integral (u P : ℕ → ℝ) (hP0 : P 0 = 0) (hP : ∀ k < n, P (k + 1) = P k + u k + u (k + 1))
    (hc : ContinuousOn (pl u) I) {v : ℝ} (hv : v ∈ I) {k : ℕ} (hk : k < n) (h1 : gridPt k ≤ v)
    (h2 : v ≤ gridPt (k + 1)) :
    ∫ x in (-3 / 8 : ℝ)..v, pl u x =
      (P k + 2 * ((v + 3 / 8) * n - k) * u k + ((v + 3 / 8) * n - k) ^ 2 * (u (k + 1) - u k)) / (2 * n) := by
  have hint : ∀ a b, a ∈ I → b ∈ I → IntervalIntegrable (pl u) volume a b := by
    intro a b ha hb
    exact (hc.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hgk : gridPt k ∈ I :=
    ⟨by rw [← gridPt_zero]; exact gridPt_mono (Nat.zero_le k), by rw [← gridPt_n]; exact gridPt_mono hk.le⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := gridPt k)
    (hint _ _ ⟨le_rfl, by norm_num⟩ hgk) (hint _ _ hgk hv),
    pl_integral_grid u P hP0 hP hc k hk.le, pl_integral_cell u hk h1 h2]
  field_simp
  ring

end LeanProofs.E142.SignedTower
