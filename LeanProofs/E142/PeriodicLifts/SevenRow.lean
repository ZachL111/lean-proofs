import LeanProofs.E142.PeriodicLifts.Statements

/-!
# periodic-lifts, Section 5.1 ("Seven positions"): one row

`m = 4`, `U = (1/3, 1/4 - 1/36, 1/4 - 1/180, 1/4 - 1/36)`. For a row `x_0, …, x_6` of circle degree `≤ 2` with
`p_i = ⌊4 x_i⌋` and `y_i = {4 x_i} < U_{p_i}`, the third differences `T_i = Δ³ y_i` satisfy
`T_i = (-1)^i s` with `s ∈ {0, -1}` (`seven_row`).

The paper's steps, each recomputed:
* `T_i` is an integer (`Δ³(p + y) = 4 Δ³ x ∈ 4ℤ`) of absolute value `< 4/3` (coefficients `(-1,3,-3,1)`,
  `0 ≤ y < 1/3`), so `T_i ∈ {-1,0,1}`;
* `T_i + T_{i+1}` has coefficients `(-1,2,0,-2,1)`, absolute value `< 1`, so it vanishes;
* `s = 1` is excluded: the identity `-3w_1 + 8w_2 - 6w_3 + w_5 = 3Δ³w_1 + Δ³w_2` applied to `w = p + y` and to
  `y` (where it equals `3T_1 + T_2 = -2`) gives `-3p_1 + 8p_2 - 6p_3 + p_5 ≡ 2 (mod 4)`, the paper's
  `p_1 - 2p_3 + p_5 ≡ 2 (mod 4)`; in each of the 16 admissible label triples `(p_1, p_3, p_5)` the bounds
  `0 ≤ y_i < U_{p_i}` and `T = (1,-1,1,-1)` are linearly inconsistent (the paper's quadratic-extrapolation
  argument; `linarith` finds the combination in each case).
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset

/-- The widths `U_p` of Section 5.1. -/
noncomputable def U7 (p : ℤ) : ℝ := if p = 0 then 1 / 3 else if p = 2 then 1 / 4 - 1 / 180 else 1 / 4 - 1 / 36

theorem U7_le (p : ℤ) : U7 p ≤ 1 / 3 := by
  unfold U7; split_ifs <;> norm_num

theorem fwdDiff_iter_three_apply (x : ℕ → ℝ) (i : ℕ) :
    (fwdDiff 1)^[3] x i = x (i + 3) - 3 * x (i + 2) + 3 * x (i + 1) - x i := by
  rw [fwdDiff_iter_apply_eq_sum]
  simp [Finset.sum_range_succ]
  ring

/-- The row lemma of Section 5.1. -/
theorem seven_row (y : ℕ → ℝ) (p n : ℕ → ℤ) (hp : ∀ i < 7, 0 ≤ p i ∧ p i ≤ 3)
    (hy0 : ∀ i < 7, 0 ≤ y i) (hyU : ∀ i < 7, y i < U7 (p i))
    (hcirc : ∀ i < 4, ((p (i + 3) : ℝ) + y (i + 3)) - 3 * ((p (i + 2) : ℝ) + y (i + 2)) +
      3 * ((p (i + 1) : ℝ) + y (i + 1)) - ((p i : ℝ) + y i) = 4 * n i) :
    ∃ s : ℤ, (s = 0 ∨ s = -1) ∧ ∀ i < 4, y (i + 3) - 3 * y (i + 2) + 3 * y (i + 1) - y i = (-1) ^ i * s := by
  have hU : ∀ i < 7, y i < 1 / 3 := fun i hi => (hyU i hi).trans_le (U7_le _)
  -- integer third differences
  set m : ℕ → ℤ := fun i => 4 * n i - (p (i + 3) - 3 * p (i + 2) + 3 * p (i + 1) - p i) with hm
  have hT : ∀ i < 4, y (i + 3) - 3 * y (i + 2) + 3 * y (i + 1) - y i = m i := by
    intro i hi
    have := hcirc i hi
    simp only [hm]; push_cast; linarith
  have hbd : ∀ i < 4, -1 ≤ m i ∧ m i ≤ 1 := by
    intro i hi
    have h := hT i hi
    have a0 := hy0 i (by omega); have a1 := hy0 (i + 1) (by omega)
    have a2 := hy0 (i + 2) (by omega); have a3 := hy0 (i + 3) (by omega)
    have b0 := hU i (by omega); have b1 := hU (i + 1) (by omega)
    have b2 := hU (i + 2) (by omega); have b3 := hU (i + 3) (by omega)
    have h1 : (m i : ℝ) < 2 := by linarith
    have h2 : (-2 : ℝ) < m i := by linarith
    constructor
    · have : (-2 : ℤ) < m i := by exact_mod_cast h2
      omega
    · have : m i < 2 := by exact_mod_cast h1
      omega
  have hpair : ∀ i < 3, m i + m (i + 1) = 0 := by
    intro i hi
    have h := hT i (by omega)
    have h' := hT (i + 1) (by omega)
    rw [show i + 1 + 3 = i + 4 by ring, show i + 1 + 2 = i + 3 by ring,
      show i + 1 + 1 = i + 2 by ring] at h'
    have a0 := hy0 i (by omega); have a1 := hy0 (i + 1) (by omega)
    have a3 := hy0 (i + 3) (by omega); have a4 := hy0 (i + 4) (by omega)
    have b0 := hU i (by omega); have b1 := hU (i + 1) (by omega)
    have b3 := hU (i + 3) (by omega); have b4 := hU (i + 4) (by omega)
    have h1 : ((m i + m (i + 1) : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h2 : (-1 : ℝ) < ((m i + m (i + 1) : ℤ) : ℝ) := by push_cast; linarith
    have h1' : m i + m (i + 1) < 1 := by exact_mod_cast h1
    have h2' : -1 < m i + m (i + 1) := by exact_mod_cast h2
    omega
  have hm1 : m 0 + m 1 = 0 := hpair 0 (by norm_num)
  have hm2 : m 1 + m 2 = 0 := hpair 1 (by norm_num)
  have hm3 : m 2 + m 3 = 0 := hpair 2 (by norm_num)
  have hb0 := hbd 0 (by norm_num)
  -- `s = 1` is impossible
  have hne : m 0 ≠ 1 := by
    intro h1
    have T0 := hT 0 (by norm_num); have T1 := hT 1 (by norm_num)
    have T2 := hT 2 (by norm_num); have T3 := hT 3 (by norm_num)
    have e1 : m 1 = -1 := by omega
    have e2 : m 2 = 1 := by omega
    have e3 : m 3 = -1 := by omega
    rw [h1] at T0; rw [e1] at T1; rw [e2] at T2; rw [e3] at T3
    norm_num at T0 T1 T2 T3
    -- the congruence
    have c1 := hcirc 1 (by norm_num)
    have c2 := hcirc 2 (by norm_num)
    norm_num at c1 c2
    have hcong : (-3 * p 1 + 8 * p 2 - 6 * p 3 + p 5 : ℤ) = 12 * n 1 + 4 * n 2 + 2 := by
      have : ((-3 * p 1 + 8 * p 2 - 6 * p 3 + p 5 : ℤ) : ℝ) = ((12 * n 1 + 4 * n 2 + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have a0 := hy0 0 (by norm_num); have a1 := hy0 1 (by norm_num); have a2 := hy0 2 (by norm_num)
    have a3 := hy0 3 (by norm_num); have a4 := hy0 4 (by norm_num); have a5 := hy0 5 (by norm_num)
    have a6 := hy0 6 (by norm_num)
    have b0 := hU 0 (by norm_num); have b2 := hU 2 (by norm_num); have b4 := hU 4 (by norm_num)
    have b6 := hU 6 (by norm_num)
    have u1 := hyU 1 (by norm_num); have u3 := hyU 3 (by norm_num); have u5 := hyU 5 (by norm_num)
    obtain ⟨p1lo, p1hi⟩ := hp 1 (by norm_num)
    obtain ⟨p3lo, p3hi⟩ := hp 3 (by norm_num)
    obtain ⟨p5lo, p5hi⟩ := hp 5 (by norm_num)
    generalize p 1 = q1 at *
    generalize p 3 = q3 at *
    generalize p 5 = q5 at *
    interval_cases q1 <;> interval_cases q3 <;> interval_cases q5 <;>
      first
      | omega
      | (simp only [U7] at u1 u3 u5; norm_num at u1 u3 u5; linarith)
  refine ⟨m 0, by omega, fun i hi => ?_⟩
  rw [hT i hi]
  interval_cases i
  · simp
  · rw [show m 1 = -m 0 by omega]; push_cast; ring
  · rw [show m 2 = m 0 by omega]; push_cast; ring
  · rw [show m 3 = -m 0 by omega]; push_cast; ring

end LeanProofs.E142.PeriodicLifts
