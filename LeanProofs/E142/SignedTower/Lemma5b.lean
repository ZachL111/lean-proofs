import LeanProofs.E142.SignedTower.Lemma5

/-!
# signed-tower: Lemma 5, covering `I` by the test points

`Tin_ge`: on the inactive part `[-3/8, q_i]`, `λ f_i ≤ G_i`; every point lies in a cell and a region, and the
nearest test points on both sides inside that cell and region (grid points, `0`, `1/(4a_i)`,
`1/(4(a_i + g/(2w)))`) pass the test. `act_ge`: on the active part `(q_i, 5/8]`. `lemma_5`: the statement.
-/

namespace LeanProofs.E142.SignedTower

open MeasureTheory

theorem good_grid0 {j : ℕ} (hj : j ≤ 21311) : good 0 (gridPt j) := by
  unfold good
  rw [fW_gridPt 0 (by simp [n]; omega)]
  exact chkIn_sound0 hj (all_in0 j (by omega))

theorem good_grid1 {j : ℕ} (hj : j ≤ 21607) : good 1 (gridPt j) := by
  unfold good
  rw [fW_gridPt 1 (by simp [n]; omega)]
  exact chkIn_sound1 hj (all_in1 j (by omega))

theorem good_grid (i : Fin 2) {j : ℕ} (hj : j ≤ cutIdx i) : good i (gridPt j) := by
  match i with
  | ⟨0, h0⟩ => exact good_grid0 (by have e : cutIdx ⟨0, h0⟩ = 21311 := cutIdx_zero; omega)
  | ⟨1, h1⟩ => exact good_grid1 (by have e : cutIdx ⟨1, h1⟩ = 21607 := cutIdx_one; omega)

/-- The chord step with the nearest test points inside a cell and a region. -/
theorem region_chord (i : Fin 2) {lo hi A1 B1 D1 E1 : ℝ}
    (hκ : 1 / (2 * w) * (A1 ^ 2 + B1 ^ 2) + 1 / (4 * w) * (D1 ^ 2 + E1 ^ 2) ≤ 20)
    (haff : ∀ x ∈ Set.Icc lo hi, ∀ x' ∈ Set.Icc lo hi,
      eA i x' = eA i x + A1 * (x' - x) ∧ eB i x' = eB i x + B1 * (x' - x) ∧
      eD i x' = eD i x + D1 * (x' - x) ∧ eE i x' = eE i x + E1 * (x' - x))
    (hI : ∀ x ∈ Set.Icc lo hi, eA i x ∈ I ∧ eB i x ∈ I ∧ eD i x ∈ I ∧ eE i x ∈ I)
    (glo : good i lo) (ghi : good i hi) {j : ℕ} (hj : j < n) (gj : good i (gridPt j))
    (gj1 : good i (gridPt (j + 1))) {z : ℝ} (h1 : gridPt j ≤ z) (h2 : z ≤ gridPt (j + 1)) (hlo : lo ≤ z)
    (hhi : z ≤ hi) : lam * fW i z ≤ Tin i z := by
  have sub : ∀ x ∈ Set.Icc (max (gridPt j) lo) (min (gridPt (j + 1)) hi), x ∈ Set.Icc lo hi ∧
      x ∈ Set.Icc (gridPt j) (gridPt (j + 1)) := by
    intro x hx
    exact ⟨⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩,
      ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩⟩
  refine chord_step i (za := max (gridPt j) lo) (zb := min (gridPt (j + 1)) hi)
    (max_le h1 hlo) (le_min h2 hhi) ?_ hκ (fun x hx x' hx' => haff x (sub x hx).1 x' (sub x' hx').1)
    (fun x hx => hI x (sub x hx).1) (m := n * ((wit i (j + 1) : ℝ) - wit i j)) ?_ ?_ ?_
  · have : gridPt (j + 1) - gridPt j = 1 / n := by rw [gridPt_succ, n_real]; ring
    linarith [min_le_left (gridPt (j + 1)) hi, le_max_left (gridPt j) lo]
  · intro x hx x' hx'
    have c := (sub x hx).2; have c' := (sub x' hx').2
    rw [fW_eq, pl_cell _ hj c.1 c.2, pl_cell _ hj c'.1 c'.2]; ring
  · rcases max_choice (gridPt j) lo with h | h <;> rw [h] <;> assumption
  · rcases min_choice (gridPt (j + 1)) hi with h | h <;> rw [h] <;> assumption

/-- The breakpoints `1/(4a_i)` and `1/(4(a_i + g/(2w)))` as numbers. -/
noncomputable def c2 (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 250 / 973
noncomputable def c3 (i : Fin 2) : ℝ := if i = 0 then 813 / 2852 else 203250 / 691049

theorem good_zero (i : Fin 2) : good i 0 := by
  have : gridPt 12000 = 0 := by norm_num [gridPt, n]
  rw [← this]; apply good_grid
  fin_cases i <;> simp [cutIdx_zero, cutIdx_one]

theorem good_c2 (i : Fin 2) : good i (c2 i) := by
  match i with
  | ⟨0, _⟩ =>
    have : gridPt 20000 = c2 0 := by norm_num [gridPt, n, c2]
    show good 0 (c2 0)
    rw [← this]; exact good_grid0 (by norm_num)
  | ⟨1, _⟩ =>
    have : c2 1 = 250 / 973 := by simp [c2]
    show good 1 (c2 1)
    rw [this]; exact brk_good_1

theorem good_c3 (i : Fin 2) : good i (c3 i) := by
  match i with
  | ⟨0, _⟩ =>
    have : c3 0 = 813 / 2852 := by simp [c3]
    show good 0 (c3 0)
    rw [this]; exact brk_good_0
  | ⟨1, _⟩ =>
    have : c3 1 = 203250 / 691049 := by simp [c3]
    show good 1 (c3 1)
    rw [this]; exact brk_good_2

theorem good_q (i : Fin 2) : good i (q i) := good_grid i le_rfl

theorem a_bounds (i : Fin 2) : 97 / 100 ≤ a i ∧ a i ≤ 1 := by
  fin_cases i <;> simp [a_zero, a_one] <;> norm_num

theorem c2_eq (i : Fin 2) : a i * c2 i = 1 / 4 := by
  fin_cases i <;> simp [a_zero, a_one, c2] <;> norm_num

theorem c3_eq (i : Fin 2) : a i * c3 i - 1 / 4 = -g * c3 i / (2 * w) := by
  fin_cases i <;> simp [a_zero, a_one, c3, g, w] <;> norm_num

theorem c3_le_q (i : Fin 2) : c3 i ≤ q i := by
  fin_cases i <;> simp [c3, q_zero, q_one] <;> norm_num

theorem c2_le_c3 (i : Fin 2) : 0 ≤ c2 i ∧ c2 i ≤ c3 i ∧ c3 i ≤ 3 / 10 := by
  fin_cases i <;> simp [c2, c3] <;> norm_num

/-- `λ f_i ≤ G_i` on the inactive part. -/
theorem Tin_ge (i : Fin 2) {z : ℝ} (hz1 : -3 / 8 ≤ z) (hz2 : z ≤ q i) : lam * fW i z ≤ Tin i z := by
  have hqI := q_lt i
  have hq0 := q_pos i
  obtain ⟨j, hj, h1, h2⟩ := exists_cell (z := z) ⟨hz1, by linarith⟩
  have hab := a_bounds i
  have hc := c2_le_c3 i
  have hwv : w = 271 / 400 := rfl
  have hgv : g = -1 / 6 := rfl
  by_cases hjc : cutIdx i ≤ j
  · have : z = q i := le_antisymm hz2 (by unfold q; exact (gridPt_mono hjc).trans h1)
    rw [this]; have := good_q i; unfold good at this; linarith [allow_pos]
  push Not at hjc
  have gj := good_grid i hjc.le
  have gj1 := good_grid i (show j + 1 ≤ cutIdx i by omega)
  rcases le_total z 0 with hz0 | hz0
  · -- region 1
    refine region_chord i (lo := -3 / 8) (hi := 0) (A1 := g) (B1 := g + 2 * w * a i) (D1 := -2 * g)
      (E1 := -2 * g) ?_ ?_ ?_ ?_ (good_zero i) hj gj gj1 h1 h2 hz1 hz0
    · rw [hwv, hgv]; nlinarith
    · intro x hx x' hx'
      rw [(R1_forms hx.2).1, (R1_forms hx'.2).1, (R1_forms hx.2).2.1, (R1_forms hx'.2).2.1,
        (R1_forms hx.2).2.2.1, (R1_forms hx'.2).2.2.1, (R1_forms hx.2).2.2.2, (R1_forms hx'.2).2.2.2]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · intro x hx
      obtain ⟨eA', eB', eD', eE'⟩ := R1_forms (i := i) hx.2
      have hx1 := hx.1
      have hx2 := hx.2
      have hax1 : -3 / 8 ≤ a i * x := by nlinarith
      have hax2 : a i * x ≤ 0 := by nlinarith
      rw [eA', eB', eD', eE', hwv, hgv]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩
    · have : gridPt 0 = -3 / 8 := gridPt_zero
      rw [← this]; exact good_grid i (Nat.zero_le _)
  rcases le_total z (c2 i) with hz2' | hz2'
  · -- region 2
    have hR : ∀ x ∈ Set.Icc 0 (c2 i), 0 ≤ x ∧ a i * x ≤ 1 / 4 := fun x hx =>
      ⟨hx.1, by rw [← c2_eq i]; exact mul_le_mul_of_nonneg_left hx.2 (a_pos i).le⟩
    refine region_chord i (lo := 0) (hi := c2 i) (A1 := g) (B1 := g) (D1 := -2 * g - 4 * w * a i)
      (E1 := -2 * g) ?_ ?_ ?_ (good_zero i) (good_c2 i) hj gj gj1 h1 h2 hz0 hz2'
    · rw [hwv, hgv]; nlinarith
    · intro x hx x' hx'
      obtain ⟨a1, b1, d1, e1⟩ := R2_forms (hR x hx).1 (hR x hx).2
      obtain ⟨a2, b2, d2, e2⟩ := R2_forms (hR x' hx').1 (hR x' hx').2
      rw [a1, b1, d1, e1, a2, b2, d2, e2]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · intro x hx
      obtain ⟨eA', eB', eD', eE'⟩ := R2_forms (hR x hx).1 (hR x hx).2
      have h0 := hx.1
      have h3 : x ≤ 3 / 10 := hx.2.trans (hc.2.1.trans hc.2.2)
      have h4 := (hR x hx).2
      have h5 : 0 ≤ a i * x := mul_nonneg (a_pos i).le h0
      rw [eA', eB', eD', eE', hwv, hgv]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩,
        ⟨by linarith, by linarith⟩⟩
  rcases le_total z (c3 i) with hz3 | hz3
  · -- region 3
    have hR : ∀ x ∈ Set.Icc (c2 i) (c3 i), 1 / 4 ≤ a i * x ∧ a i * x - 1 / 4 ≤ -g * x / (2 * w) := by
      intro x hx
      have e2 := c2_eq i; have e3 := c3_eq i
      have ha := a_pos i
      constructor
      · rw [← e2]; exact mul_le_mul_of_nonneg_left hx.1 ha.le
      · -- `a x - 1/4 + g x/(2w)` is increasing in `x` and vanishes at `c3`
        have hs : 0 ≤ a i + g / (2 * w) := by rw [hwv, hgv]; nlinarith
        have : (a i * x - 1 / 4) - (-g * x / (2 * w)) = (a i + g / (2 * w)) * (x - c3 i) +
            ((a i * c3 i - 1 / 4) - (-g * c3 i / (2 * w))) := by ring
        rw [e3, sub_self, add_zero] at this
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hs (by linarith [hx.2] : x - c3 i ≤ 0)]
    refine region_chord i (lo := c2 i) (hi := c3 i) (A1 := g + 2 * w * a i) (B1 := g + 2 * w * a i)
      (D1 := -2 * (g + 2 * w * a i)) (E1 := -2 * (g + 2 * w * a i)) ?_ ?_ ?_ (good_c2 i) (good_c3 i)
      hj gj gj1 h1 h2 hz2' hz3
    · rw [hwv, hgv]; nlinarith
    · intro x hx x' hx'
      obtain ⟨a1, b1, d1, e1⟩ := R3_forms (hR x hx).1 (hR x hx).2
      obtain ⟨a2, b2, d2, e2⟩ := R3_forms (hR x' hx').1 (hR x' hx').2
      rw [a1, b1, d1, e1, a2, b2, d2, e2]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · intro x hx
      obtain ⟨eA', eB', eD', eE'⟩ := R3_forms (hR x hx).1 (hR x hx).2
      obtain ⟨r1, r2⟩ := hR x hx
      have h0 : 0 ≤ x := hc.1.trans hx.1
      have h3 : x ≤ 3 / 10 := hx.2.trans hc.2.2
      have hx4 : 1 / 4 ≤ x := by nlinarith [hab.2]
      rw [hwv, hgv] at r2
      have r3 : a i * x - 1 / 4 ≤ 1 / 25 := by
        have : -(-1 / 6 : ℝ) * x / (2 * (271 / 400)) ≤ 1 / 25 := by
          rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
      rw [eA', eB', eD', eE', hwv, hgv]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩
  · -- region 4
    have hR : ∀ x ∈ Set.Icc (c3 i) (q i), 0 ≤ x ∧ -g * x / (2 * w) ≤ a i * x - 1 / 4 := by
      intro x hx
      have e3 := c3_eq i
      have hs : 0 ≤ a i + g / (2 * w) := by rw [hwv, hgv]; nlinarith
      refine ⟨hc.1.trans (hc.2.1.trans hx.1), ?_⟩
      have : (a i * x - 1 / 4) - (-g * x / (2 * w)) = (a i + g / (2 * w)) * (x - c3 i) +
          ((a i * c3 i - 1 / 4) - (-g * c3 i / (2 * w))) := by ring
      rw [e3, sub_self, add_zero] at this
      nlinarith [mul_nonneg hs (by linarith [hx.1] : 0 ≤ x - c3 i)]
    refine region_chord i (lo := c3 i) (hi := q i) (A1 := 0) (B1 := 0) (D1 := 0) (E1 := 0) ?_ ?_ ?_
      (good_c3 i) (good_q i) hj gj gj1 h1 h2 hz3 hz2
    · norm_num
    · intro x hx x' hx'
      obtain ⟨a1, b1, d1, e1⟩ := R4_forms (hR x hx).1 (hR x hx).2
      obtain ⟨a2, b2, d2, e2⟩ := R4_forms (hR x' hx').1 (hR x' hx').2
      rw [a1, b1, d1, e1, a2, b2, d2, e2]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · intro x hx
      obtain ⟨eA', eB', eD', eE'⟩ := R4_forms (hR x hx).1 (hR x hx).2
      rw [eA', eB', eD', eE', hwv]
      norm_num [I]

/-- `λ f_i ≤ (3/(4w)) ∫ f₁` on the active part. -/
theorem act_ge (i : Fin 2) {z : ℝ} (hz1 : q i < z) (hz2 : z ≤ 5 / 8) : lam * fW i z ≤ actVal := by
  obtain ⟨j, hj, h1, h2⟩ := exists_cell (z := z) ⟨by linarith [q_pos i], hz2⟩
  have hjc : cutIdx i ≤ j := by
    by_contra hc
    push Not at hc
    have := gridPt_mono (show j + 1 ≤ cutIdx i by omega)
    unfold q at hz1
    linarith
  have hact : ∀ k, cutIdx i ≤ k → k ≤ n → allow + lam * (wit i k : ℝ) ≤ actVal := by
    intro k hk1 hk2
    apply chkAct_sound i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, cutIdx_zero] at hk1 ⊢
      have := all_act0 (k - 21311) (by simp [n] at hk2; omega)
      simp only at this
      rwa [show 21311 + (k - 21311) = k by omega] at this
    · simp only [Fin.mk_one, Fin.isValue, cutIdx_one] at hk1 ⊢
      have := all_act1 (k - 21607) (by simp [n] at hk2; omega)
      simp only at this
      rwa [show 21607 + (k - 21607) = k by omega] at this
  have a1 := hact j hjc hj.le
  have a2 := hact (j + 1) (by omega) hj
  rw [fW_eq, pl_cell _ hj h1 h2]
  have hx1 : (j : ℝ) ≤ (z + 3 / 8) * n := by
    rw [← pos_gridPt j]; exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num [n])
  have hx2 : (z + 3 / 8) * n ≤ (j : ℝ) + 1 := by
    have := pos_gridPt (j + 1); push_cast at this; rw [← this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num [n])
  have hl : 0 < lam := by unfold lam; norm_num
  have ha := allow_pos
  set θ := (z + 3 / 8) * (n : ℝ) - j
  have hθ0 : 0 ≤ θ := by simp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by simp only [θ]; linarith
  push_cast at a2
  nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left a2 hθ0]

/-- **Lemma 5** of signed-tower. -/
theorem lemma_5 : Lemma_5 := by
  refine ⟨fun i => ⟨fW_continuousOn i, fun z hz => fW_pos i hz⟩, fun i z hz => ?_⟩
  unfold T
  split_ifs with h
  · exact Tin_ge i hz.1 h
  · push Not at h
    exact act_ge i h hz.2

end LeanProofs.E142.SignedTower
