import LeanProofs.E142.PeriodicLifts.SevenRow

/-!
# periodic-lifts, Section 5.1: `23/90` is admissible at `(7, 2)` with `M = 4`

`X = {x ∈ [0,1) : {4x} < U_{⌊4x⌋}}` is the union of the four intervals `[p/4, p/4 + U_p/4)`, of measure
`(1/4) ∑ U_p = 23/90` exactly (no trimming is needed). The class of a column `(x_j)_{j<d}` is
`⌊4 ∑_j {4 x_j}⌋` (the paper's "bin the sum of the `y`-values over each column in intervals of width `1/4`"), at
most `4d` classes. In one class the column sums `S_i` lie in one interval of length `1/4`, so
`|Δ³ S_0| < 1`; by `seven_row`, `Δ³ S_0 = ∑_j s_j` with every `s_j ∈ {0,-1}`, so all `s_j = 0` and every row
`{4 x_{·,j}}` is a real quadratic.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset MeasureTheory

/-- The alphabet of Section 5.1. -/
def X7 : Set ℝ :=
  Set.Ico 0 (1 / 12) ∪ Set.Ico (1 / 4) (1 / 4 + (1 / 4 - 1 / 36) / 4) ∪
    Set.Ico (1 / 2) (1 / 2 + (1 / 4 - 1 / 180) / 4) ∪ Set.Ico (3 / 4) (3 / 4 + (1 / 4 - 1 / 36) / 4)

theorem mem_X7 {x : ℝ} (hx : x ∈ X7) :
    0 ≤ x ∧ x < 1 ∧ 0 ≤ ⌊4 * x⌋ ∧ ⌊4 * x⌋ ≤ 3 ∧ Int.fract (4 * x) < U7 ⌊4 * x⌋ := by
  simp only [X7, Set.mem_union, Set.mem_Ico] at hx
  have key : ∀ q : ℤ, (q : ℝ) ≤ 4 * x → 4 * x < q + U7 q → 0 ≤ q → q ≤ 3 →
      0 ≤ ⌊4 * x⌋ ∧ ⌊4 * x⌋ ≤ 3 ∧ Int.fract (4 * x) < U7 ⌊4 * x⌋ := by
    intro q h1 h2 hq0 hq3
    have hU := U7_le q
    have hf : ⌊4 * x⌋ = q := by
      rw [Int.floor_eq_iff]; exact ⟨h1, by linarith⟩
    refine ⟨by rw [hf]; exact hq0, by rw [hf]; exact hq3, ?_⟩
    rw [← Int.self_sub_floor, hf]; linarith
  rcases hx with ((h | h) | h) | h
  · exact ⟨by linarith [h.1], by linarith [h.2],
      key 0 (by push_cast; linarith [h.1]) (by simp [U7]; linarith [h.2]) le_rfl (by norm_num)⟩
  · exact ⟨by linarith [h.1], by linarith [h.2],
      key 1 (by push_cast; linarith [h.1]) (by simp [U7]; linarith [h.2]) (by norm_num) (by norm_num)⟩
  · exact ⟨by linarith [h.1], by linarith [h.2],
      key 2 (by push_cast; linarith [h.1]) (by simp [U7]; linarith [h.2]) (by norm_num) (by norm_num)⟩
  · exact ⟨by linarith [h.1], by linarith [h.2],
      key 3 (by push_cast; linarith [h.1]) (by simp [U7]; linarith [h.2]) (by norm_num) (by norm_num)⟩

theorem volume_X7 : volume X7 = ENNReal.ofReal (23 / 90) := by
  have dj : ∀ a b c e : ℝ, b ≤ c → Disjoint (Set.Ico a b) (Set.Ico c e) := fun a b c e h =>
    Set.disjoint_left.2 fun x h1 h2 => by simp only [Set.mem_Ico] at h1 h2; linarith [h1.2, h2.1]
  rw [X7, measure_union _ measurableSet_Ico, measure_union _ measurableSet_Ico,
    measure_union _ measurableSet_Ico]
  · simp only [Real.volume_Ico]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  · exact dj _ _ _ _ (by norm_num)
  · exact Set.disjoint_union_left.2 ⟨dj _ _ _ _ (by norm_num), dj _ _ _ _ (by norm_num)⟩
  · exact Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2 ⟨dj _ _ _ _ (by norm_num),
      dj _ _ _ _ (by norm_num)⟩, dj _ _ _ _ (by norm_num)⟩

theorem isIntervalUnion_X7 : IsIntervalUnion 4 X7 := by
  refine ⟨![Set.Ico 0 (1 / 12), Set.Ico (1 / 4) (1 / 4 + (1 / 4 - 1 / 36) / 4),
    Set.Ico (1 / 2) (1 / 2 + (1 / 4 - 1 / 180) / 4), Set.Ico (3 / 4) (3 / 4 + (1 / 4 - 1 / 36) / 4)],
    fun l => ?_, ?_⟩
  · fin_cases l <;> exact Set.ordConnected_Ico
  · ext x
    simp only [X7, Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, or_false]
    tauto

/-- The class of a column: `⌊4 ∑_j {4 x_j}⌋`. -/
noncomputable def cls7 {d : ℕ} (v : Fin d → ℝ) : ℕ := ⌊4 * ∑ j, Int.fract (4 * v j)⌋₊

theorem lifts_seven (d l : ℕ) : Lifts 7 2 4 {v : Fin d → ℝ | (∀ j, v j ∈ X7) ∧ cls7 v = l} := by
  intro x hx hcirc j
  have hX : ∀ i < 7, ∀ j', x i j' ∈ X7 := fun i hi j' => (hx i hi).1 j'
  have hcls : ∀ i < 7, cls7 (x i) = l := fun i hi => (hx i hi).2
  set Y : ℕ → Fin d → ℝ := fun i j' => Int.fract (4 * x i j') with hY
  -- each row: third differences `(-1)^i s` with `s ∈ {0,-1}`
  have hrow : ∀ j', ∃ s : ℤ, (s = 0 ∨ s = -1) ∧
      ∀ i < 4, Y (i + 3) j' - 3 * Y (i + 2) j' + 3 * Y (i + 1) j' - Y i j' = (-1) ^ i * s := by
    intro j'
    have hz : ∀ i, ∃ z : ℤ, i < 4 →
        x (i + 3) j' - 3 * x (i + 2) j' + 3 * x (i + 1) j' - x i j' = z := by
      intro i
      by_cases hi : i < 4
      · obtain ⟨z, hz⟩ := hcirc j' i (by omega)
        refine ⟨z, fun _ => ?_⟩
        rw [← hz, show (2 : ℕ) + 1 = 3 from rfl, fwdDiff_iter_three_apply]
      · exact ⟨0, fun h => absurd h hi⟩
    choose n hn using hz
    refine seven_row (fun i => Y i j') (fun i => ⌊4 * x i j'⌋) n (fun i hi => ?_) (fun i _ => Int.fract_nonneg _)
      (fun i hi => (mem_X7 (hX i hi j')).2.2.2.2) (fun i hi => ?_)
    · exact ⟨(mem_X7 (hX i hi j')).2.2.1, (mem_X7 (hX i hi j')).2.2.2.1⟩
    · simp only [hY, Int.floor_add_fract]
      rw [← hn i hi]; ring
  choose s hs01 hsT using hrow
  -- column sums
  set S : ℕ → ℝ := fun i => ∑ j', Y i j' with hS
  have hSl : ∀ i < 7, (l : ℝ) ≤ 4 * S i ∧ 4 * S i < l + 1 := by
    intro i hi
    have h := hcls i hi
    unfold cls7 at h
    have h0 : 0 ≤ 4 * S i := mul_nonneg (by norm_num) (sum_nonneg fun j' _ => Int.fract_nonneg _)
    rw [← h]
    exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
  have hΔ : S 3 - 3 * S 2 + 3 * S 1 - S 0 = ∑ j', (s j' : ℝ) := by
    calc S 3 - 3 * S 2 + 3 * S 1 - S 0
        = ∑ j', (Y (0 + 3) j' - 3 * Y (0 + 2) j' + 3 * Y (0 + 1) j' - Y 0 j') := by
          simp only [hS, sum_sub_distrib, sum_add_distrib, mul_sum]
      _ = ∑ j', (s j' : ℝ) := sum_congr rfl fun j' _ => by rw [hsT j' 0 (by norm_num)]; simp
  have hlow : -1 < ∑ j', (s j' : ℝ) := by
    rw [← hΔ]
    have := hSl 0 (by norm_num); have := hSl 1 (by norm_num)
    have := hSl 2 (by norm_num); have := hSl 3 (by norm_num)
    linarith
  have hs0 : ∀ j', s j' = 0 := by
    intro j'
    rcases hs01 j' with h | h
    · exact h
    exfalso
    have hle : ∀ j'', (s j'' : ℝ) ≤ 0 := fun j'' => by rcases hs01 j'' with h' | h' <;> simp [h']
    have : ∑ j'', (s j'' : ℝ) ≤ s j' := by
      rw [← add_sum_erase _ _ (mem_univ j')]
      linarith [sum_nonpos fun j'' (_ : j'' ∈ univ.erase j') => hle j'']
    rw [h] at this; push_cast at this; linarith
  intro i hi
  show (fwdDiff 1)^[3] (fun i => Int.fract ((4 : ℕ) * x i j)) i = 0
  rw [fwdDiff_iter_three_apply]
  have := hsT j i (by omega)
  rw [hs0 j] at this
  simpa [hY] using this

/-- **Section 5.1** (no number in the paper): `23/90` is admissible at `(7, 2)` with `M = 4`. -/
theorem admissible_seven : AdmissibleWith 7 2 4 (23 / 90) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 4, 4, 1, 1, fun d _ => ?_⟩
  refine ⟨X7, fun x hx => ⟨(mem_X7 hx).1, (mem_X7 hx).2.1⟩, isIntervalUnion_X7, ?_, cls7, ?_,
    fun l => lifts_seven d l⟩
  · rw [volume_X7, ENNReal.toReal_ofReal (by norm_num)]
    have : (0 : ℝ) ≤ 4 / d := by positivity
    linarith
  · intro v _
    have hsum : ∑ j, Int.fract (4 * v j) ≤ d := by
      calc ∑ j, Int.fract (4 * v j) ≤ ∑ _j : Fin d, (1 : ℝ) :=
            sum_le_sum fun j _ => (Int.fract_lt_one _).le
        _ = d := by simp
    have h0 : 0 ≤ 4 * ∑ j, Int.fract (4 * v j) :=
      mul_nonneg (by norm_num) (sum_nonneg fun j _ => Int.fract_nonneg _)
    calc (cls7 v : ℝ) ≤ 4 * ∑ j, Int.fract (4 * v j) := Nat.floor_le h0
      _ ≤ 4 * d := by linarith
      _ = 4 * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]

end LeanProofs.E142.PeriodicLifts
