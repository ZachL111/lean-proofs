import LeanProofs.Common.LiftsCore
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Allowed digits of an alphabet that is a union of intervals (periodic-lifts, proof of Lemma 2)

"Allow a digit `b` if its full cell `[b/q,(b+1)/q)` lies in `X_d`. There are at least `q(ρ - O(1/d)) - O(1)`
such digits." (lines 187-189). Here: if `X ⊆ [0,1)` is a union of at most `m` intervals, the number of cells
contained in `X` is at least `q · vol(X) - 2m`. A cell that meets `X` without being contained in it contains an
endpoint (infimum or supremum) of one of the intervals, and each of the `2m` endpoints lies in one cell.
-/

namespace LeanProofs

open Finset MeasureTheory

/-- The cell `[b/q, (b+1)/q)`. -/
def cell (q b : ℕ) : Set ℝ := Set.Ico ((b : ℝ) / q) (((b : ℝ) + 1) / q)

/-- The digits whose cell lies in `X`. -/
noncomputable def fullCells (q : ℕ) (X : Set ℝ) : Finset ℕ :=
  by classical exact (range q).filter (fun b => cell q b ⊆ X)

theorem floor_eq_of_mem_cell {q b : ℕ} (hq : 0 < q) {e : ℝ} (he : e ∈ cell q b) : ⌊(q : ℝ) * e⌋₊ = b := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := he
  rw [Nat.floor_eq_iff (by have : (0:ℝ) ≤ b / q := by positivity
                           nlinarith [mul_le_mul_of_nonneg_left h1 hq'.le])]
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hq'.le
    rwa [mul_div_cancel₀ _ hq'.ne'] at this
  · have := mul_lt_mul_of_pos_left h2 hq'
    rwa [mul_div_cancel₀ _ hq'.ne'] at this

theorem mem_cell_floor {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) : x ∈ cell q ⌊(q : ℝ) * x⌋₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := Nat.floor_le (show 0 ≤ (q : ℝ) * x by positivity)
  have h2 := Nat.lt_floor_add_one ((q : ℝ) * x)
  constructor
  · rw [div_le_iff₀ hq']; linarith
  · rw [lt_div_iff₀ hq']; linarith

theorem measure_cell (q b : ℕ) (hq : 0 < q) : volume (cell q b) = ENNReal.ofReal (1 / q) := by
  unfold cell
  rw [Real.volume_Ico]
  congr 1
  ring

/-- **Counting full cells.** For `X ⊆ [0,1)` a union of at most `m` intervals and `q ≥ 1`,
`#{b < q : [b/q,(b+1)/q) ⊆ X} ≥ q · vol(X) - 2m`. -/
theorem card_fullCells_ge {X : Set ℝ} {m q : ℕ} (hq : 0 < q) (hX : X ⊆ Set.Ico 0 1)
    (hU : IsIntervalUnion m X) :
    (q : ℝ) * (volume X).toReal - 2 * m ≤ ((fullCells q X).card : ℝ) := by
  classical
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨I, hIc, rfl⟩ := hU
  set X := ⋃ l, I l with hXdef
  set nonempty := (range q).filter (fun b => (X ∩ cell q b).Nonempty)
  -- (1) the measure of `X` is at most `#nonempty / q`
  have hvol : (volume X).toReal ≤ (nonempty.card : ℝ) / q := by
    have hsub : X ⊆ ⋃ b ∈ nonempty, X ∩ cell q b := by
      intro x hx
      have hx01 := hX hx
      have hb : ⌊(q : ℝ) * x⌋₊ < q := by
        rw [Nat.floor_lt (by have := hx01.1; positivity)]
        nlinarith [hx01.2]
      refine Set.mem_biUnion (x := ⌊(q : ℝ) * x⌋₊) ?_ ⟨hx, mem_cell_floor hq hx01.1⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hb, ⟨x, hx, mem_cell_floor hq hx01.1⟩⟩
    have h1 : volume X ≤ ∑ b ∈ nonempty, volume (X ∩ cell q b) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have h2 : ∑ b ∈ nonempty, volume (X ∩ cell q b) ≤ ∑ _b ∈ nonempty, ENNReal.ofReal (1 / q) :=
      Finset.sum_le_sum fun b _ => (measure_mono Set.inter_subset_right).trans (measure_cell q b hq).le
    have h3 := h1.trans h2
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h4
    simpa [div_eq_mul_inv] using h4
  -- (2) a nonempty cell is full or contains an endpoint
  set ep : Fin m × Bool → ℝ := fun p => if p.2 then sInf (I p.1) else sSup (I p.1)
  have hmixed : nonempty ⊆ fullCells q X ∪ (univ.image (fun p => ⌊(q : ℝ) * ep p⌋₊)) := by
    intro b hb
    obtain ⟨hbq, y, hyX, hyc⟩ := Finset.mem_filter.1 hb
    by_cases hfull : cell q b ⊆ X
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hbq, hfull⟩)
    · apply Finset.mem_union_right
      obtain ⟨z, hzc, hzX⟩ := Set.not_subset.1 hfull
      obtain ⟨l, hyl⟩ := Set.mem_iUnion.1 hyX
      have hzl : z ∉ I l := fun h => hzX (Set.mem_iUnion.2 ⟨l, h⟩)
      have hbdd : BddBelow (I l) ∧ BddAbove (I l) := by
        constructor
        · exact ⟨0, fun w hw => (hX (Set.mem_iUnion.2 ⟨l, hw⟩)).1⟩
        · exact ⟨1, fun w hw => (hX (Set.mem_iUnion.2 ⟨l, hw⟩)).2.le⟩
      rcases lt_or_gt_of_ne (show z ≠ y from fun h => hzl (h ▸ hyl)) with hzy | hzy
      · -- the infimum lies in `[z, y]`
        have hlow : ∀ w ∈ I l, z ≤ w := by
          intro w hw
          by_contra hwz
          push_neg at hwz
          exact hzl ((hIc l).out hw hyl ⟨hwz.le, hzy.le⟩)
        have e1 : z ≤ sInf (I l) := le_csInf ⟨y, hyl⟩ hlow
        have e2 : sInf (I l) ≤ y := csInf_le hbdd.1 hyl
        refine Finset.mem_image.2 ⟨(l, true), Finset.mem_univ _, ?_⟩
        apply floor_eq_of_mem_cell hq
        simp only [ep, if_true]
        exact ⟨hzc.1.trans e1, lt_of_le_of_lt e2 hyc.2⟩
      · have hup : ∀ w ∈ I l, w ≤ z := by
          intro w hw
          by_contra hwz
          push_neg at hwz
          exact hzl ((hIc l).out hyl hw ⟨hzy.le, hwz.le⟩)
        have e1 : sSup (I l) ≤ z := csSup_le ⟨y, hyl⟩ hup
        have e2 : y ≤ sSup (I l) := le_csSup hbdd.2 hyl
        refine Finset.mem_image.2 ⟨(l, false), Finset.mem_univ _, ?_⟩
        apply floor_eq_of_mem_cell hq
        simp only [ep, Bool.false_eq_true, if_false]
        exact ⟨hyc.1.trans e2, lt_of_le_of_lt e1 hzc.2⟩
  have hcard : (nonempty.card : ℝ) ≤ (fullCells q X).card + 2 * m := by
    have h1 := (Finset.card_le_card hmixed).trans (Finset.card_union_le _ _)
    have h2 : (univ.image (fun p : Fin m × Bool => ⌊(q : ℝ) * ep p⌋₊)).card ≤ 2 * m := by
      refine Finset.card_image_le.trans ?_
      simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
    have : nonempty.card ≤ (fullCells q X).card + 2 * m := by omega
    exact_mod_cast this
  have := (mul_le_mul_of_nonneg_left hvol hq'.le)
  rw [mul_div_cancel₀ _ hq'.ne'] at this
  linarith

/-- The prefix of an integer lies in the cell of its digit. -/
theorem prefixDigit_mem_cell (q j x : ℕ) (hq : 0 < q) : prefixDigit q j x ∈ cell q (x / q ^ j % q) := by
  have hm : x % q ^ (j + 1) = x % q ^ j + q ^ j * (x / q ^ j % q) := Nat.mod_pow_succ
  have hlt : x % q ^ j < q ^ j := Nat.mod_lt _ (by positivity)
  unfold prefixDigit cell
  rw [hm]
  have hqj : (0 : ℝ) < (q : ℝ) ^ j := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlt' : ((x % q ^ j : ℕ) : ℝ) < (q : ℝ) ^ j := by exact_mod_cast hlt
  have h0 : (0 : ℝ) ≤ ((x % q ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  rw [pow_succ]
  constructor
  · rw [div_le_div_iff₀ hq' (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) hq']; nlinarith

end LeanProofs
