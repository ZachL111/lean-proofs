import LeanProofs.Standalone.NonuniformCrootSisask.RmaxFacts
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The dyadic level sets of Theorem 2 (source lines 418-431)

For a nonnegative `h` with `∑ h² = 1`, `M = max h > 0`, every `x` with `h x > 0` gets the level `j` with
`2^{-(j+1)} M < h x ≤ 2^{-j} M`; `h_j = h 1_{A_j}`, `w_j² = ‖h_j‖₂²`. This file proves the per-level estimates
`2^{-j} M √|A_j| ≤ 2 w_j` (squared), `‖h_j‖₁ ≤ 2^{j+1} M⁻¹ w_j²`, and the decomposition `h = ∑ h_j`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

section Levels

variable (h : G → ℝ) (M : ℝ)

lemma exists_level (hM : 0 < M) {x : G} (hx : 0 < h x) : ∃ j : ℕ, M / 2 ^ (j + 1) < h x := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / h x) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hx] at hn
  calc M < 2 ^ n * h x := by linarith
    _ ≤ h x * 2 ^ (n + 1) := by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]

open Classical in
/-- The level of `x`: the least `j` with `M / 2^{j+1} < h x` (and `0` when `h x ≤ 0`). -/
noncomputable def level (hM : 0 < M) (x : G) : ℕ :=
  if hx : 0 < h x then Nat.find (exists_level h M hM hx) else 0

lemma level_lower (hM : 0 < M) {x : G} (hx : 0 < h x) : M / 2 ^ (level h M hM x + 1) < h x := by
  classical
  unfold level
  rw [dif_pos hx]
  exact Nat.find_spec (exists_level h M hM hx)

lemma level_upper (hM : 0 < M) (hhM : ∀ y, h y ≤ M) {x : G} (hx : 0 < h x) :
    h x ≤ M / 2 ^ (level h M hM x) := by
  classical
  have hdef : level h M hM x = Nat.find (exists_level h M hM hx) := by unfold level; rw [dif_pos hx]
  rcases hlev : level h M hM x with _ | j
  · simpa using hhM x
  · have hlt : j < Nat.find (exists_level h M hM hx) := by omega
    have := Nat.find_min (exists_level h M hM hx) hlt
    exact not_lt.1 this

open Classical in
/-- The level piece `h_j = h 1_{A_j}`. -/
noncomputable def piece (hM : 0 < M) (j : ℕ) (x : G) : ℝ :=
  if 0 < h x ∧ level h M hM x = j then h x else 0

open Classical in
/-- The level set `A_j`. -/
noncomputable def levelSet (hM : 0 < M) (j : ℕ) : Finset G :=
  univ.filter (fun x => 0 < h x ∧ level h M hM x = j)

open Classical in
/-- The finite set of occupied levels. -/
noncomputable def levels (hM : 0 < M) : Finset ℕ :=
  (univ.filter (fun x => 0 < h x)).image (level h M hM)

lemma piece_nonneg (hM : 0 < M) (hh : ∀ x, 0 ≤ h x) (j : ℕ) (x : G) : 0 ≤ piece h M hM j x := by
  classical
  unfold piece; split_ifs <;> simp [hh x]

lemma piece_le (hM : 0 < M) (hhM : ∀ y, h y ≤ M) (j : ℕ) (x : G) :
    piece h M hM j x ≤ M / 2 ^ j * ind (levelSet h M hM j) x := by
  classical
  unfold piece ind levelSet
  by_cases hc : 0 < h x ∧ level h M hM x = j
  · rw [if_pos hc, if_pos (by simpa using hc), mul_one]
    have := level_upper h M hM hhM hc.1
    rwa [hc.2] at this
  · rw [if_neg hc, if_neg (by simpa using hc), mul_zero]

lemma piece_le' (hM : 0 < M) (hhM : ∀ y, h y ≤ M) (j : ℕ) (x : G) : piece h M hM j x ≤ M / 2 ^ j := by
  refine (piece_le h M hM hhM j x).trans ?_
  have := ind_le_one (levelSet h M hM j) x
  have := ind_nonneg (levelSet h M hM j) x
  have : 0 ≤ M / 2 ^ j := by positivity
  nlinarith

lemma sum_piece (hM : 0 < M) (hh : ∀ x, 0 ≤ h x) (x : G) : ∑ j ∈ levels h M hM, piece h M hM j x = h x := by
  classical
  unfold piece
  by_cases hx : 0 < h x
  · have hmem : level h M hM x ∈ levels h M hM := by
      unfold levels; exact mem_image.2 ⟨x, by simpa using hx, rfl⟩
    simp only [hx, true_and]
    rw [Finset.sum_ite_eq (levels h M hM) (level h M hM x) (fun _ => h x), if_pos hmem]
  · have h0 : h x = 0 := le_antisymm (not_lt.1 hx) (hh x)
    simp [hx, h0]

lemma sum_piece_sq (hM : 0 < M) (hh : ∀ x, 0 ≤ h x) (x : G) :
    ∑ j ∈ levels h M hM, piece h M hM j x ^ 2 = h x ^ 2 := by
  classical
  unfold piece
  by_cases hx : 0 < h x
  · have hmem : level h M hM x ∈ levels h M hM := by
      unfold levels; exact mem_image.2 ⟨x, by simpa using hx, rfl⟩
    simp only [hx, true_and]
    have : ∀ j, (if level h M hM x = j then h x else 0) ^ 2 = if level h M hM x = j then h x ^ 2 else 0 :=
      fun j => by split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_ite_eq (levels h M hM) (level h M hM x) (fun _ => h x ^ 2), if_pos hmem]
  · have h0 : h x = 0 := le_antisymm (not_lt.1 hx) (hh x)
    simp [hx, h0]

/-- `w_j² = ‖h_j‖₂²`. -/
noncomputable def w2 (hM : 0 < M) (j : ℕ) : ℝ := ∑ x, piece h M hM j x ^ 2

lemma w2_nonneg (hM : 0 < M) (j : ℕ) : 0 ≤ w2 h M hM j := sum_nonneg fun _ _ => sq_nonneg _

lemma sum_w2 (hM : 0 < M) (hh : ∀ x, 0 ≤ h x) (hh1 : ∑ x, h x ^ 2 = 1) :
    ∑ j ∈ levels h M hM, w2 h M hM j = 1 := by
  unfold w2
  rw [Finset.sum_comm]
  simp_rw [sum_piece_sq h M hM hh]
  exact hh1

lemma card_levelSet_le (hM : 0 < M) (j : ℕ) :
    (M / 2 ^ j) ^ 2 * ((levelSet h M hM j).card : ℝ) ≤ 4 * w2 h M hM j := by
  classical
  have hw : w2 h M hM j = ∑ x ∈ levelSet h M hM j, h x ^ 2 := by
    unfold w2 levelSet piece
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hw, mul_comm, ← nsmul_eq_mul, ← sum_const, mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hx' : 0 < h x ∧ level h M hM x = j := by simpa [levelSet] using hx
  have hlow := level_lower h M hM hx'.1
  rw [hx'.2] at hlow
  have hpos : 0 ≤ M / 2 ^ (j + 1) := by positivity
  have e : M / 2 ^ j = 2 * (M / 2 ^ (j + 1)) := by rw [pow_succ]; field_simp
  rw [e]
  nlinarith

lemma sum_piece_le (hM : 0 < M) (j : ℕ) :
    ∑ x, piece h M hM j x ≤ 2 ^ (j + 1) / M * w2 h M hM j := by
  classical
  unfold w2
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold piece
  split_ifs with hc
  · have hlow := level_lower h M hM hc.1
    rw [hc.2] at hlow
    have h2 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
    rw [div_lt_iff₀ h2] at hlow
    rw [div_mul_eq_mul_div, le_div_iff₀ hM]
    nlinarith [hc.1]
  · simp

lemma levelSet_subset (hM : 0 < M) {A : Finset G} (hA : ∀ x, x ∉ A → h x = 0) (j : ℕ) :
    levelSet h M hM j ⊆ A := by
  classical
  intro x hx
  have hx' : 0 < h x ∧ level h M hM x = j := by simpa [levelSet] using hx
  by_contra hxA
  have := hA x hxA
  linarith [hx'.1]

end Levels

end LeanProofs.Standalone.NonuniformCrootSisask
