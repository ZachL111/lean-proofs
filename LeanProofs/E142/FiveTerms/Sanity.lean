import LeanProofs.E142.FiveTerms.Circle
import LeanProofs.E142.FiveTerms.Combine
import LeanProofs.E142.FiveTerms.InnerDet

/-!
# Sanity lemmas for the definitions of five-terms, and non-vacuity witnesses
-/

namespace LeanProofs.E142.FiveTerms

/-- `sRep` depends only on the circle point: it is invariant under integer translation. -/
theorem sRep_add_int (x : ℝ) (m : ℤ) : sRep (x + m) = sRep x := by
  unfold sRep
  rw [show x + m + 1 / 2 = (x + 1 / 2) + m by ring, Int.floor_add_intCast]
  push_cast; ring

/-- `sRep x ∈ [-1/2, 1/2)` and differs from `x` by an integer. -/
theorem sRep_mem (x : ℝ) : -1 / 2 ≤ sRep x ∧ sRep x < 1 / 2 ∧ ∃ m : ℤ, x - sRep x = m :=
  ⟨sRep_ge x, sRep_lt x, ⌊x + 1 / 2⌋, sub_sRep x⟩

theorem sRep_quarter : sRep (1 / 4) = 1 / 4 := by
  unfold sRep; norm_num [Int.floor_eq_iff]

theorem sRep_three_quarters : sRep (3 / 4) = -1 / 4 := by
  unfold sRep
  have : ⌊(3 / 4 : ℝ) + 1 / 2⌋ = 1 := by norm_num [Int.floor_eq_iff]
  rw [this]; norm_num

/-- `w(x) = |sRep x|` is the distance to the nearest integer (`‖x‖_𝕋`) for `x ∈ [0,1)`. -/
theorem abs_sRep_eq_min (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : |sRep x| = min x (1 - x) := by
  unfold sRep
  rcases lt_or_ge x (1 / 2) with h | h
  · have : ⌊x + 1 / 2⌋ = 0 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [this]; simp only [Int.cast_zero, sub_zero, abs_of_nonneg h0]
    exact (min_eq_left (by linarith)).symm
  · have : ⌊x + 1 / 2⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [this, abs_of_nonpos (by push_cast; linarith)]; push_cast
    rw [min_eq_right (by linarith)]; ring

/-- The circle-progression condition is invariant under integer changes of the representatives. -/
theorem isCircleProg5_shift (x : Fin 5 → ℝ) (m : Fin 5 → ℤ) :
    IsCircleProg5 x ↔ IsCircleProg5 (fun i => x i + m i) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    obtain ⟨k, hk⟩ := ht i
    exact ⟨k + m i.succ - m i.castSucc, by push_cast; linarith⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    obtain ⟨k, hk⟩ := ht i
    exact ⟨k - m i.succ + m i.castSucc, by push_cast at hk ⊢; linarith⟩

/-- `V` reads the base-`q` digits of `2n`: `2·5 = 10 = 101₃`. -/
theorem V_example : V 3 0 5 = 1 ∧ V 3 1 5 = 0 ∧ V 3 2 5 = 1 := by decide

/-- `0, 1, 4, 9, 16` is quadratic, `0, 1, 8, 27, 64` is not. -/
theorem isQuadratic5_examples :
    IsQuadratic5 ![0, 1, 4, 9, 16] ∧ ¬ IsQuadratic5 ![0, 1, 8, 27, 64] := by
  unfold IsQuadratic5; decide

/-- Non-vacuity of Lemma 2: `η = 1/10` and the constant progression at `1/4`. -/
theorem lemma_2_hypotheses_satisfiable :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 3 ∧ ∃ x : Fin 5 → ℝ, IsCircleProg5 x ∧ ∀ i, InX η (x i) := by
  refine ⟨1 / 10, by norm_num, by norm_num, fun _ => 1 / 4, ⟨0, fun _ => ⟨0, by simp⟩⟩, fun _ => ?_⟩
  right; rw [sRep_quarter]; norm_num

/-- The side conditions of Lemma 3 can be met for every `d`: take `q = 2d² + 1`. -/
theorem lemma_3_side_conditions (d : ℕ) : ∃ q : ℕ, Odd q ∧ d ^ 2 ≤ q :=
  ⟨2 * d ^ 2 + 1, ⟨d ^ 2, by ring⟩, by omega⟩

/-- `InX`: `1/4 ∈ X_{1/10}`, `0 ∉ X_{1/10}` (the gap around `0`), `1/2 ∉ X_{1/10}` (signed rep `-1/2 < -1/3`),
and `3/4 ∈ X_{1/10}` (signed rep `-1/4`). -/
theorem inX_examples : InX (1 / 10) (1 / 4) ∧ ¬ InX (1 / 10) 0 ∧ ¬ InX (1 / 10) (1 / 2) ∧
    InX (1 / 10) (3 / 4) := by
  have h0 : sRep 0 = 0 := by unfold sRep; norm_num [Int.floor_eq_iff]
  have h12 : sRep (1 / 2) = -1 / 2 := by
    unfold sRep
    have : ⌊(1 / 2 : ℝ) + 1 / 2⌋ = 1 := by norm_num [Int.floor_eq_iff]
    rw [this]; norm_num
  refine ⟨Or.inr ?_, ?_, ?_, Or.inl ?_⟩
  · rw [sRep_quarter]; norm_num
  · unfold InX; rw [h0]; norm_num
  · unfold InX; rw [h12]; norm_num
  · rw [sRep_three_quarters]; norm_num

/-- `IsRealProg5`: `1, 3, 5, 7, 9` is a real progression, `0, 1, 0, 1, 0` is not. -/
theorem isRealProg5_examples :
    IsRealProg5 (fun i => 1 + 2 * ((i : ℕ) : ℝ)) ∧ ¬ IsRealProg5 ![0, 1, 0, 1, 0] := by
  refine ⟨⟨1, 2, fun i => rfl⟩, ?_⟩
  rintro ⟨a, b, h⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp at h0 h1 h2
  linarith

/-- `energy q d n = ∑_{j<d} V_j(n)²`: for `q = 3`, `2·5 = 10 = 101₃`, so `E = 1 + 0 + 1 = 2`. -/
theorem energy_example : energy 3 3 5 = 2 := by decide

/-- `InShell` and `Avoids` (proof-internal, Lemma 4): with `ρ2 = 0` every point avoids, and a shell point
has coordinates below `Q`. -/
theorem avoids_zero (P t M : ℕ) (a : Fin t → ZMod P) : Avoids P t M 0 a :=
  fun _ _ _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem inShell_zero : InShell 5 2 1 1 0 (fun _ => 0) := by
  refine ⟨fun _ => by simp, ?_⟩
  simp

end LeanProofs.E142.FiveTerms
