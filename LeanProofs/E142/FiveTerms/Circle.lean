import LeanProofs.E142.FiveTerms.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# five-terms, Lemma 2 (the weighted circle lemma)

Route: write `sᵢ = sRep xᵢ ∈ [-1/3, 1/3)`, `|sᵢ| ≥ η`. Consecutive differences of the `sᵢ` agree modulo one,
so each `(s_{i+1} - s_i) - (s_1 - s_0)` is an integer in `{-1, 0, 1}`. A case split on these three integers
and on the signs of the `sᵢ` leaves linear arithmetic in every case. This covers both cases of the paper's
proof (step `t ≤ 1/3`: real progression; `t > 1/3`: alternating signs) without the reversal step.
-/

namespace LeanProofs.E142.FiveTerms

theorem sRep_ge (x : ℝ) : -1 / 2 ≤ sRep x := by
  unfold sRep; have := Int.floor_le (x + 1 / 2); linarith

theorem sRep_lt (x : ℝ) : sRep x < 1 / 2 := by
  unfold sRep; have := Int.lt_floor_add_one (x + 1 / 2); linarith

theorem sub_sRep (x : ℝ) : x - sRep x = (⌊x + 1 / 2⌋ : ℝ) := by unfold sRep; ring

theorem fract_two_mul_eq (x : ℝ) : Int.fract (2 * x) = Int.fract (2 * sRep x) := by
  have : 2 * x = 2 * sRep x + ((2 * ⌊x + 1 / 2⌋ : ℤ) : ℝ) := by push_cast; unfold sRep; ring
  rw [this, Int.fract_add_intCast]

theorem fract_two_of_neg {s : ℝ} (h1 : -1 / 2 ≤ s) (h2 : s < 0) : Int.fract (2 * s) = 2 * s + 1 := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith, -1, by push_cast; ring⟩

theorem fract_two_of_nonneg {s : ℝ} (h1 : 0 ≤ s) (h2 : s < 1 / 2) : Int.fract (2 * s) = 2 * s := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith, 0, by push_cast; ring⟩

/-- An integer strictly between `-2` and `2` (as a real) is `-1`, `0` or `1`. -/
theorem int_trichotomy {z : ℤ} (h1 : -2 < (z : ℝ)) (h2 : (z : ℝ) < 2) : z = -1 ∨ z = 0 ∨ z = 1 := by
  have a : -2 < z := by exact_mod_cast h1
  have b : z < 2 := by exact_mod_cast h2
  omega

/-- The value of `{2s}` on `[-1/3, 1/3)` away from `0`, with `|s|`. -/
theorem sign_cases {η s : ℝ} (h1 : -1 / 3 ≤ s) (h2 : s < 1 / 3) (h3 : s ≤ -η ∨ η ≤ s) (hη : 0 < η) :
    (s ≤ -η ∧ |s| = -s ∧ Int.fract (2 * s) = 2 * s + 1) ∨
    (η ≤ s ∧ |s| = s ∧ Int.fract (2 * s) = 2 * s) := by
  rcases h3 with h3 | h3
  · exact Or.inl ⟨h3, abs_of_neg (by linarith), fract_two_of_neg (by linarith) (by linarith)⟩
  · exact Or.inr ⟨h3, abs_of_pos (by linarith), fract_two_of_nonneg (by linarith) (by linarith)⟩

/-- The three possible patterns of integer offsets. -/
theorem offsets {s0 s1 s2 s3 s4 : ℝ} {z2 z3 z4 : ℤ}
    (b0 : -1 / 3 ≤ s0 ∧ s0 < 1 / 3) (b1 : -1 / 3 ≤ s1 ∧ s1 < 1 / 3) (b2 : -1 / 3 ≤ s2 ∧ s2 < 1 / 3)
    (b3 : -1 / 3 ≤ s3 ∧ s3 < 1 / 3) (b4 : -1 / 3 ≤ s4 ∧ s4 < 1 / 3)
    (h2 : s2 - s1 - (s1 - s0) = z2) (h3 : s3 - s2 - (s1 - s0) = z3) (h4 : s4 - s3 - (s1 - s0) = z4) :
    (z2 = 0 ∧ z3 = 0 ∧ z4 = 0) ∨ (z2 = -1 ∧ z3 = 0 ∧ z4 = -1) ∨ (z2 = 1 ∧ z3 = 0 ∧ z4 = 1) := by
  obtain ⟨b0l, b0u⟩ := b0; obtain ⟨b1l, b1u⟩ := b1; obtain ⟨b2l, b2u⟩ := b2
  obtain ⟨b3l, b3u⟩ := b3; obtain ⟨b4l, b4u⟩ := b4
  rcases int_trichotomy (z := z2) (by linarith) (by linarith) with rfl | rfl | rfl <;>
  rcases int_trichotomy (z := z3) (by linarith) (by linarith) with rfl | rfl | rfl <;>
  rcases int_trichotomy (z := z4) (by linarith) (by linarith) with rfl | rfl | rfl <;>
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at h2 h3 h4 <;>
  first | (exfalso; linarith) | simp

set_option maxHeartbeats 2000000 in
/-- The real-variable core of Lemma 2 for the offset pattern `(0, 0, 0)`. -/
theorem core_zero {η s0 s1 s2 s3 s4 : ℝ} (hη : 0 < η)
    (b0 : -1 / 3 ≤ s0 ∧ s0 < 1 / 3 ∧ (s0 ≤ -η ∨ η ≤ s0))
    (b1 : -1 / 3 ≤ s1 ∧ s1 < 1 / 3 ∧ (s1 ≤ -η ∨ η ≤ s1))
    (b2 : -1 / 3 ≤ s2 ∧ s2 < 1 / 3 ∧ (s2 ≤ -η ∨ η ≤ s2))
    (b3 : -1 / 3 ≤ s3 ∧ s3 < 1 / 3 ∧ (s3 ≤ -η ∨ η ≤ s3))
    (b4 : -1 / 3 ≤ s4 ∧ s4 < 1 / 3 ∧ (s4 ≤ -η ∨ η ≤ s4))
    (h2 : s2 - s1 - (s1 - s0) = 0) (h3 : s3 - s2 - (s1 - s0) = 0) (h4 : s4 - s3 - (s1 - s0) = 0) :
    0 ≤ |s0| + |s4| - 2 * |s2| ∧
    (|s0| + |s4| - 2 * |s2| < 2 * η →
      Int.fract (2 * s2) = Int.fract (2 * s0) + 2 * (Int.fract (2 * s1) - Int.fract (2 * s0)) ∧
      Int.fract (2 * s3) = Int.fract (2 * s0) + 3 * (Int.fract (2 * s1) - Int.fract (2 * s0)) ∧
      Int.fract (2 * s4) = Int.fract (2 * s0) + 4 * (Int.fract (2 * s1) - Int.fract (2 * s0))) := by
  obtain ⟨b0l, b0u, b0s⟩ := b0; obtain ⟨b1l, b1u, b1s⟩ := b1; obtain ⟨b2l, b2u, b2s⟩ := b2
  obtain ⟨b3l, b3u, b3s⟩ := b3; obtain ⟨b4l, b4u, b4s⟩ := b4
  rcases sign_cases b0l b0u b0s hη with ⟨n0, a0, f0⟩ | ⟨n0, a0, f0⟩ <;>
  rcases sign_cases b1l b1u b1s hη with ⟨n1, a1, f1⟩ | ⟨n1, a1, f1⟩ <;>
  rcases sign_cases b2l b2u b2s hη with ⟨n2, a2, f2⟩ | ⟨n2, a2, f2⟩ <;>
  rcases sign_cases b3l b3u b3s hη with ⟨n3, a3, f3⟩ | ⟨n3, a3, f3⟩ <;>
  rcases sign_cases b4l b4u b4s hη with ⟨n4, a4, f4⟩ | ⟨n4, a4, f4⟩ <;>
  rw [a0, a2, a4, f0, f1, f2, f3, f4] <;>
  clear a0 a1 a2 a3 a4 f0 f1 f2 f3 f4 b0s b1s b2s b3s b4s <;>
  exact ⟨by linarith, fun hJ => ⟨by linarith, by linarith, by linarith⟩⟩

set_option maxHeartbeats 2000000 in
/-- The real-variable core of Lemma 2 for the offset pattern `(-1, 0, -1)`. -/
theorem core_neg {η s0 s1 s2 s3 s4 : ℝ} (hη : 0 < η)
    (b0 : -1 / 3 ≤ s0 ∧ s0 < 1 / 3 ∧ (s0 ≤ -η ∨ η ≤ s0))
    (b1 : -1 / 3 ≤ s1 ∧ s1 < 1 / 3 ∧ (s1 ≤ -η ∨ η ≤ s1))
    (b2 : -1 / 3 ≤ s2 ∧ s2 < 1 / 3 ∧ (s2 ≤ -η ∨ η ≤ s2))
    (b3 : -1 / 3 ≤ s3 ∧ s3 < 1 / 3 ∧ (s3 ≤ -η ∨ η ≤ s3))
    (b4 : -1 / 3 ≤ s4 ∧ s4 < 1 / 3 ∧ (s4 ≤ -η ∨ η ≤ s4))
    (h2 : s2 - s1 - (s1 - s0) = -1) (h3 : s3 - s2 - (s1 - s0) = 0) (h4 : s4 - s3 - (s1 - s0) = -1) :
    0 ≤ |s0| + |s4| - 2 * |s2| ∧
    (|s0| + |s4| - 2 * |s2| < 2 * η →
      Int.fract (2 * s2) = Int.fract (2 * s0) + 2 * (Int.fract (2 * s1) - Int.fract (2 * s0)) ∧
      Int.fract (2 * s3) = Int.fract (2 * s0) + 3 * (Int.fract (2 * s1) - Int.fract (2 * s0)) ∧
      Int.fract (2 * s4) = Int.fract (2 * s0) + 4 * (Int.fract (2 * s1) - Int.fract (2 * s0))) := by
  obtain ⟨b0l, b0u, b0s⟩ := b0; obtain ⟨b1l, b1u, b1s⟩ := b1; obtain ⟨b2l, b2u, b2s⟩ := b2
  obtain ⟨b3l, b3u, b3s⟩ := b3; obtain ⟨b4l, b4u, b4s⟩ := b4
  rcases sign_cases b0l b0u b0s hη with ⟨n0, a0, f0⟩ | ⟨n0, a0, f0⟩ <;>
  rcases sign_cases b1l b1u b1s hη with ⟨n1, a1, f1⟩ | ⟨n1, a1, f1⟩ <;>
  rcases sign_cases b2l b2u b2s hη with ⟨n2, a2, f2⟩ | ⟨n2, a2, f2⟩ <;>
  rcases sign_cases b3l b3u b3s hη with ⟨n3, a3, f3⟩ | ⟨n3, a3, f3⟩ <;>
  rcases sign_cases b4l b4u b4s hη with ⟨n4, a4, f4⟩ | ⟨n4, a4, f4⟩ <;>
  rw [a0, a2, a4, f0, f1, f2, f3, f4] <;>
  clear a0 a1 a2 a3 a4 f0 f1 f2 f3 f4 b0s b1s b2s b3s b4s <;>
  exact ⟨by linarith, fun hJ => ⟨by linarith, by linarith, by linarith⟩⟩

set_option maxHeartbeats 2000000 in
/-- The real-variable core of Lemma 2 for the offset pattern `(1, 0, 1)`. -/
theorem core_pos {η s0 s1 s2 s3 s4 : ℝ} (hη : 0 < η)
    (b0 : -1 / 3 ≤ s0 ∧ s0 < 1 / 3 ∧ (s0 ≤ -η ∨ η ≤ s0))
    (b1 : -1 / 3 ≤ s1 ∧ s1 < 1 / 3 ∧ (s1 ≤ -η ∨ η ≤ s1))
    (b2 : -1 / 3 ≤ s2 ∧ s2 < 1 / 3 ∧ (s2 ≤ -η ∨ η ≤ s2))
    (b3 : -1 / 3 ≤ s3 ∧ s3 < 1 / 3 ∧ (s3 ≤ -η ∨ η ≤ s3))
    (b4 : -1 / 3 ≤ s4 ∧ s4 < 1 / 3 ∧ (s4 ≤ -η ∨ η ≤ s4))
    (h2 : s2 - s1 - (s1 - s0) = 1) (h3 : s3 - s2 - (s1 - s0) = 0) (h4 : s4 - s3 - (s1 - s0) = 1) :
    0 ≤ |s0| + |s4| - 2 * |s2| ∧
    (|s0| + |s4| - 2 * |s2| < 2 * η →
      Int.fract (2 * s2) = Int.fract (2 * s0) + 2 * (Int.fract (2 * s1) - Int.fract (2 * s0)) ∧
      Int.fract (2 * s3) = Int.fract (2 * s0) + 3 * (Int.fract (2 * s1) - Int.fract (2 * s0)) ∧
      Int.fract (2 * s4) = Int.fract (2 * s0) + 4 * (Int.fract (2 * s1) - Int.fract (2 * s0))) := by
  obtain ⟨b0l, b0u, b0s⟩ := b0; obtain ⟨b1l, b1u, b1s⟩ := b1; obtain ⟨b2l, b2u, b2s⟩ := b2
  obtain ⟨b3l, b3u, b3s⟩ := b3; obtain ⟨b4l, b4u, b4s⟩ := b4
  rcases sign_cases b0l b0u b0s hη with ⟨n0, a0, f0⟩ | ⟨n0, a0, f0⟩ <;>
  rcases sign_cases b1l b1u b1s hη with ⟨n1, a1, f1⟩ | ⟨n1, a1, f1⟩ <;>
  rcases sign_cases b2l b2u b2s hη with ⟨n2, a2, f2⟩ | ⟨n2, a2, f2⟩ <;>
  rcases sign_cases b3l b3u b3s hη with ⟨n3, a3, f3⟩ | ⟨n3, a3, f3⟩ <;>
  rcases sign_cases b4l b4u b4s hη with ⟨n4, a4, f4⟩ | ⟨n4, a4, f4⟩ <;>
  rw [a0, a2, a4, f0, f1, f2, f3, f4] <;>
  clear a0 a1 a2 a3 a4 f0 f1 f2 f3 f4 b0s b1s b2s b3s b4s <;>
  exact ⟨by linarith, fun hJ => ⟨by linarith, by linarith, by linarith⟩⟩

theorem core {z : ℝ} {η s0 s1 s2 s3 s4 : ℝ} (hη : 0 < η) (hz : z = 0 ∨ z = -1 ∨ z = 1)
    (b0 : -1 / 3 ≤ s0 ∧ s0 < 1 / 3 ∧ (s0 ≤ -η ∨ η ≤ s0))
    (b1 : -1 / 3 ≤ s1 ∧ s1 < 1 / 3 ∧ (s1 ≤ -η ∨ η ≤ s1))
    (b2 : -1 / 3 ≤ s2 ∧ s2 < 1 / 3 ∧ (s2 ≤ -η ∨ η ≤ s2))
    (b3 : -1 / 3 ≤ s3 ∧ s3 < 1 / 3 ∧ (s3 ≤ -η ∨ η ≤ s3))
    (b4 : -1 / 3 ≤ s4 ∧ s4 < 1 / 3 ∧ (s4 ≤ -η ∨ η ≤ s4))
    (h2 : s2 - s1 - (s1 - s0) = z) (h3 : s3 - s2 - (s1 - s0) = 0) (h4 : s4 - s3 - (s1 - s0) = z) :
    0 ≤ |s0| + |s4| - 2 * |s2| ∧
    (|s0| + |s4| - 2 * |s2| < 2 * η →
      Int.fract (2 * s2) = Int.fract (2 * s0) + 2 * (Int.fract (2 * s1) - Int.fract (2 * s0)) ∧
      Int.fract (2 * s3) = Int.fract (2 * s0) + 3 * (Int.fract (2 * s1) - Int.fract (2 * s0)) ∧
      Int.fract (2 * s4) = Int.fract (2 * s0) + 4 * (Int.fract (2 * s1) - Int.fract (2 * s0))) := by
  rcases hz with rfl | rfl | rfl
  · exact core_zero hη b0 b1 b2 b3 b4 h2 h3 h4
  · exact core_neg hη b0 b1 b2 b3 b4 h2 h3 h4
  · exact core_pos hη b0 b1 b2 b3 b4 h2 h3 h4

theorem lemma_2 : Lemma_2 := by
  intro η hη0 hη1 x ⟨t, ht⟩ hX
  have hdiff : ∀ i : Fin 4, ∃ z : ℤ, (sRep (x i.succ) - sRep (x i.castSucc)) -
      (sRep (x 1) - sRep (x 0)) = z := by
    intro i
    obtain ⟨m, hm⟩ := ht i
    obtain ⟨m0, hm0⟩ := ht 0
    refine ⟨m - m0 - ⌊x i.succ + 1 / 2⌋ + ⌊x i.castSucc + 1 / 2⌋ + ⌊x 1 + 1 / 2⌋ - ⌊x 0 + 1 / 2⌋, ?_⟩
    have e1 := sub_sRep (x i.succ); have e2 := sub_sRep (x i.castSucc)
    have e3 := sub_sRep (x 1); have e4 := sub_sRep (x 0)
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hm0
    push_cast
    linarith
  have hb : ∀ i, -1 / 3 ≤ sRep (x i) ∧ sRep (x i) < 1 / 3 ∧ (sRep (x i) ≤ -η ∨ η ≤ sRep (x i)) := by
    intro i
    rcases hX i with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a, by linarith, Or.inl b⟩
    · exact ⟨by linarith, b, Or.inr a⟩
  obtain ⟨z2, hz2⟩ := hdiff 1
  obtain ⟨z3, hz3⟩ := hdiff 2
  obtain ⟨z4, hz4⟩ := hdiff 3
  simp only [show (1 : Fin 4).succ = 2 from rfl, show (1 : Fin 4).castSucc = 1 from rfl,
    show (2 : Fin 4).succ = 3 from rfl, show (2 : Fin 4).castSucc = 2 from rfl,
    show (3 : Fin 4).succ = 4 from rfl, show (3 : Fin 4).castSucc = 3 from rfl] at hz2 hz3 hz4
  have pat := offsets ⟨(hb 0).1, (hb 0).2.1⟩ ⟨(hb 1).1, (hb 1).2.1⟩ ⟨(hb 2).1, (hb 2).2.1⟩
    ⟨(hb 3).1, (hb 3).2.1⟩ ⟨(hb 4).1, (hb 4).2.1⟩ hz2 hz3 hz4
  have C : ∃ z : ℝ, (z = 0 ∨ z = -1 ∨ z = 1) ∧
      sRep (x 2) - sRep (x 1) - (sRep (x 1) - sRep (x 0)) = z ∧
      sRep (x 3) - sRep (x 2) - (sRep (x 1) - sRep (x 0)) = 0 ∧
      sRep (x 4) - sRep (x 3) - (sRep (x 1) - sRep (x 0)) = z := by
    rcases pat with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨0, Or.inl rfl, by simpa using hz2, by simpa using hz3, by simpa using hz4⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by simpa using hz2, by simpa using hz3, by simpa using hz4⟩
    · exact ⟨1, Or.inr (Or.inr rfl), by simpa using hz2, by simpa using hz3, by simpa using hz4⟩
  obtain ⟨z, hz, h2, h3, h4⟩ := C
  obtain ⟨J0, Jy⟩ := core hη0 hz (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) h2 h3 h4
  refine ⟨J0, fun hJ => ?_⟩
  obtain ⟨y2, y3, y4⟩ := Jy hJ
  refine ⟨Int.fract (2 * x 0), Int.fract (2 * x 1) - Int.fract (2 * x 0), fun i => ?_⟩
  simp only [← fract_two_mul_eq] at y2 y3 y4
  fin_cases i <;> simp <;> linarith

end LeanProofs.E142.FiveTerms
