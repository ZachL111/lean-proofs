import LeanProofs.Common.Clock

/-!
# Sanity lemmas for `LeanProofs.Common.Clock`
-/

namespace LeanProofs

open Finset Matrix

namespace Clock

variable {d : ℕ} {α : Type*} [Fintype α]

@[simp] theorem wordMat_nil (c : Clock d α) : c.wordMat [] = 1 := by simp [wordMat]

theorem wordMat_cons (c : Clock d α) (a : α) (w : List α) :
    c.wordMat (a :: w) = c.T a * c.wordMat w := by simp [wordMat]

theorem wordMat_append (c : Clock d α) (u v : List α) :
    c.wordMat (u ++ v) = c.wordMat u * c.wordMat v := by simp [wordMat]

theorem wordMat_replicate (c : Clock d α) (a : α) (n : ℕ) :
    c.wordMat (List.replicate n a) = c.T a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, wordMat_cons, ih, pow_succ']

/-- `P(τ = L) = μ T₀^{L-1} T₁ 𝟙`. -/
theorem firstTickProb_eq (c : Clock d (Fin 2)) (μ : Fin d → ℝ) (L : ℕ) :
    c.firstTickProb μ L = ∑ i, ∑ j, μ i * (c.T 0 ^ (L - 1) * c.T 1) i j := by
  simp only [firstTickProb, wordProb, wordMat_append, wordMat_replicate]
  congr 1; funext i; congr 1; funext j
  simp [wordMat]

/-- The row sums of a single letter matrix are at most one. -/
theorem rowSum_T_le (c : Clock d α) (a : α) (i : Fin d) : ∑ j, c.T a i j ≤ 1 := by
  rw [← c.stochastic i]
  exact single_le_sum (f := fun a => ∑ j, c.T a i j)
    (fun b _ => sum_nonneg fun j _ => c.nonneg b i j) (mem_univ a)

/-- Word matrices are nonnegative with row sums at most one. -/
theorem wordMat_nonneg_rowSum_le (c : Clock d α) (w : List α) :
    (∀ i j, 0 ≤ c.wordMat w i j) ∧ ∀ i, ∑ j, c.wordMat w i j ≤ 1 := by
  induction w with
  | nil =>
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [wordMat_nil, one_apply]; split_ifs <;> norm_num
    · simp [one_apply]
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [wordMat_cons, mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (c.nonneg a i k) (h1 k j)
    · rw [wordMat_cons]
      simp only [mul_apply]
      rw [sum_comm]
      calc ∑ k, ∑ j, c.T a i k * c.wordMat w k j = ∑ k, c.T a i k * ∑ j, c.wordMat w k j := by
            simp [mul_sum]
        _ ≤ ∑ k, c.T a i k * 1 := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h2 k) (c.nonneg a i k)
        _ ≤ 1 := by simpa using c.rowSum_T_le a i

/-- The probability of a word from a distribution is at most its maximum row sum. -/
theorem wordProb_le_wordNorm (c : Clock d α) (w : List α) {μ : Fin d → ℝ} (hμ : μ ∈ stdSimplex ℝ (Fin d)) :
    c.wordProb μ w ≤ c.wordNorm w := by
  have hne : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hμ.2
    simp at this
  have hbdd : BddAbove (Set.range fun i => ∑ j, c.wordMat w i j) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (c.wordMat_nonneg_rowSum_le w).2 i⟩
  unfold wordProb wordNorm maxRowSum
  calc ∑ i, ∑ j, μ i * c.wordMat w i j = ∑ i, μ i * ∑ j, c.wordMat w i j := by simp [mul_sum]
    _ ≤ ∑ i, μ i * ⨆ k, ∑ j, c.wordMat w k j :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_ciSup hbdd i) (hμ.1 i)
    _ = ⨆ k, ∑ j, c.wordMat w k j := by rw [← sum_mul, hμ.2, one_mul]

/-- The maximum row sum is the probability from a suitable point mass. -/
theorem wordNorm_attained (c : Clock d α) (w : List α) (hd : 1 ≤ d) :
    ∃ μ ∈ stdSimplex ℝ (Fin d), c.wordProb μ w = c.wordNorm w := by
  have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => ∑ j, c.wordMat w i j) hne
  refine ⟨Pi.single i 1, ⟨fun k => ?_, by simp⟩, ?_⟩
  · by_cases h : k = i
    · subst h; simp
    · simp [h]
  · have : c.wordNorm w = ∑ j, c.wordMat w i j := by
      unfold wordNorm maxRowSum
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      apply le_antisymm
      · exact ciSup_le fun k => hi k (mem_univ k)
      · have hbdd : BddAbove (Set.range fun k => ∑ j, c.wordMat w k j) :=
          ⟨1, by rintro _ ⟨k, rfl⟩; exact (c.wordMat_nonneg_rowSum_le w).2 k⟩
        exact le_ciSup hbdd i
    rw [this, wordProb]
    simp [Pi.single_apply]

end Clock

/-! ### Deterministic complexity -/

/-- The one-tick word `0^{L-1} 1` has deterministic complexity `L` (it needs `L` states for certainty). -/
theorem detComplexity_oneTick (L : ℕ) (hL : 1 ≤ L) :
    detComplexity (List.replicate (L - 1) (0 : Fin 2) ++ [1]) = L := by
  set w := List.replicate (L - 1) (0 : Fin 2) ++ [1] with hw
  have hlen : w.length = L := by simp [hw]; omega
  have hget : ∀ i (h : i < w.length), w[i] = if i = L - 1 then 1 else 0 := by
    intro i h
    simp only [hw, List.getElem_append, List.length_replicate, List.getElem_replicate,
      List.getElem_singleton]
    split_ifs <;> omega
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨L - 1, 1, ⟨le_rfl, fun i hi h1 h2 => by omega⟩, by omega⟩
  · refine le_csInf ⟨L, L - 1, 1, ⟨le_rfl, fun i hi h1 h2 => by omega⟩, by omega⟩ ?_
    rintro n ⟨h, p, ⟨hp, hper⟩, rfl⟩
    by_contra hlt
    push Not at hlt
    have := hper (L - 1 - p) (by omega) (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    have e := Option.some.inj this
    rw [hget _ (by omega), hget _ (by omega)] at e
    simp only [show L - 1 - p + p = L - 1 by omega, ↓reduceIte,
      show L - 1 - p ≠ L - 1 by omega] at e
    exact absurd e (by decide)

/-- A periodic word: `0101` has complexity `2`. -/
example : detComplexity [(0 : Fin 2), 1, 0, 1] = 2 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨0, 2, by decide, rfl⟩
  · refine le_csInf ⟨2, 0, 2, by decide, rfl⟩ ?_
    rintro n ⟨h, p, hhp, rfl⟩
    by_contra hlt
    have hp := hhp.1
    have : h = 0 ∧ p = 1 := by omega
    rw [this.1, this.2] at hhp
    exact absurd hhp (by decide)

example : distinctLetters [(0 : Fin 3), 2, 0] = 2 := by decide

/-! ### A concrete clock: one state that ticks with probability `1/2` -/

/-- One state; emits `0` (stays) or `1` (stays) with probability `1/2` each. -/
noncomputable def halfClock : Clock 1 (Fin 2) where
  T := fun _ => Matrix.of fun _ _ => 1 / 2
  nonneg := fun _ _ _ => by norm_num
  stochastic := fun _ => by simp

/-- Its first tick is at step `2` with probability `1/4 = (1/2)^2`, the value `B_1` of `one-tick`. -/
example : halfClock.firstTickProb (fun _ => 1) 2 = 1 / 4 := by
  rw [Clock.firstTickProb_eq]
  simp only [halfClock]
  simp [Matrix.mul_apply]
  norm_num

example : halfClock.IsUnifilar := fun _ _ j j' _ _ => Subsingleton.elim j j'

end LeanProofs
