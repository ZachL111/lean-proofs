import LeanProofs.E142.FiveTerms.Statements
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# five-terms, Lemma 4: the deterministic part (grid version)

The torus `𝕋^t` is replaced by the grid `(ZMod P)^t` (the points `(1/P) ℤ^t / ℤ^t`). A point `z` lies in the
shell `S` when all its coordinates `val (z j)` lie in `[0, Q)` with `4 Q ≤ P` (the box `[0, 1/4)^t`) and the
squared norm `∑ val (z j)²` lies in the half-open bin `[h₀ δ, (h₀ + 1) δ)`. The point `a` (that is, `α = a/P`)
*avoids* the ball of squared radius `ρ2` if no integer vector congruent to `h a`, `0 < |h| ≤ 2M`, has squared
norm below `ρ2` (the grid form of `(eq:avoid)` in the paper).

`det_const`: if `a` avoids the ball, `4 δ < 3 ρ2`, and `m₀, …, m₄ ∈ [0, M)` is a quadratic sequence with every
`mᵢ a + θ` in the shell, then the sequence is constant. This is the last paragraph of the paper's proof of
Lemma 4, step by step (third differences vanish, fourth difference of the squared norms, then second).
-/

namespace LeanProofs.E142.FiveTerms

open Finset

/-- Grid form of `(eq:avoid)`: every integer vector congruent to `h a` with `0 < |h| ≤ 2M` has squared norm
at least `ρ2`. -/
def Avoids (P t M : ℕ) (ρ2 : ℝ) (a : Fin t → ZMod P) : Prop :=
  ∀ h : ℤ, h ≠ 0 → |h| ≤ 2 * (M : ℤ) → ∀ v : Fin t → ℤ, (∀ j, (v j : ZMod P) = h * a j) →
    ρ2 ≤ ∑ j, ((v j : ℤ) : ℝ) ^ 2

/-- The shell: coordinates in `[0, Q)` and squared norm in the bin `[h₀ δ, (h₀+1) δ)`. -/
def InShell (P t Q : ℕ) (δ : ℝ) (h₀ : ℤ) (z : Fin t → ZMod P) : Prop :=
  (∀ j, (z j).val < Q) ∧ ⌊(∑ j, ((z j).val : ℝ) ^ 2) / δ⌋ = h₀

theorem int_eq_zero_of_cast {P : ℕ} {x : ℤ} (h : (x : ZMod P) = 0) (hx : |x| < P) : x = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x P).1 h) hx

/-- Fourth difference of the squares of a quadratic sequence. -/
theorem fourth_diff_sq (u0 u1 u2 u3 u4 : ℤ) (h1 : u0 - 3 * u1 + 3 * u2 - u3 = 0)
    (h2 : u1 - 3 * u2 + 3 * u3 - u4 = 0) :
    u0 ^ 2 - 4 * u1 ^ 2 + 6 * u2 ^ 2 - 4 * u3 ^ 2 + u4 ^ 2 = 6 * (u0 - 2 * u1 + u2) ^ 2 := by
  linear_combination (8 * (u0 - 3 * u1 + 3 * u2) - 6 * (3 * u0 - 8 * u1 + 6 * u2) +
      5 * (u0 - 3 * u1 + 3 * u2 - u3) + 3 * (u1 - 3 * u2 + 3 * u3 - u4)) * h1 +
    (-2 * (3 * u0 - 8 * u1 + 6 * u2) + 3 * (u0 - 3 * u1 + 3 * u2 - u3) + (u1 - 3 * u2 + 3 * u3 - u4)) * h2

/-- Second difference of the squares of an affine sequence. -/
theorem second_diff_sq (u0 u1 u2 : ℤ) (h : u0 - 2 * u1 + u2 = 0) :
    u0 ^ 2 - 2 * u1 ^ 2 + u2 ^ 2 = 2 * (u1 - u0) ^ 2 := by
  linear_combination (2 * u1 - u0 + u2) * h

theorem bin_bounds {x δ : ℝ} {h₀ : ℤ} (hδ : 0 < δ) (h : ⌊x / δ⌋ = h₀) :
    (h₀ : ℝ) * δ ≤ x ∧ x < ((h₀ : ℝ) + 1) * δ := by
  rw [Int.floor_eq_iff] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rwa [le_div_iff₀ hδ] at h1
  · rwa [div_lt_iff₀ hδ] at h2

/-- The deterministic part of Lemma 4. -/
theorem det_const {P t M Q : ℕ} [NeZero P] {ρ2 δ : ℝ} {h₀ : ℤ} (a θ : Fin t → ZMod P)
    (hQ : 4 * Q ≤ P) (hδ : 0 < δ) (hδρ : 4 * δ < 3 * ρ2) (hav : Avoids P t M ρ2 a)
    (m : Fin 5 → ℕ) (hm : ∀ i, m i < M)
    (hS : ∀ i, InShell P t Q δ h₀ (fun j => (m i : ZMod P) * a j + θ j))
    (hq : IsQuadratic5 (fun i => (m i : ℤ))) : ∀ i, m i = m 0 := by
  -- the integer coordinates
  set u : Fin 5 → Fin t → ℤ := fun i j => (((m i : ZMod P) * a j + θ j).val : ℤ) with hu
  have cong : ∀ i j, ((u i j : ℤ) : ZMod P) = (m i : ZMod P) * a j + θ j := by
    intro i j; simp only [hu, Int.cast_natCast, ZMod.natCast_zmod_val]
  have ub : ∀ i j, 0 ≤ u i j ∧ 4 * u i j + 4 ≤ P := by
    intro i j
    have h' : (((m i : ZMod P) * a j + θ j).val) < Q := (hS i).1 j
    refine ⟨Nat.cast_nonneg _, ?_⟩
    show 4 * ((((m i : ZMod P) * a j + θ j).val : ℕ) : ℤ) + 4 ≤ P
    omega
  -- third differences of the coordinates vanish
  have k1 : ((m 0 : ZMod P) - 3 * m 1 + 3 * m 2 - m 3) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod P) hq.1; push_cast at this; exact this
  have k2 : ((m 1 : ZMod P) - 3 * m 2 + 3 * m 3 - m 4) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod P) hq.2; push_cast at this; exact this
  have d1 : ∀ j, u 0 j - 3 * u 1 j + 3 * u 2 j - u 3 j = 0 := by
    intro j
    apply int_eq_zero_of_cast
    · push_cast; rw [cong, cong, cong, cong]; linear_combination (a j) * k1
    · have := ub 0 j; have := ub 1 j; have := ub 2 j; have := ub 3 j
      rw [abs_lt]; constructor <;> omega
  have d2 : ∀ j, u 1 j - 3 * u 2 j + 3 * u 3 j - u 4 j = 0 := by
    intro j
    apply int_eq_zero_of_cast
    · push_cast; rw [cong, cong, cong, cong]; linear_combination (a j) * k2
    · have := ub 1 j; have := ub 2 j; have := ub 3 j; have := ub 4 j
      rw [abs_lt]; constructor <;> omega
  -- squared norms and their bins
  set F : Fin 5 → ℝ := fun i => ∑ j, ((u i j : ℤ) : ℝ) ^ 2 with hF
  have Fb : ∀ i, (h₀ : ℝ) * δ ≤ F i ∧ F i < ((h₀ : ℝ) + 1) * δ := by
    intro i
    have := bin_bounds hδ (hS i).2
    simpa [hF, hu] using this
  -- fourth difference: the second difference of the coordinates is short
  set C : Fin t → ℤ := fun j => u 0 j - 2 * u 1 j + u 2 j with hC
  have id4 : F 0 - 4 * F 1 + 6 * F 2 - 4 * F 3 + F 4 = 6 * ∑ j, ((C j : ℤ) : ℝ) ^ 2 := by
    have e : ∀ j, ((u 0 j : ℝ)) ^ 2 - 4 * (u 1 j : ℝ) ^ 2 + 6 * (u 2 j : ℝ) ^ 2 - 4 * (u 3 j : ℝ) ^ 2 +
        (u 4 j : ℝ) ^ 2 = 6 * ((C j : ℤ) : ℝ) ^ 2 := by
      intro j
      have := fourth_diff_sq _ _ _ _ _ (d1 j) (d2 j)
      simp only [hC]; exact_mod_cast this
    simp only [hF, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => e j)
  have hCs : ∑ j, ((C j : ℤ) : ℝ) ^ 2 < ρ2 := by
    have := Fb 0; have := Fb 1; have := Fb 2; have := Fb 3; have := Fb 4
    nlinarith
  have h2m : (m 0 : ℤ) - 2 * m 1 + m 2 = 0 := by
    by_contra hne
    have := hav _ hne (by have := hm 0; have := hm 1; have := hm 2; rw [abs_le]; constructor <;> omega)
      C (fun j => by simp only [hC]; push_cast; rw [cong, cong, cong]; ring)
    linarith
  have Cz : ∀ j, C j = 0 := by
    intro j
    apply int_eq_zero_of_cast
    · simp only [hC]; push_cast; rw [cong, cong, cong]
      have := congrArg (Int.cast : ℤ → ZMod P) h2m; push_cast at this
      linear_combination (a j) * this
    · have := ub 0 j; have := ub 1 j; have := ub 2 j
      simp only [hC]; rw [abs_lt]; constructor <;> omega
  -- second difference: the first difference of the coordinates is short
  set D : Fin t → ℤ := fun j => u 1 j - u 0 j with hD
  have id2 : F 0 - 2 * F 1 + F 2 = 2 * ∑ j, ((D j : ℤ) : ℝ) ^ 2 := by
    have e : ∀ j, ((u 0 j : ℝ)) ^ 2 - 2 * (u 1 j : ℝ) ^ 2 + (u 2 j : ℝ) ^ 2 = 2 * ((D j : ℤ) : ℝ) ^ 2 := by
      intro j
      have := second_diff_sq _ _ _ (Cz j)
      simp only [hD]; exact_mod_cast this
    simp only [hF, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => e j)
  have hDs : ∑ j, ((D j : ℤ) : ℝ) ^ 2 < ρ2 := by
    have := Fb 0; have := Fb 1; have := Fb 2
    nlinarith
  have h1m : (m 1 : ℤ) - m 0 = 0 := by
    by_contra hne
    have := hav _ hne (by have := hm 0; have := hm 1; rw [abs_le]; constructor <;> omega)
      D (fun j => by simp only [hD]; push_cast; rw [cong, cong]; ring)
    linarith
  have q1 := hq.1; have q2 := hq.2
  simp only at q1 q2
  intro i
  fin_cases i <;> simp <;> omega

end LeanProofs.E142.FiveTerms
