import LeanProofs.E142.RepeatedSmoothing.StatementsSift
import LeanProofs.Common.BohrBasic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# repeated-smoothing, the shell selection (node H1, lines 335-344 of `main.tex`)

The weights `(1 + |b - v|)^{-2}` over the shells `b = B₀ + i log 2` sum to at most `2(1+log 2)/log 2 < 5`,
uniformly in `v` and `B₀` (`sum_inv_sq_le`, by telescoping against `tele`); so `c_{η₀} = η₀/5` makes them sum
to less than `η₀`, and some shell carries its share (`exists_shell`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- The telescoping function behind the uniform bound on `∑_i (1 + |x + iℓ|)^{-2}`. -/
noncomputable def tele (y : ℝ) : ℝ := if 0 ≤ y then 1 / (1 + y) else 2 - 1 / (1 - y)

theorem tele_pos (y : ℝ) : 0 < tele y := by
  unfold tele; split_ifs with h
  · positivity
  · have : 1 < 1 - y := by linarith
    have : 1 / (1 - y) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith

theorem tele_le_two (y : ℝ) : tele y ≤ 2 := by
  unfold tele; split_ifs with h
  · have : 1 / (1 + y) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · have hu : 0 < 1 - y := by linarith
    have : 0 < 1 / (1 - y) := by positivity
    linarith

theorem tele_step {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) :
    ℓ / (1 + ℓ) / (1 + |y|) ^ 2 ≤ tele y - tele (y + ℓ) := by
  unfold tele
  by_cases hy : 0 ≤ y
  · have hyl : 0 ≤ y + ℓ := by linarith
    rw [if_pos hy, if_pos hyl, abs_of_nonneg hy]
    rw [show 1 / (1 + y) - 1 / (1 + (y + ℓ)) = ℓ / ((1 + y) * (1 + y + ℓ)) by field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hℓ.le hy, mul_nonneg (mul_nonneg hℓ.le hy) (by linarith : (0:ℝ) ≤ 1 + y)]
  · push Not at hy
    rw [if_neg (not_le.2 hy), abs_of_neg hy]
    by_cases hyl : 0 ≤ y + ℓ
    · rw [if_pos hyl]
      -- `u = -y ∈ (0, ℓ]`
      have h1 : ℓ / (1 + ℓ) / (1 + -y) ^ 2 ≤ ℓ / (1 + ℓ) := by
        rw [div_le_iff₀ (by nlinarith)]
        have : 1 ≤ (1 + -y) ^ 2 := by nlinarith
        nlinarith [div_pos hℓ (by linarith : (0:ℝ) < 1 + ℓ)]
      have h2 : ℓ / (1 + ℓ) ≤ 2 - 1 / (1 - y) - 1 / (1 + (y + ℓ)) := by
        have hu : 0 < 1 - y := by linarith
        have hv : 0 < 1 + (y + ℓ) := by linarith
        have key : 2 - 1 / (1 - y) - 1 / (1 + (y + ℓ)) - ℓ / (1 + ℓ) =
            (-y) * ((1 + y + ℓ) * (1 + ℓ) - (1 - y)) / ((1 - y) * (1 + (y + ℓ)) * (1 + ℓ)) := by
          field_simp; ring
        have hN : 0 ≤ (-y) * ((1 + y + ℓ) * (1 + ℓ) - (1 - y)) := by
          refine mul_nonneg (by linarith) ?_
          nlinarith [mul_nonneg hyl hℓ.le]
        have : 0 ≤ 2 - 1 / (1 - y) - 1 / (1 + (y + ℓ)) - ℓ / (1 + ℓ) := by
          rw [key]; exact div_nonneg hN (by positivity)
        linarith
      linarith
    · push Not at hyl
      rw [if_neg (not_le.2 hyl)]
      have hu : 0 < 1 - y - ℓ := by linarith
      have hu1 : (1 - y) ≠ 0 := by linarith
      have hu2 : (1 - y - ℓ) ≠ 0 := hu.ne'
      rw [show 1 - (y + ℓ) = 1 - y - ℓ by ring]
      rw [show 2 - 1 / (1 - y) - (2 - 1 / (1 - y - ℓ)) = ℓ / ((1 - y - ℓ) * (1 - y)) by
        field_simp; ring]
      rw [div_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      have : (1 - y - ℓ) * (1 - y) ≤ (1 + ℓ) * (1 + -y) ^ 2 := by nlinarith
      nlinarith

/-- `∑_{i<n} (1 + |x + iℓ|)^{-2} ≤ 2(1+ℓ)/ℓ`, uniformly in `x` and `n` (the weights of line 342). -/
theorem sum_inv_sq_le {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / (1 + |x + i * ℓ|) ^ 2 ≤ 2 * (1 + ℓ) / ℓ := by
  have hk : 0 < ℓ / (1 + ℓ) := div_pos hℓ (by linarith)
  have h1 : ∀ i ∈ Finset.range n, ℓ / (1 + ℓ) * (1 / (1 + |x + i * ℓ|) ^ 2) ≤
      tele (x + i * ℓ) - tele (x + (i + 1 : ℕ) * ℓ) := by
    intro i _
    have := tele_step hℓ (x + i * ℓ)
    rw [show x + ((i + 1 : ℕ) : ℝ) * ℓ = x + i * ℓ + ℓ by push_cast; ring]
    calc ℓ / (1 + ℓ) * (1 / (1 + |x + i * ℓ|) ^ 2) = ℓ / (1 + ℓ) / (1 + |x + i * ℓ|) ^ 2 := by ring
      _ ≤ _ := this
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_range_sub' (fun i => tele (x + i * ℓ)), ← Finset.mul_sum] at h2
  have h3 : tele (x + (0 : ℕ) * ℓ) - tele (x + n * ℓ) ≤ 2 := by
    have := tele_le_two (x + (0 : ℕ) * ℓ); have := tele_pos (x + n * ℓ); linarith
  rw [le_div_iff₀ hℓ]
  have h4 : ℓ / (1 + ℓ) * ∑ i ∈ Finset.range n, 1 / (1 + |x + i * ℓ|) ^ 2 ≤ 2 := le_trans h2 h3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h4
  linarith

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem mem_shell_iff {β b : ℝ} {g : G → ℝ} {x : G} :
    x ∈ shell β b g ↔ Real.exp b ≤ β * g x ∧ β * g x < 2 * Real.exp b := by
  classical
  simp [shell]

theorem exp_shell_succ (B : ℝ) (i : ℕ) :
    Real.exp (B + ((i + 1 : ℕ) : ℝ) * Real.log 2) = 2 * Real.exp (B + i * Real.log 2) := by
  push_cast
  rw [show B + (i + 1) * Real.log 2 = (B + i * Real.log 2) + Real.log 2 by ring, Real.exp_add,
    Real.exp_log two_pos]
  ring

theorem exp_shell_eq (B : ℝ) (n : ℕ) : Real.exp (B + n * Real.log 2) = Real.exp B * 2 ^ n := by
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos]

/-- The dyadic shells `b = B₀ + i log 2`, `i < n`, partition `{e^{B₀} ≤ y < e^{B₀ + n log 2}}`. -/
theorem sum_shell_indicator (B y : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (if Real.exp (B + i * Real.log 2) ≤ y ∧ y < 2 * Real.exp (B + i * Real.log 2)
        then (1 : ℝ) else 0) =
      if Real.exp B ≤ y ∧ y < Real.exp (B + n * Real.log 2) then 1 else 0 := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    refine (if_neg ?_).symm
    rintro ⟨h1, h2⟩
    simp only [Nat.cast_zero, zero_mul, add_zero] at h2
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, exp_shell_succ]
    have hmono : Real.exp B ≤ Real.exp (B + n * Real.log 2) := by
      rw [exp_shell_eq]
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      nlinarith [Real.exp_pos B]
    have hpos := Real.exp_pos (B + n * Real.log 2)
    rcases lt_or_ge y (Real.exp (B + n * Real.log 2)) with hy | hy
    · have hC : ¬ (Real.exp (B + n * Real.log 2) ≤ y ∧ y < 2 * Real.exp (B + n * Real.log 2)) :=
        fun h => absurd h.1 (not_le.2 hy)
      rw [if_neg hC, add_zero]
      exact if_congr ⟨fun h => ⟨h.1, by linarith⟩, fun h => ⟨h.1, hy⟩⟩ rfl rfl
    · have hA : ¬ (Real.exp B ≤ y ∧ y < Real.exp (B + n * Real.log 2)) :=
        fun h => absurd h.2 (not_lt.2 hy)
      rw [if_neg hA, zero_add]
      exact if_congr ⟨fun h => ⟨by linarith, h.2⟩, fun h => ⟨hy, h.2⟩⟩ rfl rfl

/-- `2(1 + log 2)/log 2 < 5`. -/
theorem two_mul_one_add_log_two_div_lt : 2 * (1 + Real.log 2) / Real.log 2 < 5 := by
  have h := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  linarith

open scoped Classical in
/-- H1, the shell selection (lines 335-344), with `c_{η₀} = η₀/5`: if
`𝔼 g (βg) 1_{βg ≥ e^{B₀}} ≥ η₀ e^v` then some shell `S = {e^b ≤ βg < 2e^b}`, `b = B₀ + i log 2`, has
`𝔼 g (βg) 1_S ≥ (η₀/5)(1+|b-v|)^{-2} e^v`. -/
theorem exists_shell {β B₀ v η₀ : ℝ} {g : G → ℝ} (hβ : 0 ≤ β) (hg0 : ∀ x, 0 ≤ g x) (hB : 0 ≤ B₀)
    (hη : 0 < η₀)
    (hyp : η₀ * Real.exp v ≤
      𝔼 x, g x * (β * g x) * (if Real.exp B₀ ≤ β * g x then (1 : ℝ) else 0)) :
    ∃ i : ℕ, η₀ / 5 / (1 + |B₀ + i * Real.log 2 - v|) ^ 2 * Real.exp v ≤
      𝔼 x, g x * (β * g x) * (if x ∈ shell β (B₀ + i * Real.log 2) g then (1 : ℝ) else 0) := by
  classical
  by_contra hno
  push Not at hno
  -- a number of shells that covers every value of `βg`
  set n : ℕ := ⌈∑ x, β * g x⌉₊ with hn
  have hcover : ∀ x, β * g x < Real.exp (B₀ + n * Real.log 2) := by
    intro x
    have h1 : β * g x ≤ ∑ y, β * g y :=
      Finset.single_le_sum (f := fun y => β * g y) (fun y _ => mul_nonneg hβ (hg0 y)) (Finset.mem_univ x)
    have h2 : ∑ y, β * g y ≤ n := Nat.le_ceil _
    have h3 : (n : ℝ) < 2 ^ n := by
      have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) n
      norm_num at this; linarith
    have h4 : (2 : ℝ) ^ n ≤ Real.exp B₀ * 2 ^ n := by
      have : 1 ≤ Real.exp B₀ := Real.one_le_exp hB
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
    rw [exp_shell_eq]; linarith
  -- the energy above `e^{B₀}` is the sum of the shell energies
  have hsplit : 𝔼 x, g x * (β * g x) * (if Real.exp B₀ ≤ β * g x then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range n,
        𝔼 x, g x * (β * g x) * (if x ∈ shell β (B₀ + i * Real.log 2) g then (1 : ℝ) else 0) := by
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [mem_shell_iff]
    rw [sum_shell_indicator]
    exact if_congr ⟨fun h => ⟨h, hcover x⟩, fun h => h.1⟩ rfl rfl
  have hlt : ∑ i ∈ Finset.range n,
      𝔼 x, g x * (β * g x) * (if x ∈ shell β (B₀ + i * Real.log 2) g then (1 : ℝ) else 0) ≤
      ∑ i ∈ Finset.range n, η₀ / 5 / (1 + |B₀ + i * Real.log 2 - v|) ^ 2 * Real.exp v :=
    Finset.sum_le_sum fun i _ => (hno i).le
  have hsum : ∑ i ∈ Finset.range n, η₀ / 5 / (1 + |B₀ + i * Real.log 2 - v|) ^ 2 * Real.exp v ≤
      η₀ / 5 * (2 * (1 + Real.log 2) / Real.log 2) * Real.exp v := by
    have h1 := sum_inv_sq_le (Real.log_pos one_lt_two) (B₀ - v) n
    have h2 : ∑ i ∈ Finset.range n, η₀ / 5 / (1 + |B₀ + i * Real.log 2 - v|) ^ 2 * Real.exp v =
        η₀ / 5 * Real.exp v * ∑ i ∈ Finset.range n, 1 / (1 + |B₀ - v + i * Real.log 2|) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show B₀ + i * Real.log 2 - v = B₀ - v + i * Real.log 2 by ring]
      ring
    rw [h2]
    have : 0 ≤ η₀ / 5 * Real.exp v := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 this]
  have h5 := two_mul_one_add_log_two_div_lt
  have h6 : η₀ / 5 * (2 * (1 + Real.log 2) / Real.log 2) * Real.exp v < η₀ * Real.exp v := by
    have : 0 < η₀ / 5 * Real.exp v := by positivity
    nlinarith
  linarith

end LeanProofs.E142.RepeatedSmoothing
