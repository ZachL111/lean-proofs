import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Even moments of sample averages

The sampling step of `repeated-smoothing` Lemma 5 (RS lines 601-611) and of `replica-permutation` /
`coupled-skipping` Lemma 2.5: for `ℓ` independent draws `y_1, …, y_ℓ` from a probability law `π` on a
finite set and a function `a` with values in `[0,1]`,
`E (∑ a(y_i) - ℓ E a)^{2n} ≤ 4 (2en)^n ℓ^n E a`.

The route is the paper's: Jensen against an independent copy, exchange of the two draws at each
coordinate (independent signs), Khintchine's bound for even moments, `(∑ b_i²)^n ≤ ℓ^{n-1} ∑ b_i²`
(as `|b_i| ≤ 1`), and `E b_i² ≤ 2 E a` (the `L^1` improvement). Khintchine is proved through the moment
generating function (`|x|^{2n}/(2n)! ≤ e^x + e^{-x}`, `cosh u ≤ e^{u²/2}`), which gives the constant
`2 (2en)^n` in place of the paper's `p^{p/2} = (2n)^n`; any absolute constant serves the paper.

Draws are tuples `y : Fin ℓ → α` with probability `∏ i, π (y i)`; expectations are finite sums.
-/

open Finset

namespace LeanProofs.FinAnalysis

/-! ### Khintchine's inequality for even moments -/

/-- The sign attached to a Boolean: `true ↦ -1` (the two draws are exchanged), `false ↦ 1`. -/
def bsign (e : Bool) : ℝ := if e then -1 else 1

theorem bsign_mul_self (e : Bool) : bsign e * bsign e = 1 := by cases e <;> norm_num [bsign]

theorem sum_bool_exp (t b : ℝ) :
    ∑ e : Bool, Real.exp (t * (bsign e * b)) = 2 * Real.cosh (t * b) := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  have h1 : t * (bsign true * b) = -(t * b) := by simp [bsign]
  have h2 : t * (bsign false * b) = t * b := by simp [bsign]
  rw [h1, h2]; ring

theorem sum_signs_exp {ℓ : ℕ} (b : Fin ℓ → ℝ) (t : ℝ) :
    ∑ ε : Fin ℓ → Bool, Real.exp (t * ∑ i, bsign (ε i) * b i) = ∏ i, 2 * Real.cosh (t * b i) := by
  have h : ∀ ε : Fin ℓ → Bool,
      Real.exp (t * ∑ i, bsign (ε i) * b i) = ∏ i, Real.exp (t * (bsign (ε i) * b i)) := by
    intro ε; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i e => Real.exp (t * (bsign e * b i)))]
  exact Finset.prod_congr rfl (fun i _ => sum_bool_exp t (b i))

theorem sum_signs_exp_le {ℓ : ℕ} (b : Fin ℓ → ℝ) (t : ℝ) :
    ∑ ε : Fin ℓ → Bool, Real.exp (t * ∑ i, bsign (ε i) * b i) ≤
      2 ^ ℓ * Real.exp (t ^ 2 * (∑ i, b i ^ 2) / 2) := by
  rw [sum_signs_exp]
  calc ∏ i, 2 * Real.cosh (t * b i) ≤ ∏ i, 2 * Real.exp ((t * b i) ^ 2 / 2) := by
        apply Finset.prod_le_prod
        · intro i _; have := Real.cosh_pos (t * b i); positivity
        · intro i _; have := Real.cosh_le_exp_half_sq (t * b i); linarith
    _ = 2 ^ ℓ * Real.exp (t ^ 2 * (∑ i, b i ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum]
        congr 2
        rw [Finset.mul_sum, eq_div_iff two_ne_zero, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)

theorem pow_two_mul_le_exp (x t : ℝ) (ht : 0 < t) (n : ℕ) :
    x ^ (2 * n) ≤ ((2 * n).factorial : ℝ) / t ^ (2 * n) *
      (Real.exp (t * x) + Real.exp (-t * x)) := by
  have h1 : |t * x| ^ (2 * n) / ((2 * n).factorial : ℝ) ≤ Real.exp |t * x| :=
    Real.pow_div_factorial_le_exp _ (abs_nonneg _) _
  have h2 : Real.exp |t * x| ≤ Real.exp (t * x) + Real.exp (-t * x) := by
    have e1 := Real.exp_pos (t * x)
    have e2 := Real.exp_pos (-t * x)
    rcases abs_cases (t * x) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith
    · rw [h, show -(t * x) = -t * x by ring]; linarith
  have hf : (0 : ℝ) < ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have htp : 0 < t ^ (2 * n) := pow_pos ht _
  have h3 : |t * x| ^ (2 * n) = t ^ (2 * n) * x ^ (2 * n) := by
    rw [Even.pow_abs (even_two_mul n), mul_pow]
  rw [h3, div_le_iff₀ hf] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ htp]
  calc x ^ (2 * n) * t ^ (2 * n) = t ^ (2 * n) * x ^ (2 * n) := by ring
    _ ≤ Real.exp |t * x| * ((2 * n).factorial : ℝ) := h1
    _ ≤ (Real.exp (t * x) + Real.exp (-t * x)) * ((2 * n).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hf.le
    _ = _ := by ring

/-- **Khintchine's inequality for even moments**, summed over the `2^ℓ` sign vectors:
`∑_ε (∑ ε_i b_i)^{2n} ≤ 2^ℓ · 2 (2en ∑ b_i²)^n`. -/
theorem khintchine_even {ℓ : ℕ} (b : Fin ℓ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ ε : Fin ℓ → Bool, (∑ i, bsign (ε i) * b i) ^ (2 * n) ≤
      2 ^ ℓ * (2 * (2 * Real.exp 1 * n * ∑ i, b i ^ 2) ^ n) := by
  set B := ∑ i, b i ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases hB0.lt_or_eq with hBpos | hBzero
  · set t := Real.sqrt (2 * n / B) with ht_def
    have ht2 : t ^ 2 = 2 * n / B := Real.sq_sqrt (by positivity)
    have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
    have hexp : Real.exp (t ^ 2 * B / 2) = Real.exp 1 ^ n := by
      rw [ht2, ← Real.exp_nat_mul]; congr 1; field_simp
    have hexp' : Real.exp ((-t) ^ 2 * B / 2) = Real.exp 1 ^ n := by rw [neg_sq, hexp]
    have htn : t ^ (2 * n) = (2 * n / B) ^ n := by rw [pow_mul, ht2]
    have hfac : ((2 * n).factorial : ℝ) ≤ (2 * n : ℝ) ^ (2 * n) := by
      exact_mod_cast Nat.factorial_le_pow (2 * n)
    calc ∑ ε : Fin ℓ → Bool, (∑ i, bsign (ε i) * b i) ^ (2 * n)
        ≤ ∑ ε : Fin ℓ → Bool, ((2 * n).factorial : ℝ) / t ^ (2 * n) *
            (Real.exp (t * ∑ i, bsign (ε i) * b i) + Real.exp (-t * ∑ i, bsign (ε i) * b i)) :=
          Finset.sum_le_sum (fun ε _ => pow_two_mul_le_exp _ t ht n)
      _ = ((2 * n).factorial : ℝ) / t ^ (2 * n) *
            (∑ ε : Fin ℓ → Bool, Real.exp (t * ∑ i, bsign (ε i) * b i) +
              ∑ ε : Fin ℓ → Bool, Real.exp (-t * ∑ i, bsign (ε i) * b i)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ((2 * n).factorial : ℝ) / t ^ (2 * n) *
            (2 ^ ℓ * Real.exp (t ^ 2 * B / 2) + 2 ^ ℓ * Real.exp ((-t) ^ 2 * B / 2)) := by
          gcongr
          · exact sum_signs_exp_le b t
          · exact sum_signs_exp_le b (-t)
      _ = 2 ^ ℓ * (2 * (((2 * n).factorial : ℝ) * (B ^ n / (2 * n : ℝ) ^ n) * Real.exp 1 ^ n)) := by
          rw [hexp, hexp', htn, div_pow]; field_simp; ring
      _ ≤ 2 ^ ℓ * (2 * ((2 * n : ℝ) ^ (2 * n) * (B ^ n / (2 * n : ℝ) ^ n) * Real.exp 1 ^ n)) := by
          gcongr
      _ = 2 ^ ℓ * (2 * (2 * Real.exp 1 * n * B) ^ n) := by
          have h2n : (0 : ℝ) < (2 * n : ℝ) ^ n := by positivity
          rw [two_mul n, pow_add]
          field_simp
          ring
  · have hb : ∀ i, b i = 0 := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j))).1 hBzero.symm i
        (mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    have h2n : 2 * n ≠ 0 := by omega
    simp only [hb, mul_zero, Finset.sum_const_zero, zero_pow h2n]
    positivity

/-! ### Product weights on tuples -/

variable {α : Type*} [Fintype α]

theorem sum_pi_prod {ℓ : ℕ} (f : Fin ℓ → α → ℝ) :
    ∑ y : Fin ℓ → α, ∏ i, f i (y i) = ∏ i, ∑ a, f i a := (Fintype.prod_sum f).symm

theorem sum_prod_weight {ℓ : ℕ} {π : α → ℝ} (hπ : ∑ a, π a = 1) :
    ∑ y : Fin ℓ → α, ∏ i, π (y i) = 1 := by
  rw [sum_pi_prod (fun _ => π)]; simp [hπ]

theorem prod_weight_nonneg {ℓ : ℕ} {π : α → ℝ} (hπ0 : ∀ a, 0 ≤ π a) (y : Fin ℓ → α) :
    0 ≤ ∏ i, π (y i) := Finset.prod_nonneg (fun i _ => hπ0 _)

/-- The `i`-th coordinate of a draw has law `π`. -/
theorem sum_prod_weight_mul {ℓ : ℕ} {π : α → ℝ} (hπ : ∑ a, π a = 1) (i : Fin ℓ) (h : α → ℝ) :
    ∑ y : Fin ℓ → α, (∏ j, π (y j)) * h (y i) = ∑ a, π a * h a := by
  classical
  have e : ∀ y : Fin ℓ → α, (∏ j, π (y j)) * h (y i) =
      ∏ j, (π (y j) * if j = i then h (y j) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [e]
  rw [sum_pi_prod (fun j a => π a * if j = i then h a else 1)]
  have e2 : ∀ j, ∑ a, π a * (if j = i then h a else 1) = if j = i then ∑ a, π a * h a else 1 := by
    intro j; split_ifs <;> simp [hπ]
  simp_rw [e2]
  rw [Finset.prod_ite_eq']
  simp

/-! ### The even moment of a sample sum -/

section moment

variable {ℓ : ℕ} {π a : α → ℝ}

/-- The expected sample sum is `ℓ` times the mean. -/
theorem sum_weight_mul_sampleSum (hπ : ∑ x, π x = 1) :
    ∑ y : Fin ℓ → α, (∏ j, π (y j)) * ∑ i, a (y i) = ℓ * ∑ x, π x * a x := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_prod_weight_mul hπ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- Jensen against an independent copy (RS line 605: "Jensen allows replacement of `P` by an independent
sample average"). -/
theorem jensen_copy (hπ0 : ∀ x, 0 ≤ π x) (hπ : ∑ x, π x = 1) (n : ℕ) (y : Fin ℓ → α) :
    (∑ i, a (y i) - ℓ * ∑ x, π x * a x) ^ (2 * n) ≤
      ∑ y' : Fin ℓ → α, (∏ j, π (y' j)) * (∑ i, a (y i) - ∑ i, a (y' i)) ^ (2 * n) := by
  have hconv := (Even.convexOn_pow (𝕜 := ℝ) (even_two_mul n)).map_sum_le (t := univ)
    (w := fun y' : Fin ℓ → α => ∏ j, π (y' j)) (p := fun y' => ∑ i, a (y i) - ∑ i, a (y' i))
    (fun y' _ => prod_weight_nonneg hπ0 y') (sum_prod_weight hπ) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hconv
  have e : ∑ y' : Fin ℓ → α, (∏ j, π (y' j)) * (∑ i, a (y i) - ∑ i, a (y' i)) =
      ∑ i, a (y i) - ℓ * ∑ x, π x * a x := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_prod_weight hπ, one_mul,
      sum_weight_mul_sampleSum hπ]
  rw [e] at hconv
  exact hconv

/-- The exchange of the two draws at the coordinates where `ε` is `true`. -/
def swapAt (ε : Fin ℓ → Bool) (yy : (Fin ℓ → α) × (Fin ℓ → α)) : (Fin ℓ → α) × (Fin ℓ → α) :=
  (fun i => if ε i then yy.2 i else yy.1 i, fun i => if ε i then yy.1 i else yy.2 i)

theorem swapAt_involutive (ε : Fin ℓ → Bool) : Function.Involutive (swapAt (α := α) ε) := by
  intro yy
  ext i <;> simp only [swapAt] <;> split_ifs <;> rfl

theorem swapAt_weight (ε : Fin ℓ → Bool) (yy : (Fin ℓ → α) × (Fin ℓ → α)) :
    (∏ j, π ((swapAt ε yy).1 j)) * (∏ j, π ((swapAt ε yy).2 j)) =
      (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [swapAt]; split_ifs <;> ring

theorem swapAt_diff (ε : Fin ℓ → Bool) (yy : (Fin ℓ → α) × (Fin ℓ → α)) :
    ∑ i, (a ((swapAt ε yy).1 i) - a ((swapAt ε yy).2 i)) =
      ∑ i, bsign (ε i) * (a (yy.1 i) - a (yy.2 i)) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [swapAt, bsign]; split_ifs <;> ring

/-- Symmetrisation and Khintchine (RS lines 606-608). -/
theorem symmetrize_le (hπ0 : ∀ x, 0 ≤ π x) (n : ℕ) (hn : 1 ≤ n) :
    ∑ yy : (Fin ℓ → α) × (Fin ℓ → α), (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
        (∑ i, (a (yy.1 i) - a (yy.2 i))) ^ (2 * n) ≤
      ∑ yy : (Fin ℓ → α) × (Fin ℓ → α), (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
        (2 * (2 * Real.exp 1 * n * ∑ i, (a (yy.1 i) - a (yy.2 i)) ^ 2) ^ n) := by
  set F : (Fin ℓ → α) × (Fin ℓ → α) → ℝ := fun yy => (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
    (∑ i, (a (yy.1 i) - a (yy.2 i))) ^ (2 * n) with hF
  have hinv : ∀ ε : Fin ℓ → Bool, ∑ yy, F yy = ∑ yy : (Fin ℓ → α) × (Fin ℓ → α),
      (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) * (∑ i, bsign (ε i) * (a (yy.1 i) - a (yy.2 i))) ^ (2 * n) := by
    intro ε
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (swapAt_involutive (α := α) ε))]
    refine Finset.sum_congr rfl (fun yy _ => ?_)
    simp only [hF, Function.Involutive.coe_toPerm]
    rw [swapAt_weight, swapAt_diff]
  have hsum : (2 : ℝ) ^ ℓ * ∑ yy, F yy = ∑ yy : (Fin ℓ → α) × (Fin ℓ → α),
      (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
        ∑ ε : Fin ℓ → Bool, (∑ i, bsign (ε i) * (a (yy.1 i) - a (yy.2 i))) ^ (2 * n) := by
    calc (2 : ℝ) ^ ℓ * ∑ yy, F yy = ∑ _ε : Fin ℓ → Bool, ∑ yy, F yy := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          push_cast; ring
      _ = ∑ ε : Fin ℓ → Bool, ∑ yy : (Fin ℓ → α) × (Fin ℓ → α), (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
            (∑ i, bsign (ε i) * (a (yy.1 i) - a (yy.2 i))) ^ (2 * n) :=
          Finset.sum_congr rfl (fun ε _ => hinv ε)
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun yy _ => ?_)
          rw [Finset.mul_sum]
  have hpos : (0 : ℝ) < 2 ^ ℓ := by positivity
  rw [← mul_le_mul_iff_right₀ hpos, hsum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun yy _ => ?_)
  have hw : 0 ≤ (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) :=
    mul_nonneg (prod_weight_nonneg hπ0 _) (prod_weight_nonneg hπ0 _)
  calc (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
        ∑ ε : Fin ℓ → Bool, (∑ i, bsign (ε i) * (a (yy.1 i) - a (yy.2 i))) ^ (2 * n)
      ≤ (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
        (2 ^ ℓ * (2 * (2 * Real.exp 1 * n * ∑ i, (a (yy.1 i) - a (yy.2 i)) ^ 2) ^ n)) :=
        mul_le_mul_of_nonneg_left (khintchine_even (fun i => a (yy.1 i) - a (yy.2 i)) hn) hw
    _ = _ := by ring

/-- **The sampling moment bound** (RS lines 601-611): for `ℓ` independent draws from `π` and `0 ≤ a ≤ 1`,
`E (∑_i a(y_i) - ℓ E_π a)^{2n} ≤ 4 (2en)^n ℓ^n E_π a`. -/
theorem sample_moment_le (hπ0 : ∀ x, 0 ≤ π x) (hπ : ∑ x, π x = 1) (ha0 : ∀ x, 0 ≤ a x)
    (ha1 : ∀ x, a x ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ y : Fin ℓ → α, (∏ i, π (y i)) * (∑ i, a (y i) - ℓ * ∑ x, π x * a x) ^ (2 * n) ≤
      4 * (2 * Real.exp 1 * n) ^ n * (ℓ : ℝ) ^ n * ∑ x, π x * a x := by
  have hww : ∀ yy : (Fin ℓ → α) × (Fin ℓ → α), 0 ≤ (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) :=
    fun yy => mul_nonneg (prod_weight_nonneg hπ0 _) (prod_weight_nonneg hπ0 _)
  -- Jensen against an independent copy
  have h1 : ∑ y : Fin ℓ → α, (∏ i, π (y i)) * (∑ i, a (y i) - ℓ * ∑ x, π x * a x) ^ (2 * n) ≤
      ∑ yy : (Fin ℓ → α) × (Fin ℓ → α), (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
        (∑ i, (a (yy.1 i) - a (yy.2 i))) ^ (2 * n) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum (fun y _ => ?_)
    calc (∏ i, π (y i)) * (∑ i, a (y i) - ℓ * ∑ x, π x * a x) ^ (2 * n)
        ≤ (∏ i, π (y i)) * ∑ y' : Fin ℓ → α, (∏ j, π (y' j)) *
            (∑ i, a (y i) - ∑ i, a (y' i)) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left (jensen_copy hπ0 hπ n y) (prod_weight_nonneg hπ0 y)
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          rw [Finset.sum_sub_distrib]; ring
  -- symmetrisation and Khintchine
  have h2 := symmetrize_le (ℓ := ℓ) (a := a) hπ0 n hn
  -- `(∑ b_i²)^n ≤ ℓ^{n-1} ∑ b_i²` and `b_i² ≤ a(y_i) + a(y'_i)`
  have h3 : ∀ yy : (Fin ℓ → α) × (Fin ℓ → α),
      2 * (2 * Real.exp 1 * n * ∑ i, (a (yy.1 i) - a (yy.2 i)) ^ 2) ^ n ≤
        2 * (2 * Real.exp 1 * n) ^ n * (ℓ : ℝ) ^ (n - 1) * ∑ i, (a (yy.1 i) + a (yy.2 i)) := by
    intro yy
    set B := ∑ i, (a (yy.1 i) - a (yy.2 i)) ^ 2 with hBdef
    have hb1 : ∀ i, (a (yy.1 i) - a (yy.2 i)) ^ 2 ≤ 1 := by
      intro i
      have := ha0 (yy.1 i); have := ha0 (yy.2 i); have := ha1 (yy.1 i); have := ha1 (yy.2 i)
      nlinarith
    have hb2 : ∀ i, (a (yy.1 i) - a (yy.2 i)) ^ 2 ≤ a (yy.1 i) + a (yy.2 i) := by
      intro i
      have := ha0 (yy.1 i); have := ha0 (yy.2 i); have := ha1 (yy.1 i); have := ha1 (yy.2 i)
      nlinarith
    have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hBl : B ≤ ℓ := by
      calc B ≤ ∑ _i : Fin ℓ, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hb1 i)
        _ = ℓ := by simp
    have hBa : B ≤ ∑ i, (a (yy.1 i) + a (yy.2 i)) := Finset.sum_le_sum (fun i _ => hb2 i)
    have hBn : B ^ n ≤ (ℓ : ℝ) ^ (n - 1) * B := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB0 hBl k) hB0
    have hc : 0 ≤ (2 * Real.exp 1 * n) ^ n := by positivity
    rw [mul_pow]
    calc 2 * ((2 * Real.exp 1 * n) ^ n * B ^ n)
        ≤ 2 * ((2 * Real.exp 1 * n) ^ n * ((ℓ : ℝ) ^ (n - 1) * B)) := by gcongr
      _ ≤ 2 * ((2 * Real.exp 1 * n) ^ n * ((ℓ : ℝ) ^ (n - 1) * ∑ i, (a (yy.1 i) + a (yy.2 i)))) := by
          gcongr
      _ = _ := by ring
  -- the marginals
  have h4 : ∑ yy : (Fin ℓ → α) × (Fin ℓ → α), (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
      ∑ i, (a (yy.1 i) + a (yy.2 i)) = 2 * (ℓ * ∑ x, π x * a x) := by
    rw [Fintype.sum_prod_type]
    calc ∑ y₁ : Fin ℓ → α, ∑ y₂ : Fin ℓ → α, (∏ j, π (y₁ j)) * (∏ j, π (y₂ j)) *
          ∑ i, (a (y₁ i) + a (y₂ i))
        = ∑ y₁ : Fin ℓ → α, ((∏ j, π (y₁ j)) * (∑ i, a (y₁ i)) *
            ∑ y₂ : Fin ℓ → α, (∏ j, π (y₂ j)) +
          (∏ j, π (y₁ j)) * ∑ y₂ : Fin ℓ → α, (∏ j, π (y₂ j)) * ∑ i, a (y₂ i)) := by
          refine Finset.sum_congr rfl (fun y₁ _ => ?_)
          have e : ∀ y₂ : Fin ℓ → α, (∏ j, π (y₁ j)) * (∏ j, π (y₂ j)) * ∑ i, (a (y₁ i) + a (y₂ i)) =
              (∏ j, π (y₁ j)) * (∑ i, a (y₁ i)) * (∏ j, π (y₂ j)) +
                (∏ j, π (y₁ j)) * ((∏ j, π (y₂ j)) * ∑ i, a (y₂ i)) := by
            intro y₂; rw [Finset.sum_add_distrib]; ring
          rw [Finset.sum_congr rfl (fun y₂ _ => e y₂), Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = ∑ y₁ : Fin ℓ → α, ((∏ j, π (y₁ j)) * (∑ i, a (y₁ i)) +
            (∏ j, π (y₁ j)) * (ℓ * ∑ x, π x * a x)) := by
          rw [sum_prod_weight hπ, sum_weight_mul_sampleSum hπ]; simp
      _ = 2 * (ℓ * ∑ x, π x * a x) := by
          rw [Finset.sum_add_distrib, sum_weight_mul_sampleSum hπ, ← Finset.sum_mul,
            sum_prod_weight hπ]; ring
  calc ∑ y : Fin ℓ → α, (∏ i, π (y i)) * (∑ i, a (y i) - ℓ * ∑ x, π x * a x) ^ (2 * n)
      ≤ ∑ yy : (Fin ℓ → α) × (Fin ℓ → α), (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
          (2 * (2 * Real.exp 1 * n * ∑ i, (a (yy.1 i) - a (yy.2 i)) ^ 2) ^ n) := h1.trans h2
    _ ≤ ∑ yy : (Fin ℓ → α) × (Fin ℓ → α), (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
          (2 * (2 * Real.exp 1 * n) ^ n * (ℓ : ℝ) ^ (n - 1) * ∑ i, (a (yy.1 i) + a (yy.2 i))) :=
        Finset.sum_le_sum (fun yy _ => mul_le_mul_of_nonneg_left (h3 yy) (hww yy))
    _ = 2 * (2 * Real.exp 1 * n) ^ n * (ℓ : ℝ) ^ (n - 1) *
          ∑ yy : (Fin ℓ → α) × (Fin ℓ → α), (∏ j, π (yy.1 j)) * (∏ j, π (yy.2 j)) *
            ∑ i, (a (yy.1 i) + a (yy.2 i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun yy _ => ?_); ring
    _ = 4 * (2 * Real.exp 1 * n) ^ n * (ℓ : ℝ) ^ n * ∑ x, π x * a x := by
        rw [h4]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ (ℓ : ℝ) k]; ring

end moment

end LeanProofs.FinAnalysis
