import LeanProofs.E142.PeriodicLifts.L5Rec
import Mathlib.LinearAlgebra.Lagrange

/-!
# periodic-lifts, Lemma 5: "a fixed inverse" and the interpolation bounds

* `rec_rep`: a sequence killed by a monic `f` of degree `K` is a fixed linear combination of its first `K`
  values (`recCoef`), hence (`op_bound`) any fixed operator `op g` evaluated at a fixed position is bounded by a
  constant times `max_{l<K} |s l|`. This is the paper's "the `K(D,r)` coefficients are determined by the first
  `K(D,r)` values ... apply this fixed inverse".
* `abs_fwdDiff_iter_zero_le`: `|Δ^m f(0)| ≤ 2^m max_{l ≤ m} |f l|`.
* `lagrange_coeff_bound`: the coefficients of a real polynomial of degree `≤ D` are bounded by a constant (depending
  on `D`) times the maximum of its values at `0, 1, …, D` ("interpolating ... bounds each coefficient").
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

/-- The unrolled recurrence of `f`: `recCoef f l n` is the `n`-th term of the solution with initial values
`δ_{l}` on `0, …, deg f - 1`. -/
noncomputable def recCoef (f : ℝ[X]) (l : ℕ) (n : ℕ) : ℝ :=
  if h : n < f.natDegree then (if n = l then 1 else 0)
  else -∑ m ∈ (range f.natDegree).attach,
    f.coeff m.1 * recCoef f l (n - f.natDegree + m.1)
termination_by n
decreasing_by have := mem_range.1 m.2; omega

theorem rec_rep {f : ℝ[X]} (hf : f.Monic) {s : ℕ → ℝ} (hs : op f s = 0) :
    ∀ n, s n = ∑ l ∈ range f.natDegree, s l * recCoef f l n := by
  set K := f.natDegree with hK
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < K
    · rw [Finset.sum_eq_single n]
      · rw [recCoef, dif_pos hn, if_pos rfl, mul_one]
      · intro l _ hl; rw [recCoef, dif_pos hn, if_neg (Ne.symm hl), mul_zero]
      · intro h; exact absurd (mem_range.2 hn) h
    · push Not at hn
      -- the recurrence at position `n - K`
      have hrec := congrFun hs (n - K)
      rw [op_apply] at hrec
      simp only [Pi.zero_apply] at hrec
      rw [Finset.sum_range_succ, ← hK, hf.coeff_natDegree, one_mul, show n - K + K = n by omega] at hrec
      have hsn : s n = -∑ m ∈ range K, f.coeff m * s (n - K + m) := by linarith
      rw [hsn]
      have e : ∀ m ∈ range K, f.coeff m * s (n - K + m) =
          ∑ l ∈ range K, s l * (f.coeff m * recCoef f l (n - K + m)) := by
        intro m hm
        rw [ih (n - K + m) (by have := mem_range.1 hm; omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [recCoef, dif_neg (by omega), ← Finset.mul_sum, mul_neg]
      congr 2
      exact (Finset.sum_attach (range K) (fun m => f.coeff m * recCoef f l (n - K + m))).symm

/-- A fixed operator at positions `≤ N` is bounded on the solutions of a monic recurrence by a constant times
the maximum of the first `deg f` values. -/
theorem op_bound {f : ℝ[X]} (hf : f.Monic) (g : ℝ[X]) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℕ → ℝ, op f s = 0 → ∀ δ : ℝ, (∀ l < f.natDegree, |s l| ≤ δ) →
      ∀ i ≤ N, |op g s i| ≤ B * δ := by
  set K := f.natDegree
  set b : ℕ → ℕ → ℝ := fun i l => ∑ m ∈ range (g.natDegree + 1), g.coeff m * recCoef f l (i + m)
  refine ⟨∑ i ∈ range (N + 1), ∑ l ∈ range K, |b i l|, by positivity, fun s hs δ hδ i hi => ?_⟩
  have hrep : op g s i = ∑ l ∈ range K, s l * b i l := by
    rw [op_apply]
    simp only [b, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [rec_rep hf hs (i + m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hrep]
  calc |∑ l ∈ range K, s l * b i l| ≤ ∑ l ∈ range K, |s l| * |b i l| := by
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun l _ => abs_mul _ _
    _ ≤ ∑ l ∈ range K, δ * |b i l| :=
        Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right (hδ l (mem_range.1 hl)) (abs_nonneg _)
    _ = (∑ l ∈ range K, |b i l|) * δ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    _ ≤ (∑ i ∈ range (N + 1), ∑ l ∈ range K, |b i l|) * δ := by
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · refine mul_le_mul_of_nonneg_right ?_ hδ0
          exact Finset.single_le_sum (f := fun i => ∑ l ∈ range K, |b i l|) (fun _ _ => by positivity)
            (mem_range.2 (by omega))
        · -- `δ < 0` forces `K = 0`
          have hK : K = 0 := by
            by_contra h
            have := hδ 0 (by omega)
            linarith [abs_nonneg (s 0)]
          simp [hK]

theorem abs_fwdDiff_iter_zero_le (f : ℕ → ℝ) (m : ℕ) {M : ℝ} (hM : ∀ l ≤ m, |f l| ≤ M) :
    |(fwdDiff 1)^[m] f 0| ≤ 2 ^ m * M := by
  rw [fwdDiff_iter_apply_eq_sum]
  calc |∑ j ∈ range (m + 1), ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ)) • f (0 + j)|
      ≤ ∑ j ∈ range (m + 1), |((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ)) • f (0 + j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * M := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [zsmul_eq_mul, abs_mul]
        push_cast
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, zero_add]
        exact mul_le_mul_of_nonneg_left (hM j (by have := mem_range.1 hj; omega)) (by positivity)
    _ = 2 ^ m * M := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose m

/-- Coefficients of a polynomial of degree `≤ D` are controlled by its values at `0, …, D`. -/
theorem lagrange_coeff_bound (D : ℕ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ q : ℝ[X], q.natDegree ≤ D → ∀ M : ℝ, (∀ t ≤ D, |q.eval (t : ℝ)| ≤ M) →
      ∀ m, |q.coeff m| ≤ Λ * M := by
  classical
  set s : Finset ℕ := range (D + 1)
  set v : ℕ → ℝ := fun t => (t : ℝ)
  have hinj : Set.InjOn v s := fun a _ b _ h => by simp only [v, Nat.cast_inj] at h; exact h
  set c : ℕ → ℕ → ℝ := fun m t => (Lagrange.basis s v t).coeff m
  refine ⟨∑ m ∈ range (D + 1), ∑ t ∈ s, |c m t|, by positivity, fun q hq M hM m => ?_⟩
  have hdeg : q.degree < s.card := by
    rw [card_range]
    exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hq)
  have hq' := Lagrange.eq_interpolate hinj hdeg
  have hcoeff : q.coeff m = ∑ t ∈ s, q.eval (v t) * c m t := by
    conv_lhs => rw [hq']
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    exact Finset.sum_congr rfl fun t _ => by rw [coeff_C_mul]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  by_cases hm : m ≤ D
  · rw [hcoeff]
    calc |∑ t ∈ s, q.eval (v t) * c m t| ≤ ∑ t ∈ s, |q.eval (v t)| * |c m t| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun t _ => abs_mul _ _
      _ ≤ ∑ t ∈ s, M * |c m t| :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
            (hM t (by have := mem_range.1 ht; omega)) (abs_nonneg _)
      _ = (∑ t ∈ s, |c m t|) * M := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      _ ≤ (∑ m ∈ range (D + 1), ∑ t ∈ s, |c m t|) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM0
          exact Finset.single_le_sum (f := fun m => ∑ t ∈ s, |c m t|) (fun _ _ => by positivity)
            (mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]; positivity

end LeanProofs.E142.PeriodicLifts
