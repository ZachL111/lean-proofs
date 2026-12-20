import LeanProofs.Common.ClockNB
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Polynomials with nonnegative coefficients, the renewal bound, and the pointwise inequality

Used for Lemma 2 of `graph-hunt-2/one-tick` (see `ClockPolar.lean`).

* `NonnegCoeffs p`: every coefficient of the real polynomial `p` is nonnegative.
* `renewal_coeff_le_one`: if `Ψ` has nonnegative coefficients, `Ψ(0) = 0` and `Ψ(1) ≤ 1`, every coefficient
  of `Σ_{k<N} Ψ^k` is at most one (a renewal sequence is at most one).
* `pointwise_bound`: for `X > 0`, `C ≥ 0`, `H` with nonnegative coefficients, `H(0) = 0`, `H(1) ≤ C`, `r ≥ 1`:
  `Σ_{k ≤ K} [z^r] H^k · (s-1+k)!/(k! (X+C)^{s+k}) ≤ B_s (s-1)!/X^s`.
-/

namespace LeanProofs

open Polynomial Finset

/-- Every coefficient of `p` is nonnegative. -/
def NonnegCoeffs (p : Polynomial ℝ) : Prop := ∀ n, 0 ≤ p.coeff n

namespace NonnegCoeffs

lemma zero : NonnegCoeffs 0 := fun n => by simp

lemma one : NonnegCoeffs 1 := fun n => by
  rw [coeff_one]; split_ifs <;> norm_num

lemma X' : NonnegCoeffs X := fun n => by
  rw [coeff_X]; split_ifs <;> norm_num

lemma C' {c : ℝ} (hc : 0 ≤ c) : NonnegCoeffs (C c) := fun n => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma add {p q : Polynomial ℝ} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) : NonnegCoeffs (p + q) :=
  fun n => by rw [coeff_add]; exact add_nonneg (hp n) (hq n)

lemma mul {p q : Polynomial ℝ} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) : NonnegCoeffs (p * q) :=
  fun n => by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma pow {p : Polynomial ℝ} (hp : NonnegCoeffs p) (k : ℕ) : NonnegCoeffs (p ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ]; exact ih.mul hp

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℝ} (hf : ∀ i ∈ s, NonnegCoeffs (f i)) :
    NonnegCoeffs (∑ i ∈ s, f i) := fun n => by
  rw [finsetSum_coeff]; exact Finset.sum_nonneg fun i hi => hf i hi n

lemma prod {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℝ} (hf : ∀ i ∈ s, NonnegCoeffs (f i)) :
    NonnegCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

lemma smul {p : Polynomial ℝ} (hp : NonnegCoeffs p) {c : ℝ} (hc : 0 ≤ c) : NonnegCoeffs (c • p) :=
  fun n => by rw [coeff_smul, smul_eq_mul]; exact mul_nonneg hc (hp n)

end NonnegCoeffs

/-- A partial sum of the coefficients of a polynomial with nonnegative coefficients is at most its value at
`1`. -/
lemma sum_coeff_le_eval_one {p : Polynomial ℝ} (hp : NonnegCoeffs p) (N : ℕ) :
    ∑ i ∈ range N, p.coeff i ≤ p.eval 1 := by
  have hM : p.natDegree < max N (p.natDegree + 1) := lt_max_of_lt_right (Nat.lt_succ_self _)
  rw [eval_eq_sum_range' hM]
  simp only [one_pow, mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (le_max_left _ _))
    (fun i _ _ => hp i)

lemma coeff_le_eval_one {p : Polynomial ℝ} (hp : NonnegCoeffs p) (n : ℕ) : p.coeff n ≤ p.eval 1 := by
  have := sum_coeff_le_eval_one hp (n + 1)
  rw [Finset.sum_range_succ] at this
  have h0 : 0 ≤ ∑ i ∈ range n, p.coeff i := Finset.sum_nonneg fun i _ => hp i
  linarith

lemma eval_one_nonneg {p : Polynomial ℝ} (hp : NonnegCoeffs p) : 0 ≤ p.eval 1 :=
  (hp 0).trans (coeff_le_eval_one hp 0)

/-- A polynomial with nonnegative coefficients and value `≤ 0` at `1` is zero. -/
lemma eq_zero_of_eval_one_le {p : Polynomial ℝ} (hp : NonnegCoeffs p) (h : p.eval 1 ≤ 0) : p = 0 := by
  ext n
  have := coeff_le_eval_one hp n
  simp only [coeff_zero]
  linarith [hp n]

/-- **Renewal bound.** If `Ψ` has nonnegative coefficients, `Ψ(0) = 0` and `Ψ(1) ≤ 1`, every coefficient of
`Σ_{k<N} Ψ^k` is at most one. -/
lemma renewal_coeff_le_one {Ψ : Polynomial ℝ} (hΨ : NonnegCoeffs Ψ) (h0 : Ψ.coeff 0 = 0)
    (h1 : Ψ.eval 1 ≤ 1) : ∀ N m, (∑ k ∈ range N, Ψ ^ k).coeff m ≤ 1 := by
  intro N
  induction N with
  | zero => intro m; simp
  | succ N ih =>
    intro m
    have hU : ∑ k ∈ range (N + 1), Ψ ^ k = 1 + Ψ * ∑ k ∈ range N, Ψ ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, pow_succ']
      ring
    rw [hU, coeff_add, coeff_mul]
    have hsum : ∑ x ∈ antidiagonal m, Ψ.coeff x.1 * (∑ k ∈ range N, Ψ ^ k).coeff x.2 ≤
        ∑ x ∈ antidiagonal m, Ψ.coeff x.1 := by
      apply Finset.sum_le_sum
      intro x _
      have := ih x.2
      have hp := hΨ x.1
      nlinarith
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h0]
    · have hc1 : (1 : Polynomial ℝ).coeff m = 0 := by rw [coeff_one]; simp [hm.ne']
      rw [hc1, zero_add]
      refine hsum.trans ?_
      -- `Σ_{i+j=m} ψ_i ≤ Σ_{i ≤ m} ψ_i ≤ Ψ(1) ≤ 1`
      have : ∑ x ∈ antidiagonal m, Ψ.coeff x.1 = ∑ i ∈ range (m + 1), Ψ.coeff i := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => Ψ.coeff i)]
      rw [this]
      exact (sum_coeff_le_eval_one hΨ (m + 1)).trans h1

/-- The coefficient form of `C(s+k-1, k)`: `C(s+k-1,k) k! (s-1)! = (s-1+k)!`. -/
lemma choose_mul_factorials (s k : ℕ) (hs : 1 ≤ s) :
    ((s + k - 1).choose k : ℝ) * (k.factorial : ℝ) * ((s - 1).factorial : ℝ) =
      ((s - 1 + k).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := s + k - 1) (k := k) (by omega)
  rw [show s + k - 1 - k = s - 1 by omega, show s + k - 1 = s - 1 + k by omega] at h
  rw [show s + k - 1 = s - 1 + k by omega]
  exact_mod_cast h

/-- **The pointwise inequality.** For `X > 0`, `C ≥ 0`, `H` with nonnegative coefficients, `H(0) = 0` and
`H(1) ≤ C`, and `r ≥ 1`:
`Σ_{k ≤ K} [z^r] H^k · (s-1+k)!/(k! (X+C)^{s+k}) ≤ B_s · (s-1)!/X^s`. -/
theorem pointwise_bound (s r K : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) (X Cc : ℝ) (hX : 0 < X) (hC : 0 ≤ Cc)
    (H : Polynomial ℝ) (hH : NonnegCoeffs H) (hH0 : H.coeff 0 = 0) (hH1 : H.eval 1 ≤ Cc) :
    ∑ k ∈ range (K + 1), (H ^ k).coeff r *
        (((s - 1 + k).factorial : ℝ) / ((k.factorial : ℝ) * (X + Cc) ^ (s + k))) ≤
      clockBd s * (((s - 1).factorial : ℝ) / X ^ s) := by
  have hrhs : 0 ≤ clockBd s * (((s - 1).factorial : ℝ) / X ^ s) := by
    have := clockBd_nonneg s; positivity
  rcases hC.lt_or_eq with hCpos | hC0
  · -- normalize `Ψ = H / C`
    set Ψ : Polynomial ℝ := Cc⁻¹ • H with hΨdef
    have hΨ : NonnegCoeffs Ψ := hH.smul (by positivity)
    have hΨ0 : Ψ.coeff 0 = 0 := by simp [hΨdef, hH0]
    have hΨ1 : Ψ.eval 1 ≤ 1 := by
      rw [hΨdef, eval_smul, smul_eq_mul]
      rw [inv_mul_le_iff₀ hCpos, mul_one]; exact hH1
    have hHk : ∀ k, (H ^ k).coeff r = Cc ^ k * (Ψ ^ k).coeff r := by
      intro k
      have : H = Cc • Ψ := by rw [hΨdef, smul_smul, mul_inv_cancel₀ hCpos.ne', one_smul]
      rw [this, smul_pow, coeff_smul, smul_eq_mul]
    set p : ℝ := X / (X + Cc) with hp
    have hXC : 0 < X + Cc := by linarith
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by rw [hp, div_le_one hXC]; linarith
    have hterm : ∀ k, (H ^ k).coeff r *
        (((s - 1 + k).factorial : ℝ) / ((k.factorial : ℝ) * (X + Cc) ^ (s + k))) =
        (Ψ ^ k).coeff r * ((((s + k - 1).choose k : ℝ) * (p ^ s * (1 - p) ^ k)) *
          (((s - 1).factorial : ℝ) / X ^ s)) := by
      intro k
      rw [hHk k, ← choose_mul_factorials s k hs]
      have h1p : 1 - p = Cc / (X + Cc) := by rw [hp]; field_simp; ring
      rw [h1p, hp, div_pow, div_pow, pow_add]
      field_simp
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    have hle : ∀ k ∈ range (K + 1), (Ψ ^ k).coeff r * ((((s + k - 1).choose k : ℝ) *
        (p ^ s * (1 - p) ^ k)) * (((s - 1).factorial : ℝ) / X ^ s)) ≤
        (Ψ ^ k).coeff r * (clockBd s * (((s - 1).factorial : ℝ) / X ^ s)) := by
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : (Ψ ^ 0).coeff r = 0 := by rw [pow_zero, coeff_one]; simp; omega
        rw [this]; simp
      · apply mul_le_mul_of_nonneg_left _ ((hΨ.pow k) r)
        apply mul_le_mul_of_nonneg_right (negBinom_le_clockBd s k hs hk p hp0 hp1) (by positivity)
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_mul, ← finsetSum_coeff]
    have := renewal_coeff_le_one hΨ hΨ0 hΨ1 (K + 1) r
    calc (∑ k ∈ range (K + 1), Ψ ^ k).coeff r * (clockBd s * (((s - 1).factorial : ℝ) / X ^ s))
        ≤ 1 * (clockBd s * (((s - 1).factorial : ℝ) / X ^ s)) :=
          mul_le_mul_of_nonneg_right this hrhs
      _ = _ := one_mul _
  · -- `C = 0` forces `H = 0`
    subst hC0
    have hH' : H = 0 := eq_zero_of_eval_one_le hH hH1
    subst hH'
    refine le_trans (le_of_eq ?_) hrhs
    apply Finset.sum_eq_zero
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [coeff_one]; omega
    · simp [zero_pow hk.ne']

end LeanProofs
