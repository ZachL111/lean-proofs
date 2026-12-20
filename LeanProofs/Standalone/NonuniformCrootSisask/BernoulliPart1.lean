import LeanProofs.Standalone.NonuniformCrootSisask.BernoulliPart2
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 1(1) of nonuniform-croot-sisask (Bernoulli `L^{2p}` moment bound), source lines 292-369

For fixed `x`, `Y = ∑_j (1_A(x - X_j) - q(x))` is a sum of `k` i.i.d. centred Bernoulli(`q(x)`) variables. Route:
* MGF: `E e^{λ(B-q)} = e^{-λq}(1 + q(e^λ - 1)) ≤ exp(q(e^λ - 1 - λ))`; for the other sign use
  `e^{-λ} - 1 + λ ≤ e^λ - 1 - λ` (`λ ≤ sinh λ`). This replaces the paper's series computation (same bound).
* `E cosh(λY) ≤ exp(v(e^λ - 1 - λ))`, `v = kq`; `t^{2p}/(2p)! ≤ cosh t` and `≤ cosh t - 1` (series of `cosh`).
* Case `v ≥ p`: `λ = √(p/v) ≤ 1`, `e^λ - 1 - λ ≤ λ²` (Mathlib's `Real.abs_exp_sub_one_sub_id_le`; the paper uses
  `(e-2)λ²`, a sharper constant that is not needed). Case `v < p`: `λ = 1`, `e^u - 1 ≤ u e^u`, `e - 2 ≤ 1`.
* Stirling `n! ≤ e √n (n/e)^n` from Mathlib's `Stirling.stirlingSeq` (antitone, value `e/√2` at `1`); the paper
  derives the same bound from concavity of `log`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset Real

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- `n! ≤ e √n (n/e)^n` for `n ≥ 1` (eq:stirling). -/
lemma factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ exp 1 * Real.sqrt n * ((n : ℝ) / exp 1) ^ n := by
  have hanti := Stirling.stirlingSeq'_antitone (show 0 ≤ n - 1 by omega)
  simp only [Function.comp, Nat.succ_eq_add_one, show n - 1 + 1 = n by omega, zero_add,
    Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hpos : 0 < Real.sqrt (2 * n : ℝ) * ((n : ℝ) / exp 1) ^ n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [div_le_iff₀ hpos] at hanti
  have h2 : Real.sqrt (2 * n : ℝ) = Real.sqrt 2 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  calc (n.factorial : ℝ) ≤ exp 1 / Real.sqrt 2 * (Real.sqrt (2 * n : ℝ) * ((n : ℝ) / exp 1) ^ n) := hanti
    _ = exp 1 * Real.sqrt n * ((n : ℝ) / exp 1) ^ n := by rw [h2]; field_simp

lemma pow_div_factorial_le_cosh (t : ℝ) (m : ℕ) : t ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ cosh t :=
  le_hasSum (Real.hasSum_cosh t) m (fun j _ =>
    div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) j) (Nat.cast_nonneg _))

lemma one_add_pow_div_factorial_le_cosh (t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    1 + t ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ cosh t := by
  have h := sum_le_hasSum ({0, m} : Finset ℕ) (fun j _ =>
    div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) j) (Nat.cast_nonneg _)) (Real.hasSum_cosh t)
  rw [sum_pair (by omega)] at h
  simpa using h

lemma expect_prod {Q : G → ℝ} (k : ℕ) (φ : G → ℝ) :
    ∑ X : Fin k → G, prodW Q X * ∏ j, φ (X j) = (∑ y, Q y * φ y) ^ k := by
  unfold prodW
  rw [← Fin.prod_const k (∑ y, Q y * φ y), Fintype.prod_sum]
  exact sum_congr rfl fun X _ => by rw [← prod_mul_distrib]

lemma expect_one {Q : G → ℝ} (hQ : IsProbDist Q) (k : ℕ) : ∑ X : Fin k → G, prodW Q X = 1 := by
  have := expect_prod (Q := Q) k (fun _ => 1)
  simpa [hQ.2] using this

lemma prodW_nonneg {Q : G → ℝ} (hQ : IsProbDist Q) {k : ℕ} (X : Fin k → G) : 0 ≤ prodW Q X :=
  prod_nonneg fun j _ => hQ.1 _

/-- The centred sum `Y = ∑_j (1_A(x - X_j) - q(x))`. -/
noncomputable def Ysum (Q : G → ℝ) (A : Finset G) (x : G) {k : ℕ} (X : Fin k → G) : ℝ :=
  ∑ j, (ind A (x - X j) - qfun Q A x)

lemma mgf_one {Q : G → ℝ} (hQ : IsProbDist Q) (A : Finset G) (x : G) (t : ℝ) :
    ∑ y, Q y * exp (t * (ind A (x - y) - qfun Q A x)) ≤ exp (qfun Q A x * (exp t - 1 - t)) := by
  set q := qfun Q A x
  have hrw : ∀ y, exp (t * (ind A (x - y) - q)) = exp (-(t * q)) * (1 + ind A (x - y) * (exp t - 1)) := by
    intro y
    classical
    unfold ind
    split_ifs
    · rw [mul_sub, mul_one, sub_eq_add_neg, exp_add]; ring
    · simp
  simp_rw [hrw]
  have hq : ∑ y, Q y * ind A (x - y) = q := rfl
  calc ∑ y, Q y * (exp (-(t * q)) * (1 + ind A (x - y) * (exp t - 1)))
      = exp (-(t * q)) * (∑ y, Q y + (∑ y, Q y * ind A (x - y)) * (exp t - 1)) := by
        rw [sum_mul, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = exp (-(t * q)) * (1 + q * (exp t - 1)) := by rw [hQ.2, hq]
    _ ≤ exp (-(t * q)) * exp (q * (exp t - 1)) := by
        gcongr
        have := add_one_le_exp (q * (exp t - 1))
        linarith
    _ = exp (q * (exp t - 1 - t)) := by rw [← exp_add]; ring_nf

lemma mgf_Y {Q : G → ℝ} (hQ : IsProbDist Q) (A : Finset G) (x : G) (k : ℕ) (t : ℝ) :
    ∑ X : Fin k → G, prodW Q X * exp (t * Ysum Q A x X) ≤ exp (k * qfun Q A x * (exp t - 1 - t)) := by
  have h1 : ∀ X : Fin k → G, exp (t * Ysum Q A x X) = ∏ j, exp (t * (ind A (x - X j) - qfun Q A x)) := by
    intro X; unfold Ysum; rw [mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [expect_prod k (fun y => exp (t * (ind A (x - y) - qfun Q A x)))]
  have h0 : 0 ≤ ∑ y, Q y * exp (t * (ind A (x - y) - qfun Q A x)) :=
    sum_nonneg fun y _ => mul_nonneg (hQ.1 y) (exp_pos _).le
  calc (∑ y, Q y * exp (t * (ind A (x - y) - qfun Q A x))) ^ k ≤ (exp (qfun Q A x * (exp t - 1 - t))) ^ k :=
        pow_le_pow_left₀ h0 (mgf_one hQ A x t) k
    _ = exp (k * qfun Q A x * (exp t - 1 - t)) := by rw [← exp_nat_mul]; ring_nf

lemma expect_cosh_Y {Q : G → ℝ} (hQ : IsProbDist Q) (A : Finset G) (x : G) (k : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∑ X : Fin k → G, prodW Q X * cosh (l * Ysum Q A x X) ≤ exp (k * qfun Q A x * (exp l - 1 - l)) := by
  have hv : 0 ≤ (k : ℝ) * qfun Q A x := mul_nonneg (Nat.cast_nonneg _) (qfun_mem_Icc hQ A x).1
  have hsign : exp (-l) - 1 - -l ≤ exp l - 1 - l := by
    have := (Real.self_le_sinh_iff (x := l)).2 hl
    rw [Real.sinh_eq] at this
    linarith
  have hp := mgf_Y hQ A x k l
  have hm := mgf_Y hQ A x k (-l)
  simp_rw [Real.cosh_eq]
  calc ∑ X : Fin k → G, prodW Q X * ((exp (l * Ysum Q A x X) + exp (-(l * Ysum Q A x X))) / 2)
      = (∑ X : Fin k → G, prodW Q X * exp (l * Ysum Q A x X) +
          ∑ X : Fin k → G, prodW Q X * exp (-l * Ysum Q A x X)) / 2 := by
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun X _ => by rw [neg_mul]; ring
    _ ≤ (exp (k * qfun Q A x * (exp l - 1 - l)) + exp (k * qfun Q A x * (exp (-l) - 1 - -l))) / 2 := by
        gcongr
    _ ≤ (exp (k * qfun Q A x * (exp l - 1 - l)) + exp (k * qfun Q A x * (exp l - 1 - l))) / 2 := by
        gcongr
    _ = exp (k * qfun Q A x * (exp l - 1 - l)) := by ring

/-- The per-point moment bound: `E Y^{2p} ≤ e √(2p) ((2p)^p v^p + (2p)^{2p} v)`, `v = k q(x)`. -/
theorem moment_Y {Q : G → ℝ} (hQ : IsProbDist Q) (A : Finset G) (x : G) (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ X : Fin k → G, prodW Q X * Ysum Q A x X ^ (2 * p) ≤
      exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ p * ((k : ℝ) * qfun Q A x) ^ p +
        (2 * p : ℝ) ^ (2 * p) * ((k : ℝ) * qfun Q A x)) := by
  set v := (k : ℝ) * qfun Q A x with hvdef
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) (qfun_mem_Icc hQ A x).1
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hfact := factorial_le_stirling (n := 2 * p) (by omega)
  push_cast at hfact
  have hfpos : (0 : ℝ) < ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he1 : (0 : ℝ) < exp 1 := exp_pos 1
  have hS : (0 : ℝ) ≤ exp 1 * Real.sqrt (2 * p) := by positivity
  -- `(2p/e)^{2p} = (2p)^{2p} e^{-2p}`
  have hstir : ((2 * p).factorial : ℝ) ≤ exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ (2 * p) / exp (2 * p)) := by
    calc ((2 * p).factorial : ℝ) ≤ exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) / exp 1) ^ (2 * p) := hfact
      _ = exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ (2 * p) / exp (2 * p)) := by
          rw [div_pow, ← exp_nat_mul]; push_cast; ring_nf
  by_cases hcase : (p : ℝ) ≤ v
  · -- case `v ≥ p`, `λ = √(p/v)`
    have hvpos : 0 < v := lt_of_lt_of_le (by linarith) hcase
    set l := Real.sqrt (p / v)
    have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
    have hl1 : l ≤ 1 := by
      rw [Real.sqrt_le_one]; rw [div_le_one hvpos]; exact hcase
    have hl2 : l ^ 2 = p / v := Real.sq_sqrt (by positivity)
    have hexp : exp l - 1 - l ≤ l ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := l) (by rw [abs_of_pos hl0]; exact hl1)
      exact (le_abs_self _).trans this
    have hcosh := expect_cosh_Y hQ A x k hl0.le
    rw [← hvdef] at hcosh
    have hcosh2 : ∑ X : Fin k → G, prodW Q X * cosh (l * Ysum Q A x X) ≤ exp p := by
      refine hcosh.trans (exp_le_exp.2 ?_)
      calc v * (exp l - 1 - l) ≤ v * l ^ 2 := mul_le_mul_of_nonneg_left hexp hv
        _ = p := by rw [hl2]; field_simp
    have hpt : ∀ X : Fin k → G, Ysum Q A x X ^ (2 * p) ≤
        ((2 * p).factorial : ℝ) / l ^ (2 * p) * cosh (l * Ysum Q A x X) := by
      intro X
      have := pow_div_factorial_le_cosh (l * Ysum Q A x X) p
      rw [mul_pow, div_le_iff₀ hfpos] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hlpow : l ^ (2 * p) = (p / v) ^ p := by rw [pow_mul, hl2]
    calc ∑ X : Fin k → G, prodW Q X * Ysum Q A x X ^ (2 * p)
        ≤ ∑ X : Fin k → G, prodW Q X * (((2 * p).factorial : ℝ) / l ^ (2 * p) * cosh (l * Ysum Q A x X)) :=
          sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hpt X) (prodW_nonneg hQ X)
      _ = ((2 * p).factorial : ℝ) / l ^ (2 * p) * ∑ X : Fin k → G, prodW Q X * cosh (l * Ysum Q A x X) := by
          rw [mul_sum]; exact sum_congr rfl fun X _ => by ring
      _ ≤ ((2 * p).factorial : ℝ) / l ^ (2 * p) * exp p :=
          mul_le_mul_of_nonneg_left hcosh2 (by positivity)
      _ ≤ exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ (2 * p) / exp (2 * p)) / (p / v) ^ p * exp p := by
          rw [hlpow]; gcongr
      _ = exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ p * v ^ p * (2 / exp 1) ^ p) := by
          have hp0 : (p : ℝ) ≠ 0 := by positivity
          have hv0 : v ≠ 0 := hvpos.ne'
          have he0 : exp 1 ≠ 0 := he1.ne'
          have key : (2 * (p : ℝ)) ^ (2 * p) / exp (2 * (p : ℝ)) / ((p : ℝ) / v) ^ p * exp (p : ℝ) =
              (2 * p : ℝ) ^ p * v ^ p * (2 / exp 1) ^ p := by
            have e1 : exp (2 * (p : ℝ)) = exp 1 ^ p * exp 1 ^ p := by
              rw [← pow_add, ← Real.exp_nat_mul]; push_cast; ring_nf
            have e2 : exp (p : ℝ) = exp 1 ^ p := by rw [← Real.exp_nat_mul, mul_one]
            have e3 : (2 * (p : ℝ)) ^ (2 * p) = (2 * (p : ℝ)) ^ p * (2 * (p : ℝ)) ^ p := by
              rw [← pow_add]; ring_nf
            rw [e1, e2, e3, div_pow, div_pow, mul_pow]
            field_simp
            try ring
          rw [← key]
          ring
      _ ≤ exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ p * v ^ p * 1) := by
          gcongr
          apply pow_le_one₀ (by positivity)
          rw [div_le_one he1]
          have := Real.add_one_le_exp (1 : ℝ); linarith
      _ ≤ exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ p * v ^ p + (2 * p : ℝ) ^ (2 * p) * v) := by
          gcongr; rw [mul_one]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * p) (2 * p)]
  · -- case `v < p`, `λ = 1`
    push Not at hcase
    have hcosh := expect_cosh_Y hQ A x k zero_le_one
    rw [← hvdef] at hcosh
    simp only [one_mul] at hcosh
    have hpt : ∀ X : Fin k → G, Ysum Q A x X ^ (2 * p) ≤
        ((2 * p).factorial : ℝ) * (cosh (Ysum Q A x X) - 1) := by
      intro X
      have := one_add_pow_div_factorial_le_cosh (Ysum Q A x X) hp
      rw [← le_sub_iff_add_le', div_le_iff₀ hfpos] at this
      linarith
    have he2 : exp 1 - 1 - 1 ≤ 1 := by have := Real.exp_one_lt_d9; linarith
    have he2' : 0 ≤ exp 1 - 1 - 1 := by have := Real.exp_one_gt_d9; linarith
    have hu : exp (v * (exp 1 - 1 - 1)) - 1 ≤ v * exp p := by
      set u := v * (exp 1 - 1 - 1)
      have hu0 : 0 ≤ u := mul_nonneg hv he2'
      have huv : u ≤ v := by simpa using mul_le_mul_of_nonneg_left he2 hv
      have h1 : exp u - 1 ≤ u * exp u := by
        have := add_one_le_exp (-u)
        have hpos := exp_pos u
        have e : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
        nlinarith
      calc exp u - 1 ≤ u * exp u := h1
        _ ≤ v * exp p := mul_le_mul huv (exp_le_exp.2 (by linarith)) (exp_pos _).le hv
    calc ∑ X : Fin k → G, prodW Q X * Ysum Q A x X ^ (2 * p)
        ≤ ∑ X : Fin k → G, prodW Q X * (((2 * p).factorial : ℝ) * (cosh (Ysum Q A x X) - 1)) :=
          sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hpt X) (prodW_nonneg hQ X)
      _ = ((2 * p).factorial : ℝ) * (∑ X : Fin k → G, prodW Q X * cosh (Ysum Q A x X) - 1) := by
          have h1 : ∑ X : Fin k → G, prodW Q X * (((2 * p).factorial : ℝ) * (cosh (Ysum Q A x X) - 1)) =
              ((2 * p).factorial : ℝ) * ∑ X : Fin k → G, prodW Q X * cosh (Ysum Q A x X) -
                ((2 * p).factorial : ℝ) * ∑ X : Fin k → G, prodW Q X := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun X _ => by ring
          rw [h1, expect_one hQ k]; ring
      _ ≤ ((2 * p).factorial : ℝ) * (v * exp p) := by
          gcongr
          linarith
      _ ≤ exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ (2 * p) / exp (2 * p)) * (v * exp p) := by
          gcongr
      _ = exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ (2 * p) * v / exp p) := by
          rw [show exp (2 * (p : ℝ)) = exp (p : ℝ) * exp (p : ℝ) by rw [← exp_add]; ring_nf]
          field_simp
      _ ≤ exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ (2 * p) * v) := by
          gcongr
          rw [div_le_iff₀ (exp_pos _)]
          have : 1 ≤ exp (p : ℝ) := one_le_exp (by linarith)
          nlinarith [mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * p) (2 * p)) hv]
      _ ≤ exp 1 * Real.sqrt (2 * p) * ((2 * p : ℝ) ^ p * v ^ p + (2 * p : ℝ) ^ (2 * p) * v) := by
          gcongr
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * p) p, pow_nonneg hv p]

end LeanProofs.Standalone.NonuniformCrootSisask
