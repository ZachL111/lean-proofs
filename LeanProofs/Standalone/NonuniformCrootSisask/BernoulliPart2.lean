import LeanProofs.Standalone.NonuniformCrootSisask.SanityMain
import LeanProofs.Common.FourierNorms
import Mathlib.Algebra.Order.Chebyshev

/-!
# Theorem 1(2) of nonuniform-croot-sisask (norm monotonicity), source lines 371-399

`θ = s_{2p}^{1/(2p-1)} ∈ (0,1]`, `θ ≥ (r₁)^{2p/(2p-1)}` (Jensen on `A`), and `(s_p/s_{2p})^{1/p} ≤ 1/θ`
(Lyapunov under the law `ν = q/|A|`, here `moment_norm_mono` of `Common/FourierNorms.lean` with weight `N q/|A|`).
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset
open scoped BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma sum_qfun {Q : G → ℝ} (hQ : IsProbDist Q) {A : Finset G} (hA : A.Nonempty) :
    ∑ x, qfun Q A x = A.card := by
  have h := smom_one hQ hA
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold smom at h
  simp only [pow_one] at h
  rwa [div_eq_one_iff_eq hc.ne'] at h

lemma smom_pos {Q : G → ℝ} (hQ : IsProbDist Q) {A : Finset G} (hA : A.Nonempty) (j : ℕ) : 0 < smom Q A j := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold smom
  apply div_pos _ hc
  obtain ⟨x, hx⟩ : ∃ x, 0 < qfun Q A x := by
    by_contra hcon
    push Not at hcon
    have : ∑ x, qfun Q A x ≤ 0 := sum_nonpos fun x _ => hcon x
    rw [sum_qfun hQ hA] at this
    linarith
  exact lt_of_lt_of_le (pow_pos hx j)
    (single_le_sum (f := fun x => qfun Q A x ^ j) (fun y _ => pow_nonneg (qfun_mem_Icc hQ A y).1 j) (mem_univ x))

lemma smom_le_one {Q : G → ℝ} (hQ : IsProbDist Q) {A : Finset G} (hA : A.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    smom Q A j ≤ 1 := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold smom
  rw [div_le_one hc, ← sum_qfun hQ hA]
  exact sum_le_sum fun x _ => pow_le_of_le_one (qfun_mem_Icc hQ A x).1 (qfun_mem_Icc hQ A x).2 (by omega)

/-- `s_j` as a Lyapunov moment: `s_{a+1} = 𝔼ₓ w(x) |q(x)|^a` with `w = N q/|A|`. -/
lemma smom_eq_moment {Q : G → ℝ} (hQ : IsProbDist Q) {A : Finset G} (hA : A.Nonempty) (a : ℕ) :
    smom Q A (a + 1) = 𝔼 x, ((Fintype.card G : ℝ) * qfun Q A x / A.card) * |qfun Q A x| ^ (a : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  unfold smom
  rw [div_eq_div_iff (by exact_mod_cast hA.card_pos.ne') hN.ne']
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [abs_of_nonneg (qfun_mem_Icc hQ A x).1, Real.rpow_natCast]
  field_simp
  ring

theorem theorem_1_part2 {Q : G → ℝ} (hQ : IsProbDist Q) {A : Finset G} (hA : A.Nonempty) {p : ℕ} (hp : 1 ≤ p) :
    0 < smom Q A (2 * p) ^ ((1 : ℝ) / (2 * p - 1)) ∧ smom Q A (2 * p) ^ ((1 : ℝ) / (2 * p - 1)) ≤ 1 ∧
    runif Q A ^ ((2 * p : ℝ) / (2 * p - 1)) ≤ smom Q A (2 * p) ^ ((1 : ℝ) / (2 * p - 1)) ∧
    (smom Q A p / smom Q A (2 * p)) ^ ((1 : ℝ) / p) ≤ 1 / smom Q A (2 * p) ^ ((1 : ℝ) / (2 * p - 1)) := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : (0 : ℝ) < 2 * p - 1 := by linarith
  set s2 := smom Q A (2 * p)
  have hs2 : 0 < s2 := smom_pos hQ hA _
  have hs21 : s2 ≤ 1 := smom_le_one hQ hA (by omega)
  set θ := s2 ^ ((1 : ℝ) / (2 * p - 1))
  have hθ : 0 < θ := Real.rpow_pos_of_pos hs2 _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hs2.le hs21 (by positivity)
  have hθpow : θ ^ ((2 * p : ℝ) - 1) = s2 := by
    simp only [θ]
    rw [← Real.rpow_mul hs2.le, one_div_mul_cancel hden.ne', Real.rpow_one]
  refine ⟨hθ, hθ1, ?_, ?_⟩
  · -- Jensen on `A`
    have hr : runif Q A = (∑ x ∈ A, qfun Q A x) / A.card := runif_eq_avg_qfun Q hA
    have hr0 : 0 ≤ runif Q A := by
      rw [hr]; exact div_nonneg (sum_nonneg fun x _ => (qfun_mem_Icc hQ A x).1) hc.le
    have hJ : runif Q A ^ (2 * p) ≤ s2 := by
      have h1 := pow_sum_div_card_le_sum_pow (s := A) (f := qfun Q A)
        (fun x _ => (qfun_mem_Icc hQ A x).1) (2 * p - 1)
      rw [show 2 * p - 1 + 1 = 2 * p by omega] at h1
      have h2 : ∑ x ∈ A, qfun Q A x ^ (2 * p) ≤ ∑ x, qfun Q A x ^ (2 * p) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => pow_nonneg (qfun_mem_Icc hQ A x).1 _)
      rw [hr, div_pow]
      simp only [s2, smom]
      rw [div_le_div_iff₀ (by positivity) hc]
      have e : (A.card : ℝ) ^ (2 * p) = (A.card : ℝ) ^ (2 * p - 1) * A.card := by
        rw [← pow_succ, show 2 * p - 1 + 1 = 2 * p by omega]
      rw [e, ← mul_assoc]
      rw [div_le_iff₀ (by positivity)] at h1
      have h3 : (∑ x ∈ A, qfun Q A x) ^ (2 * p) ≤ (∑ x, qfun Q A x ^ (2 * p)) * (A.card : ℝ) ^ (2 * p - 1) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have := mul_le_mul_of_nonneg_right h3 hc.le
      linarith
    calc runif Q A ^ ((2 * p : ℝ) / (2 * p - 1)) = (runif Q A ^ (2 * p)) ^ ((1 : ℝ) / (2 * p - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]; push_cast; ring_nf
      _ ≤ θ := Real.rpow_le_rpow (pow_nonneg hr0 _) hJ (by positivity)
  · -- `s_p ≤ θ^{p-1}`
    have hsp : smom Q A p ≤ θ ^ ((p : ℝ) - 1) := by
      rcases Nat.eq_or_lt_of_le hp with h1 | h2
      · subst h1
        rw [smom_one hQ hA]; simp
      · obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
        have ha : 1 ≤ a := by omega
        have haR : (0 : ℝ) < a := by exact_mod_cast ha
        have hw : ∀ x, 0 ≤ (Fintype.card G : ℝ) * qfun Q A x / A.card := fun x =>
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (qfun_mem_Icc hQ A x).1) hc.le
        have hw1 : 𝔼 x, ((Fintype.card G : ℝ) * qfun Q A x / A.card) = 1 := by
          have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
          rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← sum_div, ← mul_sum, sum_qfun hQ hA]
          field_simp
        have hL := LeanProofs.FinAnalysis.moment_norm_mono _ (qfun Q A) hw hw1 haR
          (show (a : ℝ) ≤ ((2 * a + 1 : ℕ) : ℝ) by push_cast; linarith)
        rw [← smom_eq_moment hQ hA, ← smom_eq_moment hQ hA,
          show 2 * a + 1 + 1 = 2 * (a + 1) by ring] at hL
        have hsp0 : 0 ≤ smom Q A (a + 1) := (smom_pos hQ hA _).le
        have e2 : ((2 * a + 1 : ℕ) : ℝ) = 2 * ((a + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
        rw [e2] at hL
        have e3 : ((a + 1 : ℕ) : ℝ) - 1 = a := by push_cast; ring
        rw [e3]
        calc smom Q A (a + 1) = (smom Q A (a + 1) ^ (1 / (a : ℝ))) ^ (a : ℝ) := by
              rw [← Real.rpow_mul hsp0, one_div_mul_cancel haR.ne', Real.rpow_one]
          _ ≤ θ ^ (a : ℝ) := Real.rpow_le_rpow (by positivity) hL haR.le
    have hpR0 : (0 : ℝ) < p := by linarith
    have hratio : smom Q A p / s2 ≤ θ ^ (-(p : ℝ)) := by
      rw [div_le_iff₀ hs2, ← hθpow, ← Real.rpow_add hθ]
      calc smom Q A p ≤ θ ^ ((p : ℝ) - 1) := hsp
        _ = θ ^ (-(p : ℝ) + (2 * p - 1)) := by ring_nf
    calc (smom Q A p / s2) ^ ((1 : ℝ) / p) ≤ (θ ^ (-(p : ℝ))) ^ ((1 : ℝ) / p) :=
          Real.rpow_le_rpow (div_nonneg (smom_pos hQ hA _).le hs2.le) hratio (by positivity)
      _ = 1 / θ := by
          rw [← Real.rpow_mul hθ.le, show -(p : ℝ) * (1 / p) = -1 by field_simp, Real.rpow_neg_one, one_div]

end LeanProofs.Standalone.NonuniformCrootSisask
