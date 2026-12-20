import LeanProofs.Standalone.NonuniformCrootSisask.BernoulliPart1

/-!
# Theorem 1 of nonuniform-croot-sisask

Part (1): sum the per-point bound `moment_Y` over `x`, with `g_X(x) - q(x) = Y_x/k`, `∑ q^p = s_p |A|` and
`∑ q = |A|`. Part (2): `theorem_1_part2`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset Real

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma gX_sub_eq {Q : G → ℝ} (A : Finset G) {k : ℕ} (hk : 1 ≤ k) (X : Fin k → G) (x : G) :
    gX A X x - qfun Q A x = Ysum Q A x X / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkR : (k : ℝ) ≠ 0 := by linarith
  unfold gX Ysum
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem theorem_1 : Theorem_1 := by
  intro G _ _ A hA Q hQ k hk
  refine ⟨fun p hp => ?_, fun p hp => theorem_1_part2 hQ hA hp⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set C := exp 1 * Real.sqrt (2 * p)
  have hC : 0 ≤ C := by positivity
  have hsp : ∑ x, qfun Q A x ^ p = smom Q A p * A.card := by
    unfold smom; field_simp
  calc ∑ X : Fin k → G, prodW Q X * ∑ x, (gX A X x - qfun Q A x) ^ (2 * p)
      = ∑ x, (∑ X : Fin k → G, prodW Q X * Ysum Q A x X ^ (2 * p)) / (k : ℝ) ^ (2 * p) := by
        simp_rw [gX_sub_eq A hk, div_pow, mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_div]
        exact sum_congr rfl fun X _ => by ring
    _ ≤ ∑ x, C * ((2 * p : ℝ) ^ p * ((k : ℝ) * qfun Q A x) ^ p +
          (2 * p : ℝ) ^ (2 * p) * ((k : ℝ) * qfun Q A x)) / (k : ℝ) ^ (2 * p) :=
        sum_le_sum fun x _ => div_le_div_of_nonneg_right (moment_Y hQ A x k hp) (by positivity)
    _ = C * ((2 * p : ℝ) ^ p * (k : ℝ) ^ p * (∑ x, qfun Q A x ^ p) +
          (2 * p : ℝ) ^ (2 * p) * k * (∑ x, qfun Q A x)) / (k : ℝ) ^ (2 * p) := by
        rw [← sum_div]
        congr 1
        simp only [mul_pow, mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> exact sum_congr rfl fun x _ => by ring
    _ = C * (((2 * p : ℝ) ^ p * smom Q A p) / (k : ℝ) ^ p + (2 * p : ℝ) ^ (2 * p) / (k : ℝ) ^ (2 * p - 1)) *
          (A.card : ℝ) := by
        rw [hsp, sum_qfun hQ hA]
        obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
        field_simp
        ring

end LeanProofs.Standalone.NonuniformCrootSisask
