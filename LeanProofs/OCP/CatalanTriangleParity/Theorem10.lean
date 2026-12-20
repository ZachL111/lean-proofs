import LeanProofs.OCP.CatalanTriangleParity.Statements
import LeanProofs.Debts.GuoWangQCatalanSanity


namespace LeanProofs.OCP.CatalanTriangleParity.Thm10
open Polynomial Finset
open LeanProofs.Debts.GuoWangQCatalan (q qint qPoch qbinom B expr IsIntLaurent guoWang_theorem_1_3 q_ne_zero
  one_sub_q_pow_ne_zero qPoch_ne_zero q_eq)

/-- `ℤ[X] → ℚ(q)`. -/
noncomputable def φ : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

lemma φ_injective : Function.Injective φ :=
  (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp (Polynomial.map_injective _ Int.cast_injective)

lemma φ_X : φ X = q := by simp [φ, q_eq]

lemma φ_qint (k : ℕ) : φ (Paper.qint k) = qint k := by
  simp [Paper.qint, qint, map_sum, φ_X]

lemma qPoch_succ (n : ℕ) : qPoch (n + 1) = qPoch n * (1 - q ^ (n + 1)) := by
  simp [qPoch, prod_range_succ]

lemma qPoch_zero : qPoch 0 = 1 := by simp [qPoch]

lemma qbinom_zero_right (n : ℕ) : qbinom n 0 = 1 := by
  rw [qbinom, if_pos (Nat.zero_le n), Nat.sub_zero, qPoch_zero, one_mul, div_self (qPoch_ne_zero n)]

lemma qbinom_self (n : ℕ) : qbinom n n = 1 := by
  rw [qbinom, if_pos le_rfl, Nat.sub_self, qPoch_zero, mul_one, div_self (qPoch_ne_zero n)]

lemma qbinom_of_lt {n k : ℕ} (h : n < k) : qbinom n k = 0 := by simp [qbinom, not_le.mpr h]

lemma qbinom_pascal (M j : ℕ) :
    qbinom (M + 1) (j + 1) = qbinom M j + q ^ (j + 1) * qbinom M (j + 1) := by
  rcases lt_trichotomy j M with h | rfl | h
  · have hj : j + 1 ≤ M := h
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [qbinom, if_pos (show j + 1 ≤ j + 1 + c + 1 by omega), if_pos (show j ≤ j + 1 + c by omega),
      if_pos (show j + 1 ≤ j + 1 + c by omega)]
    rw [show j + 1 + c + 1 - (j + 1) = c + 1 by omega, show j + 1 + c - j = c + 1 by omega,
      show j + 1 + c - (j + 1) = c by omega, qPoch_succ (j + 1 + c), qPoch_succ j, qPoch_succ c]
    have h1 := qPoch_ne_zero j
    have h2 := qPoch_ne_zero c
    have h3 := one_sub_q_pow_ne_zero j
    have h4 := one_sub_q_pow_ne_zero c
    field_simp
    ring
  · rw [qbinom_self, qbinom_self, qbinom_of_lt (Nat.lt_succ_self j), mul_zero, add_zero]
  · rw [qbinom_of_lt (by omega), qbinom_of_lt h, qbinom_of_lt (by omega)]; ring

lemma φ_qbin : ∀ M j, φ (Paper.qbin M j) = qbinom M j
  | _, 0 => by simp [Paper.qbin, qbinom_zero_right]
  | 0, j + 1 => by simp [Paper.qbin, qbinom_of_lt (Nat.succ_pos j)]
  | M + 1, j + 1 => by
    rw [Paper.qbin, map_add, map_mul, map_pow, φ_X, φ_qbin M j, φ_qbin M (j + 1), qbinom_pascal]

lemma qint_mul (n : ℕ) : qint n * (1 - q) = 1 - q ^ n := by
  have := geom_sum_mul q n
  simp only [qint]
  linear_combination -this

lemma φ_qB (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : φ (Paper.qB n k) = B n k := by
  have hn : qint n ≠ 0 := by
    intro h; have := qint_mul n; rw [h, zero_mul] at this
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    exact one_sub_q_pow_ne_zero c (by rw [add_comm]; exact this.symm)
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp [Paper.qB, B, φ_qbin, qbinom_zero_right, div_self hn]
  · simp only [Paper.qB, if_pos hlt, map_sub, map_mul, map_pow, φ_X, φ_qbin, B]
    obtain ⟨a, ha⟩ : ∃ a, n - k = a + 1 := ⟨n - k - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel]
    have hn' : n = a + 1 + k := by omega
    subst hn'
    simp only [qbinom, if_pos (show a + 1 ≤ 2 * (a + 1 + k) - 1 by omega),
      if_pos (show a ≤ 2 * (a + 1 + k) - 1 by omega), if_pos (show a + 1 ≤ 2 * (a + 1 + k) by omega)]
    rw [show 2 * (a + 1 + k) - 1 - (a + 1) = 2 * k + a by omega,
      show 2 * (a + 1 + k) - 1 - a = 2 * k + a + 1 by omega,
      show 2 * (a + 1 + k) - (a + 1) = 2 * k + a + 1 by omega,
      show 2 * (a + 1 + k) = (2 * (a + 1 + k) - 1) + 1 by omega,
      qPoch_succ (2 * (a + 1 + k) - 1), qPoch_succ a, qPoch_succ (2 * k + a),
      show 2 * (a + 1 + k) - 1 + 1 = 2 * (a + 1 + k) by omega]
    have hq1 : (1 : RatFunc ℚ) - q ≠ 0 := by simpa using one_sub_q_pow_ne_zero 0
    have hkq : qint k = (1 - q ^ k) / (1 - q) := by rw [eq_div_iff hq1, qint_mul]
    have hnq : qint (a + 1 + k) = (1 - q ^ (a + 1 + k)) / (1 - q) := by rw [eq_div_iff hq1, qint_mul]
    have hP1 := qPoch_ne_zero a
    have hP2 := qPoch_ne_zero (2 * k + a)
    have hP3 := one_sub_q_pow_ne_zero a
    have hP4 := one_sub_q_pow_ne_zero (2 * k + a)
    have hP5 : (1 : RatFunc ℚ) - q ^ (a + 1 + k) ≠ 0 := by
      have := one_sub_q_pow_ne_zero (a + k); rwa [show a + k + 1 = a + 1 + k by omega] at this
    have hP6 := qPoch_ne_zero (2 * (a + 1 + k) - 1)
    rw [hkq, hnq]
    field_simp
    ring

lemma qbinom_ne_zero {n k : ℕ} (h : k ≤ n) : qbinom n k ≠ 0 := by
  rw [qbinom, if_pos h]
  exact div_ne_zero (qPoch_ne_zero n) (mul_ne_zero (qPoch_ne_zero k) (qPoch_ne_zero _))

/-- Theorem 10 of the paper from the Guo–Wang debt (`j = 0`, `r = m`, `s = p`). -/
theorem theorem_10 : guoWang_theorem_1_3 → Paper.Theorem_10 := by
  intro GW n m p hn hp hodd
  obtain ⟨N, P, hP⟩ := GW n m p 0 hn hp (by omega) (Nat.zero_le _)
  set e := (m + p + 1) / 2 with he
  set Sp : ℤ[X] := ∑ k ∈ Icc 1 n, (1 + X ^ k) * Paper.qint k ^ m * Paper.qB n k ^ p * X ^ (e * (n - k)) with hSp
  have hφP : φ P = q ^ N * expr n m p 0 := by rw [hP]; rfl
  have hbin : qbinom (2 * n) n ≠ 0 := qbinom_ne_zero (by omega)
  have hφS : φ Sp = q ^ (e * n) * ∑ k ∈ Icc 1 n, (1 + q ^ k) * qint k ^ m * B n k ^ p *
      q ^ (((0 * k ^ 2 : ℕ) : ℤ) - ((e * k : ℕ) : ℤ)) := by
    rw [hSp, map_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    simp only [map_mul, map_add, map_one, map_pow, φ_X, φ_qint, φ_qB n k hk.1 hk.2]
    have : q ^ (e * (n - k)) = q ^ (e * n) * q ^ (((0 * k ^ 2 : ℕ) : ℤ) - ((e * k : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ q_ne_zero]
      congr 1
      push_cast
      rw [Nat.cast_sub hk.2]; ring
    rw [this]; ring
  have key : Sp * X ^ N = P * Paper.qbin (2 * n) n * X ^ (e * n) := by
    apply φ_injective
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, φ_X, φ_qbin, hφP, hφS]
    simp only [expr, he]
    field_simp
  refine ⟨Polynomial.toLaurent P * LaurentPolynomial.T (-(N : ℤ)), ?_⟩
  have hL := congrArg Polynomial.toLaurent key
  simp only [map_mul, Polynomial.toLaurent_X_pow] at hL
  have hSL : Polynomial.toLaurent Sp * LaurentPolynomial.T (-((e * n : ℕ) : ℤ)) =
      ∑ k ∈ Icc 1 n, Polynomial.toLaurent ((1 + X ^ k) * Paper.qint k ^ m * Paper.qB n k ^ p) *
        LaurentPolynomial.T (-(((m + p + 1) / 2 * k : ℕ) : ℤ)) := by
    rw [hSp, map_sum, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    rw [map_mul, Polynomial.toLaurent_X_pow, mul_assoc, ← LaurentPolynomial.T_add, ← he]
    congr 2
    push_cast [Nat.cast_sub hk.2]; ring
  rw [← hSL]
  have e1 : Polynomial.toLaurent Sp = Polynomial.toLaurent Sp * LaurentPolynomial.T (N : ℤ) *
      LaurentPolynomial.T (-(N : ℤ)) := by
    rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  rw [e1, hL]
  rw [mul_comm (Polynomial.toLaurent P) _, mul_assoc, mul_assoc, mul_assoc, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add]
  have e2 : ((e * n : ℕ) : ℤ) + (-(N : ℤ) + -((e * n : ℕ) : ℤ)) = -(N : ℤ) := by ring
  rw [e2]; ring

end LeanProofs.OCP.CatalanTriangleParity.Thm10
