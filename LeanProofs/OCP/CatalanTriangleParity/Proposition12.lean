import LeanProofs.OCP.CatalanTriangleParity.Proposition9


namespace LeanProofs.OCP.CatalanTriangleParity.Prop12
open Polynomial Finset LeanProofs.OCP.CatalanTriangleParity

/-- The value of `[M, j]` at `q = -1` predicted by Lemma 11. -/
def l11 (M j : ℕ) : ℤ := if M % 2 = 0 ∧ j % 2 = 1 then 0 else ((M / 2).choose (j / 2) : ℤ)

lemma qbin_eval_neg_one : ∀ M j, (Paper.qbin M j).eval (-1) = l11 M j
  | _, 0 => by simp [Paper.qbin, l11]
  | 0, j + 1 => by
    simp only [Paper.qbin, eval_zero, l11]
    split_ifs with h
    · rfl
    · have h2 : (j + 1) % 2 = 0 := by simp at h; omega
      rw [Nat.zero_div, Nat.choose_eq_zero_of_lt (by omega)]; simp
  | M + 1, j + 1 => by
    rw [Paper.qbin, eval_add, eval_mul, eval_pow, eval_X, qbin_eval_neg_one M j,
      qbin_eval_neg_one M (j + 1)]
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' M <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' j <;>
      simp only [l11, show (2 * a) % 2 = 0 by omega, show (2 * b) % 2 = 0 by omega,
        show (2 * b + 1) % 2 = 1 by omega, show (2 * a + 1) % 2 = 1 by omega,
        show (2 * b + 1 + 1) % 2 = 0 by omega, show (2 * a + 1 + 1) % 2 = 0 by omega,
        show (2 * a + 1) / 2 = a by omega, show (2 * b + 1) / 2 = b by omega,
        show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega,
        show (2 * a + 1 + 1) / 2 = a + 1 by omega, show (2 * b + 1 + 1) / 2 = b + 1 by omega,
        show (2 * b + 1 + 1) = 2 * (b + 1) by omega, show (2 * b + 1) = 2 * b + 1 by omega] <;>
      simp [pow_succ, pow_mul, Nat.choose_succ_succ]

/-- Lemma 11 of the paper. -/
theorem lemma_11 : Paper.Lemma_11 := fun M j _ => qbin_eval_neg_one M j

/-- Evaluation of a Laurent polynomial at a unit `u` of `ℤ`. -/
noncomputable abbrev ev (u : ℤˣ) : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) u

lemma laurent_parity (P : LaurentPolynomial ℤ) : ev 1 P ≡ ev (-1) P [ZMOD 2] := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow P
  have h1 := congrArg (ev 1) hf
  have h2 := congrArg (ev (-1)) hf
  simp only [ev, map_mul, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T_n,
    Polynomial.eval₂_id, Units.val_neg, Units.val_one, one_pow, mul_one] at h1 h2
  have hd := Polynomial.sub_dvd_eval_sub (1 : ℤ) (-1) f
  rw [h1, h2, show (1 : ℤ) - -1 = 2 by norm_num] at hd
  rw [Int.modEq_iff_dvd]
  rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] at hd
  · rw [mul_one] at hd
    exact dvd_neg.mpr hd |>.trans (by rw [neg_sub])
  · obtain ⟨c, hc⟩ := hd
    exact ⟨c - ev 1 P, by simp only [ev] at *; linarith⟩

/-- `(-1)^(-(2j)) = 1` in `ℤˣ`. -/
lemma val_neg_one_zpow_even (j : ℕ) : (((-1 : ℤˣ) ^ (-((2 * j : ℕ) : ℤ)) : ℤˣ) : ℤ) = 1 := by
  rw [zpow_neg, zpow_natCast, pow_mul]; simp

lemma qint_eval_neg_one_even (k : ℕ) : (Paper.qint (2 * k)).eval (-1) = 0 := by
  induction k with
  | zero => simp [Paper.qint]
  | succ k ih =>
    simp only [Paper.qint, eval_finsetSum, eval_pow, eval_X] at ih ⊢
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, pow_succ, pow_mul]
    norm_num

lemma qB_eval_neg_one (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Paper.qB (2 * n) (2 * k)).eval (-1) = (catB n k : ℤ) := by
  rw [← Prop9.qB_eval_one n k hk hkn]
  have hM : 2 * (2 * n) - 1 = 2 * (2 * n - 1) + 1 := by omega
  simp only [Paper.qB, hM, show 2 * n - 2 * k = 2 * (n - k) by omega, eval_sub, qbin_eval_neg_one,
    Prop9.qbin_eval_one, show (2 * k < 2 * n) ↔ (k < n) by omega]
  split_ifs with h
  · simp only [eval_mul, eval_pow, eval_X, qbin_eval_neg_one, Prop9.qbin_eval_one, pow_mul, one_pow]
    rw [show 2 * (n - k) - 1 = 2 * (n - k - 1) + 1 by omega]
    simp [l11, show (2 * (2 * n - 1) + 1) / 2 = 2 * n - 1 by omega, show (2 * (n - k - 1) + 1) / 2 = n - k - 1 by omega,
      show (2 * (2 * n - 1) + 1) % 2 = 1 by omega]
  · simp [l11, show (2 * (2 * n - 1) + 1) / 2 = 2 * n - 1 by omega, show (2 * (2 * n - 1) + 1) % 2 = 1 by omega]

/-- Theorem 10 evaluated at `q = 1`: `P(1) C(2n,n) = 2 S_{m,p}(n)`. -/
lemma eval_one (m p n : ℕ) (P : LaurentPolynomial ℤ) (hn : 1 ≤ n)
    (hP : P * Polynomial.toLaurent (Paper.qbin (2 * n) n) =
      ∑ k ∈ Icc 1 n, Polynomial.toLaurent ((1 + X ^ k) * Paper.qint k ^ m * Paper.qB n k ^ p) *
        LaurentPolynomial.T (-(((m + p + 1) / 2 * k : ℕ) : ℤ))) :
    ev 1 P * Paper.D n = 2 * Paper.S m p n := by
  have hE := congrArg (ev 1) hP
  simp only [ev, map_mul, map_sum, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T, one_zpow,
    Units.val_one, mul_one, Polynomial.eval₂_id, Prop9.qbin_eval_one] at hE
  rw [Paper.D, hE, Paper.S, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X, one_pow, Prop9.qint_eval_one,
    Prop9.qB_eval_one n k hk.1 hk.2]
  rw [show (Paper.B n k : ℤ) = catB n k from rfl]
  simp
  ring

lemma sum_Icc_double (N : ℕ) (g : ℕ → ℤ) (hg : ∀ k, g (2 * k + 1) = 0) :
    ∑ k ∈ Icc 1 (2 * N), g k = ∑ k ∈ Icc 1 N, g (2 * k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), ih, hg, add_zero, show 2 * N + 1 + 1 = 2 * (N + 1) by ring]

/-- Theorem 10 evaluated at `q = -1`, for `n = 2n'`. -/
lemma eval_neg_one (m p n' : ℕ) (P : LaurentPolynomial ℤ) (hn : 1 ≤ n')
    (hP : P * Polynomial.toLaurent (Paper.qbin (2 * (2 * n')) (2 * n')) =
      ∑ k ∈ Icc 1 (2 * n'), Polynomial.toLaurent ((1 + X ^ k) * Paper.qint k ^ m * Paper.qB (2 * n') k ^ p) *
        LaurentPolynomial.T (-(((m + p + 1) / 2 * k : ℕ) : ℤ))) :
    ev (-1) P * Paper.D n' = ∑ k ∈ Icc 1 n', 2 * (0 : ℤ) ^ m * (catB n' k : ℤ) ^ p := by
  have hE := congrArg (ev (-1)) hP
  simp only [ev, map_mul, map_sum, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
    Units.val_neg, Units.val_one, LaurentPolynomial.eval₂_T] at hE
  have hB : Polynomial.eval (-1) (Paper.qbin (2 * (2 * n')) (2 * n')) = Paper.D n' := by
    rw [qbin_eval_neg_one]
    simp [l11, Paper.D, show 2 * (2 * n') / 2 = 2 * n' by omega, show 2 * n' / 2 = n' by omega]
  rw [hB] at hE
  rw [hE, sum_Icc_double]
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X, qint_eval_neg_one_even,
      qB_eval_neg_one n' k hk.1 hk.2]
    rw [show (m + p + 1) / 2 * (2 * k) = 2 * ((m + p + 1) / 2 * k) by ring, val_neg_one_zpow_even, pow_mul]
    simp
  · intro k
    simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X]
    rw [pow_succ, pow_mul]
    simp

/-- Proposition 12 from Theorem 10. -/
theorem proposition_12_of_theorem_10 (h10 : Paper.Theorem_10) : Paper.Proposition_12 := by
  intro m p n' hp hn' hmp
  obtain ⟨P, hP⟩ := h10 (2 * n') m p (by omega) hp hmp
  have h1 := eval_one m p (2 * n') P (by omega) hP
  have h2 := eval_neg_one m p n' P hn' hP
  have hD : Paper.D (2 * n') ≠ 0 := by
    unfold Paper.D; exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hD' : Paper.D n' ≠ 0 := by
    unfold Paper.D; exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hQ : Paper.Q m p (2 * n') = ev 1 P := by
    unfold Paper.Q; rw [← h1, Int.mul_ediv_cancel _ hD]
  have hpar := laurent_parity P
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have : ev (-1) P = 0 := by
      rw [zero_pow (by omega)] at h2
      simp only [mul_zero, zero_mul, sum_const_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_right hD'
    rw [this] at hpar
    rw [hQ, Int.even_iff]
    exact hpar
  · subst hm
    have hS : 2 * Paper.S 0 p n' = ev (-1) P * Paper.D n' := by
      rw [h2, Paper.S, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [pow_zero, one_mul, mul_one]
      rfl
    have hQ' : Paper.Q 0 p n' = ev (-1) P := by
      unfold Paper.Q; rw [hS, Int.mul_ediv_cancel _ hD']
    rw [hQ, hQ']
    exact hpar

/-- Proposition 12, conditional on the Guo–Wang debt. -/
theorem proposition_12 : LeanProofs.Debts.GuoWangQCatalan.guoWang_theorem_1_3 → Paper.Proposition_12 :=
  fun h => proposition_12_of_theorem_10 (Thm10.theorem_10 h)

theorem lemma_11_nonvacuous : ∃ M j : ℕ, j ≤ M := ⟨0, 0, le_rfl⟩

end LeanProofs.OCP.CatalanTriangleParity.Prop12
