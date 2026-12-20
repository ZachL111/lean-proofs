import LeanProofs.OCP.CatalanTriangleParity.Theorem10
import LeanProofs.OCP.CatalanTriangleParity.Main


namespace LeanProofs.OCP.CatalanTriangleParity.Prop9
open Polynomial Finset LeanProofs.OCP.CatalanTriangleParity

lemma qbin_eval_one : ∀ M j, (Paper.qbin M j).eval 1 = (M.choose j : ℤ)
  | _, 0 => by simp [Paper.qbin]
  | 0, j + 1 => by simp [Paper.qbin]
  | M + 1, j + 1 => by
    rw [Paper.qbin, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul, qbin_eval_one M j,
      qbin_eval_one M (j + 1), Nat.choose_succ_succ]; push_cast; ring

lemma qint_eval_one (k : ℕ) : (Paper.qint k).eval 1 = k := by
  simp [Paper.qint, eval_finsetSum]

lemma qB_eval_one (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : (Paper.qB n k).eval 1 = (catB n k : ℤ) := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcat : (n : ℤ) * catB n k = k * ((2 * n).choose (n - k) : ℕ) := by exact_mod_cast n_mul_catB n k hkn
  apply mul_left_cancel₀ hn
  rw [hcat]
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp [Paper.qB, qbin_eval_one]
  · simp only [Paper.qB, if_pos hlt, eval_sub, eval_mul, eval_pow, eval_X, one_pow, one_mul, qbin_eval_one]
    obtain ⟨a, ha⟩ : ∃ a, n - k = a + 1 := ⟨n - k - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel]
    conv_rhs => rw [show 2 * n = (2 * n - 1) + 1 by omega]
    rw [Nat.choose_succ_succ]
    have hrel := Nat.choose_succ_right_eq (2 * n - 1) a
    have h2 : (((2 * n - 1).choose (a + 1) : ℕ) : ℤ) * (a + 1) = ((2 * n - 1).choose a : ℕ) * ((2 * n - 1 - a : ℕ) : ℤ) := by
      exact_mod_cast hrel
    rw [show ((2 * n - 1 - a : ℕ) : ℤ) = n + k by omega] at h2
    have : (a : ℤ) + 1 = n - k := by omega
    rw [this] at h2
    push_cast
    linear_combination h2

/-- Integrality at `q = 1`: `C(2n-1, n)` divides `Σ_k k^m B_{n,k}^p` (from Theorem 10). -/
lemma integrality (h10 : Paper.Theorem_10) (m p n : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (hmp : (m + p) % 2 = 1) :
    ∃ Q : ℤ, catSum m p n = H n * Q := by
  obtain ⟨P, hP⟩ := h10 n m p hn hp hmp
  have hE := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hP
  simp only [map_mul, map_sum, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T, one_zpow,
    Units.val_one, mul_one] at hE
  refine ⟨LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) P, ?_⟩
  have hD : (2 : ℤ) * H n = ((2 * n).choose n : ℕ) := by rw [← D_eq n hn]; rfl
  have hS : ∑ k ∈ Icc 1 n, Polynomial.eval₂ (RingHom.id ℤ) (1 : ℤ)
      ((1 + X ^ k) * Paper.qint k ^ m * Paper.qB n k ^ p) = 2 * catSum m p n := by
    rw [catSum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    change Polynomial.eval 1 _ = _
    simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X, one_pow, qint_eval_one, qB_eval_one n k hk.1 hk.2]
    ring
  have hB : Polynomial.eval₂ (RingHom.id ℤ) (1 : ℤ) (Paper.qbin (2 * n) n) = ((2 * n).choose n : ℕ) :=
    qbin_eval_one _ _
  simp only [← Polynomial.eval₂_mul] at hE
  rw [hS, hB, ← hD] at hE
  linarith

/-- Proposition 9 from Theorem 10 (hence from the Guo–Wang debt). -/
theorem proposition_9_of_theorem_10 (h10 : Paper.Theorem_10) : Paper.Proposition_9 := by
  intro m p n R hn hmpR hp
  have hn1 : 1 ≤ n := by omega
  have hmp : (m + p) % 2 = 1 := by omega
  obtain ⟨Q0, hQ0⟩ := integrality h10 m p n hn1 (by omega) hmp
  have hH := H_ne_zero n hn1
  have hQ : Paper.Q m p n = Q0 := by
    unfold Paper.Q
    rw [S_eq, hQ0, D_eq' , D_eq n hn1, show 2 * (H n * Q0) = (2 * H n) * Q0 by ring,
      Int.mul_ediv_cancel_left _ (mul_ne_zero two_ne_zero hH)]
  have hR : (m + p - 1) / 2 = R := by omega
  have hchain := chain_catalan m p n hp hmp
  rw [hQ0, show (((2 * n).choose n : ℕ) : ℤ) = D n from rfl, D_eq n hn1, hR] at hchain
  have e : (n : ℤ) ^ p * Q0 = Gch R n (p - 2) n := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hH)
    linear_combination hchain
  have hodd : Odd ((n : ℤ) ^ p) := Odd.pow (by rw [Int.odd_iff]; omega)
  have hpar := odd_quotient m p n hn hp hmp Q0 hQ0
  rw [hR] at hpar
  rw [hQ, G_eq]
  refine ⟨e, ?_, fun hp1 => ?_, fun hp0 => ?_⟩
  · obtain ⟨c, hc⟩ := hodd
    rw [← e, hc]
    exact (Int.ModEq.refl Q0).trans (by
      show Q0 % 2 = ((2 * c + 1) * Q0) % 2
      rw [show (2 * c + 1) * Q0 = Q0 + 2 * (c * Q0) by ring, Int.add_mul_emod_self_left])
  · rw [hpar]; exact odd_Gch_odd R n (p - 2) hn (by omega)
  · rw [hpar]; exact odd_Gch_even R n (p - 2) hn (by omega)

/-- Proposition 9, conditional on the Guo–Wang debt. -/
theorem proposition_9 : LeanProofs.Debts.GuoWangQCatalan.guoWang_theorem_1_3 → Paper.Proposition_9 :=
  fun h => proposition_9_of_theorem_10 (Thm10.theorem_10 h)

end LeanProofs.OCP.CatalanTriangleParity.Prop9
