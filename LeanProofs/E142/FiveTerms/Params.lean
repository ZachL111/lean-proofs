import LeanProofs.E142.FiveTerms.Asymp

/-!
# five-terms, proof of Theorem 1: the parameters `d`, `q`, `M`

For `T ≥ 400`, `1/2 < a < 1`, `L = T³/(8a)`, `d = ⌈T/a⌉`, `x = 2^{L/d}` and `q` the largest odd integer at
most `x` (that is, `2 ⌊(⌊x⌋ - 1)/2⌋ + 1`), `params` collects every property of the parameters used in the
proof of Theorem 1 (see `Asymp.lean`).
-/

namespace LeanProofs.E142.FiveTerms

theorem params {a T L x : ℝ} {d q : ℕ} (ha1 : 1 / 2 < a) (ha2 : a < 1) (hT : 400 ≤ T)
    (hL : L = T ^ 3 / (8 * a)) (hd : d = ⌈T / a⌉₊) (hx : x = (2 : ℝ) ^ (L / d))
    (hq : q = 2 * ((⌊x⌋₊ - 1) / 2) + 1) :
    T ≤ d ∧ (d : ℝ) ≤ 4 * T ∧ a * d ≤ T + 1 ∧ d ^ 2 ≤ q ∧ Odd q ∧
      (q : ℝ) ^ d ≤ (2 : ℝ) ^ L ∧ (2 : ℝ) ^ L / 2 ≤ (q : ℝ) ^ d ∧
      T ^ 2 / 32 ≤ Real.logb 2 ((d * q ^ 2 + 1 : ℕ) : ℝ) ∧
      Real.logb 2 ((d * q ^ 2 + 1 : ℕ) : ℝ) ≤ (T / 2 + 1) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  have hTa0 : 0 ≤ T / a := by positivity
  have d1 : T / a ≤ d := hd ▸ Nat.le_ceil _
  have d2 : (d : ℝ) < T / a + 1 := hd ▸ Nat.ceil_lt_add_one hTa0
  have e1 : T / a < 2 * T := by rw [div_lt_iff₀ ha0]; nlinarith
  have e2 : T ≤ T / a := by rw [le_div_iff₀ ha0]; nlinarith
  have hd1 : T ≤ d := le_trans e2 d1
  have hd2 : (d : ℝ) ≤ 4 * T := by linarith
  have had : a * d ≤ T + 1 := by
    have : a * d < a * (T / a + 1) := mul_lt_mul_of_pos_left d2 ha0
    rw [mul_add, mul_div_cancel₀ _ ha0.ne'] at this; linarith
  have hdpos : (0 : ℝ) < d := by linarith
  -- L / d
  have Ld1 : L / d ≤ T ^ 2 / 8 := by
    calc L / d ≤ L / (T / a) := div_le_div_of_nonneg_left hL0.le (by positivity) d1
      _ = T ^ 2 / 8 := by rw [hL]; field_simp
  have Ld2 : T ^ 2 / 32 ≤ L / d := by
    calc T ^ 2 / 32 ≤ T ^ 2 / (32 * a) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
      _ = L / (4 * T) := by rw [hL]; field_simp; ring
      _ ≤ L / d := div_le_div_of_nonneg_left hL0.le hdpos hd2
  -- x
  have hT2 : (160000 : ℝ) ≤ T ^ 2 := by nlinarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxT : (2 : ℝ) ^ (T ^ 2 / 32) ≤ x := by
    rw [hx]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) Ld2
  have hx1 : (d : ℝ) ^ 2 + 2 ≤ x := by
    have h1 := sq_div_five_le_two_rpow (show 0 ≤ T ^ 2 / 32 by positivity)
    have h2 : (d : ℝ) ^ 2 ≤ (4 * T) ^ 2 := pow_le_pow_left₀ hdpos.le hd2 2
    have h3 : (4 * T) ^ 2 + 2 ≤ (T ^ 2 / 32) ^ 2 / 5 := by
      have : T ^ 2 * 160000 ≤ T ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left hT2 (by positivity)
      nlinarith
    linarith
  have hd4 : (4 : ℝ) ≤ d := by linarith
  have hx4d : 4 * (d : ℝ) ≤ x := by nlinarith
  -- q
  set n := ⌊x⌋₊ with hn
  have hn1 : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hn2 : x < n + 1 := Nat.lt_floor_add_one x
  have hn0 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hqn1 : q ≤ n := by omega
  have hqn2 : n ≤ q + 1 := by omega
  have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hqn1) hn1
  have hqx2 : x - 2 ≤ q := by
    have : (n : ℝ) ≤ q + 1 := by exact_mod_cast hqn2
    linarith
  have hqd : d ^ 2 ≤ q := by
    have : ((d ^ 2 : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this
  have hodd : Odd q := ⟨(n - 1) / 2, hq⟩
  have hq1 : (1 : ℝ) ≤ q := by
    have : 1 ≤ q := hodd.pos
    exact_mod_cast this
  -- q^d against N = 2^L
  have hxd : x ^ d = (2 : ℝ) ^ L := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hdpos.ne']
  have hqN1 : (q : ℝ) ^ d ≤ (2 : ℝ) ^ L := by
    rw [← hxd]; exact pow_le_pow_left₀ (by positivity) hqx d
  have hqN2 : (2 : ℝ) ^ L / 2 ≤ (q : ℝ) ^ d := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 / x) by
      rw [neg_le_neg_iff, div_le_iff₀ hx0]; linarith) d
    have h1 : (1 : ℝ) / 2 ≤ 1 + d * (-(2 / x)) := by
      have : (d : ℝ) * (2 / x) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hx0]; linarith
      linarith
    have h2 : x * (1 + -(2 / x)) ≤ q := by
      have : x * (1 + -(2 / x)) = x - 2 := by field_simp; ring
      linarith
    have h3 : 0 ≤ 1 + -(2 / x) := by
      have : 2 / x ≤ 1 := by rw [div_le_iff₀ hx0]; linarith
      linarith
    calc (2 : ℝ) ^ L / 2 = x ^ d * (1 / 2) := by rw [hxd]; ring
      _ ≤ x ^ d * (1 + -(2 / x)) ^ d := by gcongr; linarith
      _ = (x * (1 + -(2 / x))) ^ d := by rw [mul_pow]
      _ ≤ (q : ℝ) ^ d := pow_le_pow_left₀ (by positivity) h2 d
  -- B = lg M
  have hMcast : ((d * q ^ 2 + 1 : ℕ) : ℝ) = (d : ℝ) * (q : ℝ) ^ 2 + 1 := by push_cast; ring
  have hM0 : (0 : ℝ) < (d : ℝ) * (q : ℝ) ^ 2 + 1 := by positivity
  have hB1 : T ^ 2 / 32 ≤ Real.logb 2 ((d * q ^ 2 + 1 : ℕ) : ℝ) := by
    rw [hMcast, Real.le_logb_iff_rpow_le (by norm_num) hM0]
    have h1 : x ≤ (q : ℝ) ^ 2 := by nlinarith
    have h2 : (q : ℝ) ^ 2 ≤ (d : ℝ) * (q : ℝ) ^ 2 + 1 := by nlinarith
    linarith
  have hB2 : Real.logb 2 ((d * q ^ 2 + 1 : ℕ) : ℝ) ≤ (T / 2 + 1) ^ 2 := by
    rw [hMcast, Real.logb_le_iff_le_rpow (by norm_num) hM0]
    have h1 : (d : ℝ) * (q : ℝ) ^ 2 + 1 ≤ ((d : ℝ) + 1) * x ^ 2 := by
      have h5 : (q : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hqx 2
      have h6 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq1
      have h7 : (d : ℝ) * (q : ℝ) ^ 2 ≤ (d : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left h5 hdpos.le
      calc (d : ℝ) * (q : ℝ) ^ 2 + 1 ≤ (d : ℝ) * x ^ 2 + x ^ 2 := by linarith
        _ = ((d : ℝ) + 1) * x ^ 2 := by ring
    have h2 : (d : ℝ) + 1 ≤ (2 : ℝ) ^ (T + 1) := by
      have h5 := sq_div_five_le_two_rpow (show 0 ≤ T + 1 by linarith)
      have h6 : 4 * T + 1 ≤ (T + 1) ^ 2 / 5 := by
        have h7 := mul_le_mul_of_nonneg_left hT hT0.le
        have h8 : (T + 1) ^ 2 = T * T + 2 * T + 1 := by ring
        rw [h8]; linarith
      linarith
    have h3 : x ^ 2 = (2 : ℝ) ^ (2 * (L / d)) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    have h4 : (2 : ℝ) ^ (T + 1) * (2 : ℝ) ^ (2 * (L / d)) ≤ (2 : ℝ) ^ ((T / 2 + 1) ^ 2) := by
      rw [← Real.rpow_add (by norm_num)]
      have h8 : (T / 2 + 1) ^ 2 = T ^ 2 / 4 + T + 1 := by ring
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [h8]; linarith)
    calc (d : ℝ) * (q : ℝ) ^ 2 + 1 ≤ ((d : ℝ) + 1) * x ^ 2 := h1
      _ ≤ (2 : ℝ) ^ (T + 1) * (2 : ℝ) ^ (2 * (L / d)) := by
          rw [h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := h4
  exact ⟨hd1, hd2, had, hqd, hodd, hqN1, hqN2, hB1, hB2⟩

end LeanProofs.E142.FiveTerms
