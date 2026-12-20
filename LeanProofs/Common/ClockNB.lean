import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Basic

/-!
# The constant `B_d = (d/(d+1))^{d+1}` and the negative binomial bound

Shared by the clock papers of graph-hunt-2 (`one-tick`, `small-state-words`, `one-tick-range`,
`multiletter-words`). Proved here:

* `clockBd_mono`: `B_s ≤ B_t` for `s ≤ t`;
* `negBinom_le_clockBd`: `C(s+k-1, k) p^s (1-p)^k ≤ B_s` for `s ≥ 1`, `k ≥ 1`, `0 ≤ p ≤ 1`
  (the maximum of a negative binomial probability at a positive count, `graph-hunt-2/one-tick`, proof of
  Lemma 2).
-/

namespace LeanProofs

open Real

/-- `B_d = (d/(d+1))^{d+1}`. -/
noncomputable def clockBd (d : ℕ) : ℝ := ((d : ℝ) / (d + 1)) ^ (d + 1)

lemma clockBd_nonneg (d : ℕ) : 0 ≤ clockBd d := by unfold clockBd; positivity

/-- AM-GM in the form `a^m b^n (m+n)^{m+n} ≤ m^m n^n (a+b)^{m+n}`, for `a, b ≥ 0` and `m, n ≥ 1`. -/
lemma amgm_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    a ^ m * b ^ n * ((m : ℝ) + n) ^ (m + n) ≤ (m : ℝ) ^ m * (n : ℝ) ^ n * (a + b) ^ (m + n) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := m / ((m : ℝ) + n)) (w₂ := n / ((m : ℝ) + n))
    (p₁ := a * ((m : ℝ) + n) / m) (p₂ := b * ((m : ℝ) + n) / n) (by positivity) (by positivity) (by positivity) (by positivity)
    (by field_simp)
  have hr : (m : ℝ) / ((m : ℝ) + n) * (a * ((m : ℝ) + n) / m) + n / ((m : ℝ) + n) * (b * ((m : ℝ) + n) / n) = a + b := by field_simp
  rw [hr] at key
  have h0 : 0 ≤ (a * ((m : ℝ) + n) / m) ^ (m / ((m : ℝ) + n)) * (b * ((m : ℝ) + n) / n) ^ (n / ((m : ℝ) + n)) := by positivity
  have key2 := pow_le_pow_left₀ h0 key (m + n)
  rw [mul_pow, ← Real.rpow_natCast ((a * ((m : ℝ) + n) / m) ^ (m / ((m : ℝ) + n))), ← Real.rpow_natCast ((b * ((m : ℝ) + n) / n) ^ (n / ((m : ℝ) + n))),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at key2
  have e1 : (m : ℝ) / ((m : ℝ) + n) * ((m + n : ℕ) : ℝ) = m := by push_cast; field_simp
  have e2 : (n : ℝ) / ((m : ℝ) + n) * ((m + n : ℕ) : ℝ) = n := by push_cast; field_simp
  rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, mul_pow, mul_pow] at key2
  have hNpow : ((m : ℝ) + n) ^ (m + n) = ((m : ℝ) + n) ^ m * ((m : ℝ) + n) ^ n := pow_add _ _ _
  rw [hNpow]
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)] at key2
  nlinarith [key2]

/-- `C(s+k-1,k) p^s (1-p)^k ≤ C(s+k-1,k) s^s k^k / (s+k)^{s+k}`. -/
lemma negBinom_le_peak (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ s * (1 - p) ^ k ≤ (s : ℝ) ^ s * (k : ℝ) ^ k / ((s : ℝ) + k) ^ (s + k) := by
  rw [le_div_iff₀ (by positivity)]
  have := amgm_pow p (1 - p) hp0 (by linarith) s k hs hk
  simpa using this

/-- `(1 + 1/k)^k ≤ (1 + 1/m)^(m+1)` for `k, m ≥ 1` (both sides compared with `e`). -/
lemma one_add_inv_pow_le (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (((k : ℝ) + 1) / k) ^ k ≤ (((m : ℝ) + 1) / m) ^ (m + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (((k : ℝ) + 1) / k) ^ k ≤ Real.exp 1 := by
    have : ((k : ℝ) + 1) / k ≤ Real.exp (1 / k) := by
      have := Real.add_one_le_exp (1 / (k : ℝ))
      calc ((k : ℝ) + 1) / k = 1 / k + 1 := by rw [add_div, div_self (ne_of_gt hk0)]; ring
        _ ≤ _ := this
    calc (((k : ℝ) + 1) / k) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          exact pow_le_pow_left₀ (by positivity) this k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : Real.exp 1 ≤ (((m : ℝ) + 1) / m) ^ (m + 1) := by
    have hle : (m : ℝ) / (m + 1) ≤ Real.exp (-(1 / ((m : ℝ) + 1))) := by
      have := Real.add_one_le_exp (-(1 / ((m : ℝ) + 1)))
      calc (m : ℝ) / (m + 1) = -(1 / ((m : ℝ) + 1)) + 1 := by field_simp; ring
        _ ≤ _ := this
    have hp : ((m : ℝ) / (m + 1)) ^ (m + 1) ≤ Real.exp (-1) := by
      calc ((m : ℝ) / (m + 1)) ^ (m + 1) ≤ (Real.exp (-(1 / ((m : ℝ) + 1)))) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) hle _
        _ = Real.exp (-1) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    have hinv : (((m : ℝ) + 1) / m) ^ (m + 1) = (((m : ℝ) / (m + 1)) ^ (m + 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    have hpos : 0 < ((m : ℝ) / (m + 1)) ^ (m + 1) := by positivity
    rw [hinv, Real.exp_neg] at *
    rw [← inv_le_inv₀ (by positivity) (by positivity), inv_inv]
    exact hp
  exact h1.trans h2

/-- The peak value `b_{s,k} = C(s+k-1,k) s^s k^k/(s+k)^{s+k}` decreases in `k ≥ 1`, so it is at most
`b_{s,1} = B_s`. -/
lemma peak_le_clockBd (s : ℕ) (hs : 1 ≤ s) : ∀ k : ℕ, 1 ≤ k →
    ((s + k - 1).choose k : ℝ) * ((s : ℝ) ^ s * (k : ℝ) ^ k / ((s : ℝ) + k) ^ (s + k)) ≤ clockBd s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hc : (s + 1 - 1).choose 1 = s := by simp
    rw [hc, clockBd]
    simp only [Nat.cast_one, one_pow, mul_one]
    rw [div_pow, pow_succ (s : ℝ) s]
    apply le_of_eq
    field_simp
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    -- C(s+k, k+1) (k+1) = C(s+k-1, k) (s+k)
    have hch : ((s + (k + 1) - 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((s + k - 1).choose k : ℝ) * ((s : ℝ) + k) := by
      have e : s + (k + 1) - 1 = (s + k - 1) + 1 := by omega
      rw [e]
      have := Nat.add_one_mul_choose_eq (s + k - 1) k
      have h2 : ((s + k - 1 + 1 : ℕ) : ℝ) = (s : ℝ) + k := by
        rw [show s + k - 1 + 1 = s + k by omega]; push_cast; ring
      have h3 : (((s + k - 1 + 1) * (s + k - 1).choose k : ℕ) : ℝ) =
          (((s + k - 1 + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) := by
        rw [this]
      push_cast at h3
      rw [show ((s + k - 1 : ℕ) : ℝ) + 1 = (s : ℝ) + k by
        rw [show ((s + k - 1 : ℕ) : ℝ) = (s : ℝ) + k - 1 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]; ring] at h3
      linarith
    have hineq := one_add_inv_pow_le k (s + k) hk (by omega)
    push_cast at hineq ⊢
    set c := ((s + k - 1).choose k : ℝ)
    have hc0 : 0 ≤ c := by positivity
    have hC : ((s + (k + 1) - 1).choose (k + 1) : ℝ) = c * ((s : ℝ) + k) / ((k : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]; exact hch
    rw [hC]
    have hsk : (0 : ℝ) < (s : ℝ) + k := by positivity
    have hA : (((k : ℝ) + 1) / k) ^ k = ((k : ℝ) + 1) ^ k / (k : ℝ) ^ k := div_pow _ _ _
    have hB : (((s : ℝ) + k + 1) / ((s : ℝ) + k)) ^ (s + k + 1) =
        ((s : ℝ) + k + 1) ^ (s + k + 1) / ((s : ℝ) + k) ^ (s + k + 1) := div_pow _ _ _
    rw [hA, hB, div_le_div_iff₀ (by positivity) (by positivity)] at hineq
    have hL : c * ((s : ℝ) + k) / ((k : ℝ) + 1) *
        ((s : ℝ) ^ s * ((k : ℝ) + 1) ^ (k + 1) / ((s : ℝ) + (k + 1)) ^ (s + (k + 1))) =
        c * (s : ℝ) ^ s * (((s : ℝ) + k) * ((k : ℝ) + 1) ^ k / ((s : ℝ) + k + 1) ^ (s + k + 1)) := by
      rw [show s + (k + 1) = s + k + 1 by omega, show (s : ℝ) + (k + 1) = (s : ℝ) + k + 1 by ring,
        pow_succ ((k : ℝ) + 1) k]
      field_simp
    have hR : c * ((s : ℝ) ^ s * (k : ℝ) ^ k / ((s : ℝ) + k) ^ (s + k)) =
        c * (s : ℝ) ^ s * ((k : ℝ) ^ k / ((s : ℝ) + k) ^ (s + k)) := by ring
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_succ ((s : ℝ) + k) (s + k)] at hineq
    nlinarith [hineq]

/-- **Negative binomial bound.** For `s ≥ 1`, `k ≥ 1` and `0 ≤ p ≤ 1`,
`C(s+k-1,k) p^s (1-p)^k ≤ B_s`. -/
theorem negBinom_le_clockBd (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((s + k - 1).choose k : ℝ) * (p ^ s * (1 - p) ^ k) ≤ clockBd s := by
  refine le_trans ?_ (peak_le_clockBd s hs k hk)
  exact mul_le_mul_of_nonneg_left (negBinom_le_peak s k hs hk p hp0 hp1) (by positivity)

/-- `B_n ≤ B_{n+1}`. -/
lemma clockBd_le_succ (n : ℕ) : clockBd n ≤ clockBd (n + 1) := by
  unfold clockBd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := ((n : ℝ) + 1) / ((n : ℝ) + 2))
    (w₂ := 1 / ((n : ℝ) + 2))
    (p₁ := (n : ℝ) / (n + 1)) (p₂ := 1) (by positivity) (by positivity) (by positivity) (by norm_num)
    (by field_simp; ring)
  rw [Real.one_rpow, mul_one] at key
  have hr : ((n : ℝ) + 1) / ((n : ℝ) + 2) * ((n : ℝ) / (n + 1)) + 1 / ((n : ℝ) + 2) * 1 = ((n : ℝ) + 1) / (n + 1 + 1) := by
    field_simp; ring
  rw [hr] at key
  have key2 := pow_le_pow_left₀ (by positivity) key (n + 2)
  rw [← Real.rpow_natCast (((n : ℝ) / (n + 1)) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2))),
    ← Real.rpow_mul (by positivity)] at key2
  have e : ((n : ℝ) + 1) / ((n : ℝ) + 2) * ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [e, Real.rpow_natCast] at key2
  simpa [show n + 1 + 1 = n + 2 by omega] using key2

/-- `B_s` is monotone in `s`. -/
lemma clockBd_mono {s t : ℕ} (h : s ≤ t) : clockBd s ≤ clockBd t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (clockBd_le_succ t)

end LeanProofs
