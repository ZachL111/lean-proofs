import LeanProofs.Common.ClockNB

/-!
# Strict forms of the negative binomial bound (for the equality case of `graph-hunt-2/one-tick`)

* `negBinom_lt_clockBd`: `C(s+k-1,k) p^s (1-p)^k < B_s` for `s ≥ 1`, `k ≥ 2`, `0 ≤ p ≤ 1`;
* `negBinom_one_eq`: `s p^s (1-p) = B_s` with `0 ≤ p ≤ 1` forces `p = s/(s+1)`;
* `clockBd_lt_succ`, `clockBd_strictMono`: `B_s < B_t` for `s < t`.
-/

namespace LeanProofs

open Real

/-- The peak value `b_{s,k} = C(s+k-1,k) s^s k^k/(s+k)^{s+k}` of a negative binomial probability. -/
noncomputable def nbPeak (s k : ℕ) : ℝ :=
  ((s + k - 1).choose k : ℝ) * ((s : ℝ) ^ s * (k : ℝ) ^ k / ((s : ℝ) + k) ^ (s + k))

lemma nbPeak_one (s : ℕ) (hs : 1 ≤ s) : nbPeak s 1 = clockBd s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hc : (s + 1 - 1).choose 1 = s := by simp
  rw [nbPeak, hc, clockBd]
  simp only [Nat.cast_one, one_pow, mul_one]
  rw [div_pow, pow_succ (s : ℝ) s]
  field_simp

/-- `(1 + 1/k)^k < (1 + 1/m)^(m+1)` for `k, m ≥ 1`. -/
lemma one_add_inv_pow_lt (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (((k : ℝ) + 1) / k) ^ k < (((m : ℝ) + 1) / m) ^ (m + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (((k : ℝ) + 1) / k) ^ k < Real.exp 1 := by
    have : ((k : ℝ) + 1) / k < Real.exp (1 / k) := by
      have := Real.add_one_lt_exp (x := 1 / (k : ℝ)) (by positivity)
      calc ((k : ℝ) + 1) / k = 1 / k + 1 := by rw [add_div, div_self (ne_of_gt hk0)]; ring
        _ < _ := this
    calc (((k : ℝ) + 1) / k) ^ k < (Real.exp (1 / k)) ^ k :=
          pow_lt_pow_left₀ this (by positivity) (by omega)
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : Real.exp 1 ≤ (((m : ℝ) + 1) / m) ^ (m + 1) := by
    have h := one_add_inv_pow_le 1 m le_rfl hm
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
    clear h
    rw [hinv, Real.exp_neg] at *
    rw [← inv_le_inv₀ (by positivity) (by positivity), inv_inv]
    exact hp
  exact h1.trans_le h2

/-- `b_{s,k+1} < b_{s,k}` for `k ≥ 1`. -/
lemma nbPeak_succ_lt (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) : nbPeak s (k + 1) < nbPeak s k := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold nbPeak
  have hch : ((s + (k + 1) - 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      ((s + k - 1).choose k : ℝ) * ((s : ℝ) + k) := by
    have e : s + (k + 1) - 1 = (s + k - 1) + 1 := by omega
    rw [e]
    have := Nat.add_one_mul_choose_eq (s + k - 1) k
    have h3 : (((s + k - 1 + 1) * (s + k - 1).choose k : ℕ) : ℝ) =
        (((s + k - 1 + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) := by
      rw [this]
    push_cast at h3
    rw [show ((s + k - 1 : ℕ) : ℝ) + 1 = (s : ℝ) + k by
      rw [show ((s + k - 1 : ℕ) : ℝ) = (s : ℝ) + k - 1 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring]; ring] at h3
    linarith
  have hineq := one_add_inv_pow_lt k (s + k) hk (by omega)
  push_cast at hineq ⊢
  set c := ((s + k - 1).choose k : ℝ)
  have hc0 : 0 < c := by
    have : 0 < (s + k - 1).choose k := Nat.choose_pos (by omega)
    simp only [c]; exact_mod_cast this
  have hC : ((s + (k + 1) - 1).choose (k + 1) : ℝ) = c * ((s : ℝ) + k) / ((k : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]; exact hch
  rw [hC]
  have hsk : (0 : ℝ) < (s : ℝ) + k := by positivity
  have hA : (((k : ℝ) + 1) / k) ^ k = ((k : ℝ) + 1) ^ k / (k : ℝ) ^ k := div_pow _ _ _
  have hB : (((s : ℝ) + k + 1) / ((s : ℝ) + k)) ^ (s + k + 1) =
      ((s : ℝ) + k + 1) ^ (s + k + 1) / ((s : ℝ) + k) ^ (s + k + 1) := div_pow _ _ _
  rw [hA, hB, div_lt_div_iff₀ (by positivity) (by positivity)] at hineq
  have hL : c * ((s : ℝ) + k) / ((k : ℝ) + 1) *
      ((s : ℝ) ^ s * ((k : ℝ) + 1) ^ (k + 1) / ((s : ℝ) + (k + 1)) ^ (s + (k + 1))) =
      c * (s : ℝ) ^ s * (((s : ℝ) + k) * ((k : ℝ) + 1) ^ k / ((s : ℝ) + k + 1) ^ (s + k + 1)) := by
    rw [show s + (k + 1) = s + k + 1 by omega, show (s : ℝ) + (k + 1) = (s : ℝ) + k + 1 by ring,
      pow_succ ((k : ℝ) + 1) k]
    field_simp
  have hR : c * ((s : ℝ) ^ s * (k : ℝ) ^ k / ((s : ℝ) + k) ^ (s + k)) =
      c * (s : ℝ) ^ s * ((k : ℝ) ^ k / ((s : ℝ) + k) ^ (s + k)) := by ring
  rw [hL, hR]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ ((s : ℝ) + k) (s + k)] at hineq
  nlinarith [hineq]

lemma nbPeak_lt_clockBd (s : ℕ) (hs : 1 ≤ s) : ∀ k : ℕ, 2 ≤ k → nbPeak s k < clockBd s := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [← nbPeak_one s hs]; exact nbPeak_succ_lt s 1 hs le_rfl
  | succ k hk ih => exact (nbPeak_succ_lt s k hs (by omega)).trans ih

/-- **Strict negative binomial bound** at counts `k ≥ 2`. -/
theorem negBinom_lt_clockBd (s k : ℕ) (hs : 1 ≤ s) (hk : 2 ≤ k) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((s + k - 1).choose k : ℝ) * (p ^ s * (1 - p) ^ k) < clockBd s := by
  refine lt_of_le_of_lt ?_ (nbPeak_lt_clockBd s hs k hk)
  exact mul_le_mul_of_nonneg_left (negBinom_le_peak s k hs (by omega) p hp0 hp1) (by positivity)

/-- At the count `k = 1` the bound `s p^s (1-p) ≤ B_s` is attained only at `p = s/(s+1)`. -/
theorem negBinom_one_eq (s : ℕ) (hs : 1 ≤ s) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ((s + 1 - 1).choose 1 : ℝ) * (p ^ s * (1 - p) ^ 1) = clockBd s) : p = s / (s + 1) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hc : (s + 1 - 1).choose 1 = s := by simp
  rw [hc, pow_one] at h
  by_contra hne
  have hz : p ≠ s * (1 - p) := by
    intro he; apply hne; field_simp; linarith
  have key := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos (Finset.univ : Finset (Fin 2))
    ![(s : ℝ) / (s + 1), 1 / (s + 1)] ![p, s * (1 - p)]
    (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_two]; field_simp)
    (by intro i _; fin_cases i <;> simp [hp0] <;> nlinarith)).2
    ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by simpa using hz⟩
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at key
  have hr : (s : ℝ) / (s + 1) * p + 1 / (s + 1) * (s * (1 - p)) = s / (s + 1) := by field_simp; ring
  rw [hr] at key
  have h0 : 0 ≤ p ^ ((s : ℝ) / (s + 1)) * (s * (1 - p)) ^ (1 / ((s : ℝ) + 1)) := by
    have : 0 ≤ (s : ℝ) * (1 - p) := by nlinarith
    positivity
  have key2 := pow_lt_pow_left₀ key h0 (show s + 1 ≠ 0 by omega)
  rw [mul_pow, ← Real.rpow_natCast (p ^ ((s : ℝ) / (s + 1))),
    ← Real.rpow_natCast ((s * (1 - p)) ^ (1 / ((s : ℝ) + 1))),
    ← Real.rpow_mul hp0, ← Real.rpow_mul (by nlinarith)] at key2
  have e1 : (s : ℝ) / (s + 1) * ((s + 1 : ℕ) : ℝ) = s := by push_cast; field_simp
  have e2 : 1 / ((s : ℝ) + 1) * ((s + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [e1, e2, Real.rpow_one, Real.rpow_natCast] at key2
  have : clockBd s = ((s : ℝ) / (s + 1)) ^ (s + 1) := rfl
  nlinarith [key2]

/-- `B_n < B_{n+1}`. -/
lemma clockBd_lt_succ (n : ℕ) : clockBd n < clockBd (n + 1) := by
  unfold clockBd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  have key := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos (Finset.univ : Finset (Fin 2))
    ![((n : ℝ) + 1) / ((n : ℝ) + 2), 1 / ((n : ℝ) + 2)] ![(n : ℝ) / (n + 1), 1]
    (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_two]; field_simp; ring)
    (by intro i _; fin_cases i <;> simp <;> positivity)).2
    ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      intro h; field_simp at h; linarith⟩
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.one_rpow, mul_one] at key
  have hr : ((n : ℝ) + 1) / ((n : ℝ) + 2) * ((n : ℝ) / (n + 1)) + 1 / ((n : ℝ) + 2) =
      ((n : ℝ) + 1) / (n + 1 + 1) := by field_simp; ring
  rw [hr] at key
  have key2 := pow_lt_pow_left₀ key (by positivity) (show n + 2 ≠ 0 by omega)
  rw [← Real.rpow_natCast (((n : ℝ) / (n + 1)) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2))),
    ← Real.rpow_mul (by positivity)] at key2
  have e : ((n : ℝ) + 1) / ((n : ℝ) + 2) * ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [e, Real.rpow_natCast] at key2
  simpa [show n + 1 + 1 = n + 2 by omega] using key2

lemma clockBd_strictMono {s t : ℕ} (h : s < t) : clockBd s < clockBd t := by
  induction t, h using Nat.le_induction with
  | base => exact clockBd_lt_succ s
  | succ t _ ih => exact ih.trans (clockBd_lt_succ t)

lemma clockBd_pos {s : ℕ} (hs : 1 ≤ s) : 0 < clockBd s := by
  unfold clockBd
  have : (0 : ℝ) < s := by exact_mod_cast hs
  positivity

end LeanProofs
