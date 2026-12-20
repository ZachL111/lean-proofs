import LeanProofs.OCP.GraphHunt2OneTick.Statements
import LeanProofs.Common.ClockSanity
import Mathlib.Analysis.Complex.Exponential

/-!
# The parts of Theorem 1 that do not need the main estimate

* `Bd_lt_inv_exp`: `B_d < 1/e`.
* `oneWay_attains`: the clock of the theorem (in any relabeling, with any tick destinations) has
  `P(τ = d + 1) = B_d`: exactly one hold among the `d + 1` steps.
-/

namespace LeanProofs.OCP.GraphHunt2OneTick

open LeanProofs Finset Matrix

theorem Bd_lt_inv_exp (d : ℕ) : Bd d < 1 / Real.exp 1 := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  set t : ℝ := 1 / (d + 1) with ht
  have h1 : (d : ℝ) / (d + 1) = 1 - t := by rw [ht]; field_simp; ring
  have h2 : 1 - t < Real.exp (-t) := by
    have htp : (0 : ℝ) < t := by rw [ht]; positivity
    have := Real.add_one_lt_exp (x := -t) (neg_ne_zero.2 htp.ne')
    linarith
  have h3 : 0 ≤ 1 - t := by rw [← h1]; positivity
  unfold Bd
  rw [h1]
  calc (1 - t) ^ (d + 1) < Real.exp (-t) ^ (d + 1) := pow_lt_pow_left₀ h2 h3 (by omega)
    _ = 1 / Real.exp 1 := by
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
      congr 1
      rw [ht]; push_cast; field_simp

/-- Powers of a relabeled matrix. -/
theorem submatrix_pow_equiv {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d)) (k : ℕ) :
    (M ^ k).submatrix σ σ = (M.submatrix σ σ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ← ih, submatrix_mul_equiv]

/-- The one-way holding matrix in its own coordinates: entries of row `0` of its powers. -/
theorem oneWay_pow_row {d : ℕ} (h0 : 0 < d) (r s : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : ∀ i j : Fin d, Q i j = if j = i then r else if (j : ℕ) = (i : ℕ) + 1 then s else 0) :
    ∀ (k : ℕ) (j : Fin d), (Q ^ k) ⟨0, h0⟩ j = (k.choose j : ℝ) * r ^ (k - j) * s ^ (j : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [pow_zero, one_apply]
    by_cases hj : (j : ℕ) = 0
    · have : (⟨0, h0⟩ : Fin d) = j := Fin.ext hj.symm
      simp [this, hj]
    · have : (⟨0, h0⟩ : Fin d) ≠ j := fun h => hj (by rw [← h])
      simp [this, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
  | succ k ih =>
    intro j
    rw [pow_succ, mul_apply]
    have e : ∀ m : Fin d, (Q ^ k) ⟨0, h0⟩ m * Q m j =
        (if m = j then (Q ^ k) ⟨0, h0⟩ m * r else 0) +
          (if (m : ℕ) + 1 = j then (Q ^ k) ⟨0, h0⟩ m * s else 0) := by
      intro m
      rw [hQ]
      by_cases h1 : m = j
      · subst h1; simp
      · by_cases h2 : (m : ℕ) + 1 = j
        · simp [h1, Ne.symm h1, h2]
        · rw [if_neg (fun h => h1 h.symm), if_neg (fun h => h2 h.symm), if_neg h1, if_neg h2]; ring
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [ih]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have : ∀ m : Fin d, ¬ ((m : ℕ) + 1 = j) := fun m => by omega
      rw [sum_eq_zero (fun m _ => if_neg (this m))]
      simp only [ sum_const_zero, add_zero, hj, Nat.choose_zero_right, Nat.sub_zero,
        pow_zero, mul_one, Nat.cast_one, one_mul]
      ring
    · have hj' : (j : ℕ) - 1 < d := by omega
      rw [sum_eq_single ⟨(j : ℕ) - 1, hj'⟩]
      · simp only [show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte]
        rw [ih]
        simp only
        obtain ⟨jj, hjj⟩ : ∃ jj, (j : ℕ) = jj + 1 := ⟨(j : ℕ) - 1, by omega⟩
        rw [hjj, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.cast_add]
        rcases Nat.lt_or_ge k (jj + 1) with hk | hk
        · rw [Nat.choose_eq_zero_of_lt hk]
          have : k - jj = 0 ∨ k = jj := by omega
          rcases Nat.lt_or_ge k jj with hk' | hk'
          · rw [Nat.choose_eq_zero_of_lt hk']; simp
          · have : k = jj := by omega
            subst this
            simp [pow_succ]
        · rw [show k + 1 - (jj + 1) = k - jj by omega, show k - jj = k - (jj + 1) + 1 by omega]
          ring
      · intro m _ hm
        rw [if_neg]
        intro h
        exact hm (Fin.ext (by simp; omega))
      · simp

/-- **Attainment.** The clock of Theorem 1 has `P(τ = d + 1) = B_d`. -/
theorem oneWay_attains {d : ℕ} (c : Clock d (Fin 2)) (μ : Fin d → ℝ) (h : IsOneWayClock c μ) :
    c.firstTickProb μ (d + 1) = Bd d := by
  obtain ⟨σ, h0, hμ, hT0, hT1⟩ := h
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (c.T 0).submatrix σ σ := ⟨_, rfl⟩
  have hQ : ∀ i j : Fin d, Q i j =
      if j = i then 1 / ((d : ℝ) + 1) else if (j : ℕ) = (i : ℕ) + 1 then (d : ℝ) / (d + 1) else 0 := by
    intro i j; rw [hQdef, submatrix_apply]; exact hT0 i j
  have hrow := oneWay_pow_row h0 _ _ Q hQ d
  rw [Clock.firstTickProb_eq, hμ]
  simp only [Nat.add_sub_cancel]
  have hsum : ∀ i, ∑ j, (Pi.single (σ ⟨0, h0⟩) (1 : ℝ) : Fin d → ℝ) i * (c.T 0 ^ d * c.T 1) i j =
      if i = σ ⟨0, h0⟩ then ∑ j, (c.T 0 ^ d * c.T 1) i j else 0 := by
    intro i
    by_cases hi : i = σ ⟨0, h0⟩
    · subst hi; simp
    · simp [hi]
  rw [sum_congr rfl (fun i _ => hsum i), sum_ite_eq', if_pos (mem_univ _)]
  simp only [mul_apply]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [← Equiv.sum_comp σ]
  have e : ∀ i : Fin d, (c.T 0 ^ d) (σ ⟨0, h0⟩) (σ i) * ∑ j, c.T 1 (σ i) j =
      if (i : ℕ) = d - 1 then (Q ^ d) ⟨0, h0⟩ i * ((d : ℝ) / (d + 1)) else 0 := by
    intro i
    rw [hT1 i, ← submatrix_apply (c.T 0 ^ d) σ σ, submatrix_pow_equiv, ← hQdef]
    split_ifs <;> simp
  rw [sum_congr rfl (fun i _ => e i)]
  rw [sum_eq_single ⟨d - 1, by omega⟩]
  · simp only [↓reduceIte]
    rw [hrow]
    simp only
    obtain ⟨e', rfl⟩ : ∃ e', d = e' + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, show e' + 1 - e' = 1 by omega, Nat.choose_succ_self_right]
    unfold Bd
    push_cast
    ring
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h)
  · simp

/-- The `⇐` direction of the equality clause of Theorem 1. -/
theorem theorem_1_equality_of_oneWay {d : ℕ} (c : Clock d (Fin 2)) (μ : Fin d → ℝ) (L : ℕ)
    (h : L = d + 1 ∧ IsOneWayClock c μ) : c.firstTickProb μ L = Bd d := by
  obtain ⟨rfl, h⟩ := h
  exact oneWay_attains c μ h

end LeanProofs.OCP.GraphHunt2OneTick
