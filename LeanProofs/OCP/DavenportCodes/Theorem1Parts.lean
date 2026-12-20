import LeanProofs.OCP.DavenportCodes.Statements
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases

/-! Partial progress on Theorem 1 of davenport-codes: properties of `T(r)` and the second assertion of
Theorem 1 (strictness exactly for `r ≥ 4`), `theorem_1_strict`. Not linked: Theorem 1 also needs the exact
values of the Davenport constants and the asymptotic in `q`. -/

namespace LeanProofs.OCP.DavenportCodes

theorem T_set_bdd (r : ℕ) : BddAbove {t | 3 ^ t ≤ 2 * (r + t) + 1} := by
  refine ⟨r + 1, fun t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at ht
  by_contra h
  push Not at h
  have key : ∀ s, 2 ≤ s → 4 * s < 3 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  have := key t (by omega)
  omega

theorem T_mem (r : ℕ) : 3 ^ T r ≤ 2 * (r + T r) + 1 :=
  Nat.sSup_mem ⟨0, by simp⟩ (T_set_bdd r)

theorem le_T {r t : ℕ} (h : 3 ^ t ≤ 2 * (r + t) + 1) : t ≤ T r := le_csSup (T_set_bdd r) h

theorem T_le_half {r : ℕ} (hr : 4 ≤ r) : T r ≤ r / 2 := by
  by_contra h
  push Not at h
  have key : ∀ s, 3 ≤ s → 6 * s < 3 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  have := key (T r) (by omega)
  have := T_mem r
  omega

theorem two_pow_le_three_pow (r : ℕ) : 2 ^ (r + r / 2) ≤ 3 ^ r := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, r = 2 * k ∨ r = 2 * k + 1 := ⟨r / 2, by omega⟩
  · have e1 : 2 * k + 2 * k / 2 = 3 * k := by omega
    rw [e1, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) k
  · have e1 : 2 * k + 1 + (2 * k + 1) / 2 = 3 * k + 1 := by omega
    rw [e1, pow_succ, pow_succ, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) k) (by norm_num)

theorem T_small : T 0 = 1 ∧ T 1 = 1 ∧ T 2 = 2 ∧ T 3 = 2 := by
  have up : ∀ r t, 3 ^ (t + 1) > 2 * (r + (t + 1)) + 1 → (∀ s, t + 1 ≤ s → 3 ^ s > 2 * (r + s) + 1) := by
    intro r t h s hs
    induction s, hs using Nat.le_induction with
    | base => exact h
    | succ n _ ih => rw [pow_succ]; omega
  have ev : ∀ r t, 3 ^ t ≤ 2 * (r + t) + 1 → 3 ^ (t + 1) > 2 * (r + (t + 1)) + 1 → T r = t := by
    intro r t h1 h2
    apply le_antisymm
    · by_contra hc; push Not at hc
      have := up r t h2 (T r) hc
      have := T_mem r
      omega
    · exact le_T h1
  exact ⟨ev 0 1 (by norm_num) (by norm_num), ev 1 1 (by norm_num) (by norm_num),
    ev 2 2 (by norm_num) (by norm_num), ev 3 2 (by norm_num) (by norm_num)⟩

/-- The second assertion of Theorem 1: `1 + r + T(r) < 1 + ⌊log₂(2·3^r)⌋` exactly when `r ≥ 4`. -/
theorem theorem_1_strict (r : ℕ) : 1 + r + T r < 1 + Nat.log 2 (2 * 3 ^ r) ↔ 4 ≤ r := by
  constructor
  · intro h
    by_contra hr
    push Not at hr
    obtain ⟨h0, h1, h2, h3⟩ := T_small
    have l : ∀ n m : ℕ, 2 ^ m ≤ n → n < 2 ^ (m + 1) → m ≠ 0 → Nat.log 2 n = m := fun n m h1 h2 hm =>
      (Nat.log_eq_iff (Or.inl hm)).mpr ⟨h1, h2⟩
    interval_cases r <;> norm_num at h
    · rw [h0, l 2 1 (by norm_num) (by norm_num) (by norm_num)] at h; omega
    · rw [h1, l 6 2 (by norm_num) (by norm_num) (by norm_num)] at h; omega
    · rw [h2, l 18 4 (by norm_num) (by norm_num) (by norm_num)] at h; omega
    · rw [h3, l 54 5 (by norm_num) (by norm_num) (by norm_num)] at h; omega
  · intro hr
    have hT := T_le_half hr
    have : r + T r + 1 ≤ Nat.log 2 (2 * 3 ^ r) := by
      apply Nat.le_log_of_pow_le (by norm_num)
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans
        (two_pow_le_three_pow r))
    omega

end LeanProofs.OCP.DavenportCodes
