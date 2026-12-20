import LeanProofs.E142.PeriodicLifts.Step
import LeanProofs.Common.LiftsComposeMain
import LeanProofs.Common.LiftsSanity

/-!
# periodic-lifts, Proposition 3 (prop:compose, "Composition")

For `n = ⌈lg k⌉ ≥ 2` this is `LeanProofs.compose_main` fed with the step inequalities of Lemma 2
(`step_of_admissible`) and `r_{k,1} = r_k` (`rkD_one_eq_r`). The degenerate lengths `k ≤ 2` (`n ≤ 1`, no
admissibility input) are checked directly: for `k = 2` the record is the terminal bound itself, for `k ≤ 1` it is
`r_k(N) = N`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs LeanProofs.E142.Table

theorem clog_two_le_one {k : ℕ} (h : Nat.clog 2 k ≤ 1) : k ≤ 2 := by
  have := Nat.le_pow_clog (by norm_num : 1 < 2) k
  calc k ≤ 2 ^ Nat.clog 2 k := this
    _ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h
    _ = 2 := by norm_num

/-- **Proposition 3** (prop:compose). -/
theorem proposition_3 : Proposition_3 := by
  intro k ρ γ hρ hγ0 _hγ1 hterm
  set n := Nat.clog 2 k with hn
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- degenerate lengths
    have hk2 : k ≤ 2 := clog_two_le_one (by omega)
    rcases Nat.lt_or_ge k 2 with hk | hk
    · -- `k ≤ 1`, `n = 0`, `r_k(N) = N`
      have hn0 : n = 0 := by simp only [hn]; exact Nat.clog_of_right_le_one (by omega) 2
      intro ε hε
      refine ⟨0, fun N _ => ?_⟩
      have hr : r k N = N := by
        rcases Nat.lt_or_ge k 1 with h | h
        · obtain rfl : k = 0 := by omega
          exact r_zero_left N
        · obtain rfl : k = 1 := by omega
          exact r_one_left N
      rw [hr, hn0]
      simp only [CharP.cast_eq_zero, div_zero, Real.rpow_zero, mul_one]
      have : (2 : ℝ) ^ (-(rankinCoeff 0 γ ρ + ε)) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        simp [rankinCoeff]; linarith
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith
    · -- `k = 2`, `n = 1`: the record is the terminal bound
      obtain rfl : k = 2 := by omega
      have hn1 : n = 1 := by simp only [hn]; decide
      rw [hn1] at hterm ⊢
      intro ε hε
      obtain ⟨H₀, hH₀⟩ := hterm ε hε
      refine ⟨max H₀ 1, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_of_max_le_right hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
      have ht := hH₀ N (le_of_max_le_left hN)
      rw [show 2 ^ (1 - 1) = 1 by norm_num, rkD_one_eq_r le_rfl] at ht
      have hC : rankinCoeff 1 γ ρ = γ := by simp [rankinCoeff]
      rw [hC]
      have : (N : ℝ) * (2 : ℝ) ^ (-(γ + ε) * (lg N) ^ (1 / ((1 : ℕ) : ℝ))) = (N : ℝ) ^ (1 - γ - ε) := by
        rw [Nat.cast_one, div_one, Real.rpow_one, lg, mul_comm (-(γ + ε)), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hN', show (1 - γ - ε) = 1 + (-(γ + ε)) by ring,
          Real.rpow_add hN', Real.rpow_one]
      rw [this]; exact ht
  · -- the main case
    have hk3 : 2 ≤ k := by
      by_contra h; push_neg at h
      have : n ≤ 1 := by simp only [hn]; interval_cases k <;> decide
      omega
    have hex : ∀ j : ℕ, ∃ (M : ℕ) (C e : ℝ) (d₀ : ℕ), 0 < M ∧ 0 < C ∧ (j < n - 1 →
        ∀ d H q : ℕ, d₀ ≤ d → q ≡ 1 [MOD M] →
        (q : ℝ) ≤ (H : ℝ) ^ (1 / (d : ℝ)) → (H : ℝ) ^ (1 / (d : ℝ)) < q + M → d ^ 2 ≤ q →
        C * ρ j ^ d * (d : ℝ) ^ (-e) * ((rkD k (2 * 2 ^ j) (d * q ^ 2) : ℝ) / ((d * q ^ 2 : ℕ) : ℝ))
          ≤ (rkD k (2 ^ j) H : ℝ) / H) := by
      intro j
      by_cases hj : j < n - 1
      · obtain ⟨-, -, M, hadm⟩ := hρ j (by omega)
        obtain ⟨C, hC, e, d₀, hs⟩ := step_of_admissible hadm
        exact ⟨M, C, e, d₀, hadm.2.2.1, hC, fun _ => hs⟩
      · exact ⟨1, 1, 0, 0, one_pos, one_pos, fun h => absurd h hj⟩
    choose M Cs e d₀ hM hCs hstep using hex
    have h := compose_main (k := k) hn2 (ρ := ρ) (fun j hj => ⟨(hρ j (by omega)).1, (hρ j (by omega)).2.1⟩)
      hM hCs hγ0 hstep hterm
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := h ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have := hN₀ N hN
    rw [rkD_one_eq_r hk3] at this
    exact this

end LeanProofs.E142.PeriodicLifts
