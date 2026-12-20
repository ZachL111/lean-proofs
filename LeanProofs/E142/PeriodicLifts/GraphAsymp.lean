import LeanProofs.E142.PeriodicLifts.GraphSetDeg

/-!
# periodic-lifts, Proposition 11: the size of the digit set

`graphT_large`: for fixed `C ≥ 1` and `n ≥ 3` digits there are `c > 0` and `h₀` such that for `h ≥ h₀` some
`T = graphT n m C s` lies in `[0, h)` (`(Cm)^n ≤ h`), has `m ≥ 1`, and `|T| ≥ c h^{1 - 2/n}`. Here
`m = ⌊h^{1/n}/C⌋` and `s` is the most popular sum of squares (Mathlib's `Behrend.exists_large_sphere`:
`|sphere| ≥ m^n/(n m²)`). The paper takes `n = ⌈√lg h⌉` to get `h^{1-o(1)}` directly; a fixed `n` for each
`ε` gives the same `h^{1-ε}` for large `h`, which is all that Proposition 11 uses.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset

theorem graphT_large (C n : ℕ) (hC : 1 ≤ C) (hn : 3 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∃ m s : ℕ, 1 ≤ m ∧ (C * m) ^ n ≤ h ∧
      c * (h : ℝ) ^ (1 - 2 / (n : ℝ)) ≤ ((graphT n m C s).card : ℝ) := by
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨1 / ((2 * C : ℝ) ^ (n - 2) * n), by positivity, (2 * C) ^ n, fun h hh => ?_⟩
  have hh' : ((2 * C : ℕ) : ℝ) ^ n ≤ h := by exact_mod_cast hh
  push_cast at hh'
  have hhpos : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh'
  set t := (h : ℝ) ^ (1 / (n : ℝ)) with ht
  have htn : t ^ n = h := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hhpos.le, one_div_mul_cancel hn0.ne', Real.rpow_one]
  have ht0 : 0 ≤ t := by positivity
  have h2C : 2 * C ≤ t := by
    by_contra hlt; push Not at hlt
    have : t ^ n < (2 * C) ^ n := pow_lt_pow_left₀ hlt ht0 (by omega)
    linarith
  set m := ⌊t / C⌋₊ with hm
  have hm1 : t / (2 * C) ≤ m := by
    have := Nat.lt_floor_add_one (t / C)
    rw [← hm] at this
    have e : t / C - 1 ≥ t / (2 * C) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      have : t / C * (2 * C) = 2 * t := by field_simp
      nlinarith
    linarith
  have hmpos : (1 : ℝ) ≤ m := by
    refine le_trans ?_ hm1
    rw [le_div_iff₀ (by positivity)]; linarith
  have hm1' : 1 ≤ m := by exact_mod_cast hmpos
  obtain ⟨s, hs⟩ := Behrend.exists_large_sphere n m
  refine ⟨m, s, hm1', ?_, ?_⟩
  · have hCm : ((C * m : ℕ) : ℝ) ≤ t := by
      push_cast
      have := Nat.floor_le (show 0 ≤ t / C by positivity)
      rw [← hm] at this
      have hCpos : (0 : ℝ) < C := by linarith
      calc (C : ℝ) * m ≤ C * (t / C) := mul_le_mul_of_nonneg_left this hCpos.le
        _ = t := by field_simp
    have : ((C * m : ℕ) : ℝ) ^ n ≤ t ^ n := pow_le_pow_left₀ (by positivity) hCm n
    rw [htn] at this
    exact_mod_cast this
  · rw [card_graphT hC]
    refine le_trans ?_ hs
    push_cast
    have hmr : (0 : ℝ) < m := by linarith
    have e1 : (m : ℝ) ^ n / (n * (m : ℝ) ^ 2) = (m : ℝ) ^ (n - 2) / n := by
      rw [show n = (n - 2) + 2 by omega, pow_add]
      field_simp
      simp
    rw [e1]
    have e2 : (h : ℝ) ^ (1 - 2 / (n : ℝ)) = t ^ (n - 2) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
      congr 1
      rw [Nat.cast_sub (by omega)]; field_simp; push_cast; ring
    rw [e2]
    have e3 : (t / (2 * C)) ^ (n - 2) ≤ (m : ℝ) ^ (n - 2) := pow_le_pow_left₀ (by positivity) hm1 _
    rw [div_pow] at e3
    calc 1 / ((2 * (C : ℝ)) ^ (n - 2) * n) * t ^ (n - 2) = t ^ (n - 2) / (2 * C) ^ (n - 2) / n := by
          field_simp
      _ ≤ (m : ℝ) ^ (n - 2) / n := div_le_div_of_nonneg_right e3 hn0.le

end LeanProofs.E142.PeriodicLifts
