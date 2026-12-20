import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# periodic-lifts, Lemma 5: the choice of the interpolation scale

The paper takes `R = d^{(3D+1)/(2D)}`, bounds `C(v) ≪ d` on `[0, R]` and interpolates `P_j(Rs)`, getting
`max_i |P_j(i) - P_j(0)| ≪ √d / R = o(1/d)`. Here the nodes are the integers `0, h, 2h, …, Dh` with
`h = ⌈d^{3/2 + 1/(4D)}⌉`: then `(Dh)^{2D} d^{-3D} ≪ √d` and `√d / h ≪ d^{-1-1/(4D)} = o(1/d)`
(`exists_scale`). Any exponent strictly between `3/2` and `(3D+1)/(2D)` works; the paper's endpoint `R` is also
fine but makes the bound `C(v) ≪ d` tight.
-/

namespace LeanProofs.E142.PeriodicLifts

theorem exists_scale (D : ℕ) (hD : 1 ≤ D) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 ≤ c) (k : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ h : ℕ, k ≤ h ∧ 1 ≤ h ∧
      A * Real.sqrt (d + c * ((D * h : ℕ) : ℝ) ^ (2 * D) * (d : ℝ) ^ (-(3 * D : ℝ))) * k / h < 1 / d := by
  set α : ℝ := 3 / 2 + 1 / (4 * D) with hα
  set c' : ℝ := 1 + c * (2 * D) ^ (2 * D) with hc'
  have hc'1 : 1 ≤ c' := by
    rw [hc']
    have : 0 ≤ c * (2 * D : ℝ) ^ (2 * D) := by positivity
    linarith
  set T : ℝ := A * Real.sqrt c' * k with hT
  have hT0 : 0 ≤ T := by positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨max (k + 1) (⌈T ^ (4 * D)⌉₊ + 1), fun d hd => ?_⟩
  have hdk : k + 1 ≤ d := le_of_max_le_left hd
  have hdT : ⌈T ^ (4 * D)⌉₊ + 1 ≤ d := le_of_max_le_right hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hα1 : 1 ≤ α := by
    rw [hα]
    have : 0 ≤ 1 / (4 * (D : ℝ)) := by positivity
    linarith
  set y : ℝ := (d : ℝ) ^ α with hy
  have hy1 : (d : ℝ) ≤ y := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ y := Real.rpow_le_rpow_of_exponent_le hd1 hα1
  refine ⟨⌈y⌉₊, ?_, ?_, ?_⟩
  · have : (k : ℝ) ≤ y := by
      have : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
      linarith
    exact_mod_cast this.trans (Nat.le_ceil y)
  · exact Nat.one_le_iff_ne_zero.2 (by
      have := Nat.lt_ceil.2 (show ((0 : ℕ) : ℝ) < y by push_cast; linarith)
      omega)
  · have hh1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
    have hh2 : (⌈y⌉₊ : ℝ) ≤ 2 * y := by
      have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
      linarith
    have hy0 : 0 < y := by linarith
    -- the bound inside the square root
    have hpow : (((D * ⌈y⌉₊ : ℕ) : ℝ)) ^ (2 * D) ≤ (2 * D) ^ (2 * D) * (d : ℝ) ^ (3 * D + 1 / 2 : ℝ) := by
      have h1 : ((D * ⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * D * y := by push_cast; nlinarith
      have h2 : (2 * D * y) ^ (2 * D) = (2 * D) ^ (2 * D) * (d : ℝ) ^ (3 * D + 1 / 2 : ℝ) := by
        rw [mul_pow, hy, ← Real.rpow_natCast ((d : ℝ) ^ α), ← Real.rpow_mul hd0.le]
        congr 2
        rw [hα]; push_cast; field_simp; ring
      rw [← h2]
      exact pow_le_pow_left₀ (by positivity) h1 _
    have hin : (d : ℝ) + c * (((D * ⌈y⌉₊ : ℕ) : ℝ)) ^ (2 * D) * (d : ℝ) ^ (-(3 * D : ℝ)) ≤ c' * d := by
      have h3 : (d : ℝ) ^ (3 * D + 1 / 2 : ℝ) * (d : ℝ) ^ (-(3 * D : ℝ)) ≤ d := by
        rw [← Real.rpow_add hd0]
        calc (d : ℝ) ^ (3 * D + 1 / 2 + -(3 * D) : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) := by ring_nf
          _ ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
          _ = d := Real.rpow_one _
      have hdn : 0 ≤ (d : ℝ) ^ (-(3 * D : ℝ)) := by positivity
      calc (d : ℝ) + c * (((D * ⌈y⌉₊ : ℕ) : ℝ)) ^ (2 * D) * (d : ℝ) ^ (-(3 * D : ℝ))
          ≤ d + c * ((2 * D) ^ (2 * D) * (d : ℝ) ^ (3 * D + 1 / 2 : ℝ)) * (d : ℝ) ^ (-(3 * D : ℝ)) := by
            gcongr
        _ = d + c * (2 * D) ^ (2 * D) * ((d : ℝ) ^ (3 * D + 1 / 2 : ℝ) * (d : ℝ) ^ (-(3 * D : ℝ))) := by ring
        _ ≤ d + c * (2 * D) ^ (2 * D) * d := by gcongr
        _ = c' * d := by rw [hc']; ring
    have hsq : Real.sqrt ((d : ℝ) + c * (((D * ⌈y⌉₊ : ℕ) : ℝ)) ^ (2 * D) * (d : ℝ) ^ (-(3 * D : ℝ))) ≤
        Real.sqrt c' * (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt hin
    -- `T < d^{1/(4D)}`
    have hTd : T < (d : ℝ) ^ (1 / (4 * D) : ℝ) := by
      have h1 : T ^ (4 * D) < d := by
        have := Nat.le_ceil (T ^ (4 * D))
        have h2 : ((⌈T ^ (4 * D)⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hdT
        push_cast at h2; linarith
      have h4 : T = (T ^ (4 * D)) ^ (1 / (4 * D) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]
        rw [show ((4 * D : ℕ) : ℝ) * (1 / (4 * D)) = 1 by push_cast; field_simp, Real.rpow_one]
      rw [h4]
      exact Real.rpow_lt_rpow (by positivity) h1 (by positivity)
    -- assemble
    have hfin : (d : ℝ) ^ (1 / 2 : ℝ) / y = (d : ℝ) ^ (1 / 2 - α) := by
      rw [hy, ← Real.rpow_sub hd0]
    have hfin2 : (d : ℝ) ^ (1 / 2 - α) * (d : ℝ) ^ (1 / (4 * D) : ℝ) = 1 / d := by
      rw [← Real.rpow_add hd0, hα, show (1 / 2 - (3 / 2 + 1 / (4 * (D : ℝ))) + 1 / (4 * D) : ℝ) = -1 by ring,
        Real.rpow_neg_one, one_div]
    have hpos : 0 < (d : ℝ) ^ (1 / 2 - α) := by positivity
    calc A * Real.sqrt ((d : ℝ) + c * (((D * ⌈y⌉₊ : ℕ) : ℝ)) ^ (2 * D) * (d : ℝ) ^ (-(3 * D : ℝ))) * k /
          (⌈y⌉₊ : ℝ)
        ≤ A * (Real.sqrt c' * (d : ℝ) ^ (1 / 2 : ℝ)) * k / y := by
          gcongr
      _ = T * ((d : ℝ) ^ (1 / 2 : ℝ) / y) := by rw [hT]; ring
      _ = T * (d : ℝ) ^ (1 / 2 - α) := by rw [hfin]
      _ < (d : ℝ) ^ (1 / (4 * D) : ℝ) * (d : ℝ) ^ (1 / 2 - α) := mul_lt_mul_of_pos_right hTd hpos
      _ = 1 / d := by rw [mul_comm, hfin2]

end LeanProofs.E142.PeriodicLifts
