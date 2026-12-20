-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/SmoothCounting.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PNDCountingReduction
import Mathlib.Data.Nat.Log

/-!
# Elementary smooth-number counting bounds

This module specializes mathlib's finite smooth-number estimate to the
largest-prime cutoff used in the PND counting reduction.  It also records a
fully elementary logarithmic cutoff.  No asymptotic smooth-number estimate is
used here.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-! ## Eliminating the prime-counting exponent -/

/-- There are at most `y` primes strictly below `y + 1`. -/
theorem card_primesBelow_succ_le (y : Nat) :
    (y + 1).primesBelow.card <= y := by
  have hsubset : (y + 1).primesBelow <=
      (Finset.range (y + 1)).erase 0 := by
    intro p hp
    have hpData := Nat.mem_primesBelow.mp hp
    exact Finset.mem_erase.mpr
      ⟨hpData.2.ne_zero, Finset.mem_range.mpr hpData.1⟩
  calc
    (y + 1).primesBelow.card <=
        ((Finset.range (y + 1)).erase 0).card :=
      Finset.card_le_card hsubset
    _ = y := by simp

/-- Mathlib's square-times-squarefree estimate, with the factors written in
the order used by the PND argument. -/
theorem card_smoothNumbersUpTo_le_sqrt_mul_two_pow_primeCount
    (x y : Nat) :
    (Nat.smoothNumbersUpTo x (y + 1)).card <=
      x.sqrt * 2 ^ (y + 1).primesBelow.card := by
  simpa [Nat.mul_comm] using
    Nat.smoothNumbersUpTo_card_le x (y + 1)

/-- A completely elementary smooth-number bound that does not use a prime
counting estimate. -/
theorem card_smoothNumbersUpTo_le_sqrt_mul_two_pow (x y : Nat) :
    (Nat.smoothNumbersUpTo x (y + 1)).card <= x.sqrt * 2 ^ y := by
  calc
    (Nat.smoothNumbersUpTo x (y + 1)).card <=
        x.sqrt * 2 ^ (y + 1).primesBelow.card :=
      card_smoothNumbersUpTo_le_sqrt_mul_two_pow_primeCount x y
    _ <= x.sqrt * 2 ^ y := by
      exact Nat.mul_le_mul_left x.sqrt
        (Nat.pow_le_pow_right (by omega) (card_primesBelow_succ_le y))

/-! ## PND specializations -/

/-- The exact prime-counting version of the elementary bound for the PND
small-largest-prime family. -/
theorem card_pndWithPrimeFactorsAtMost_le_sqrt_mul_two_pow_primeCount
    (x y : Nat) :
    (pndWithPrimeFactorsAtMost x y).card <=
      x.sqrt * 2 ^ (y + 1).primesBelow.card := by
  exact (card_pndWithPrimeFactorsAtMost_le_smoothNumbersUpTo x y).trans
    (card_smoothNumbersUpTo_le_sqrt_mul_two_pow_primeCount x y)

/-- The prime-count-free elementary bound for the PND small-largest-prime
family. -/
theorem card_pndWithPrimeFactorsAtMost_le_sqrt_mul_two_pow (x y : Nat) :
    (pndWithPrimeFactorsAtMost x y).card <= x.sqrt * 2 ^ y := by
  exact (card_pndWithPrimeFactorsAtMost_le_smoothNumbersUpTo x y).trans
    (card_smoothNumbersUpTo_le_sqrt_mul_two_pow x y)

/-! ## A concrete logarithmic cutoff -/

/-- A base-two logarithmic cutoff at the fourth-root scale. -/
def elementarySmoothCutoff (x : Nat) : Nat :=
  Nat.log 2 (Nat.sqrt (Nat.sqrt x))

/-- The exponential cost of the elementary cutoff is at most the nested
integer square root. -/
theorem two_pow_elementarySmoothCutoff_le {x : Nat} (hx : 0 < x) :
    2 ^ elementarySmoothCutoff x <= Nat.sqrt (Nat.sqrt x) := by
  apply Nat.pow_log_le_self
  exact (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hx)).ne'

/-- At the elementary logarithmic cutoff, the PND smooth family has the
explicit power-saving majorant `floor(sqrt x) * floor(x^(1/4))`. -/
theorem card_pndWithPrimeFactorsAtMost_elementarySmoothCutoff_le
    {x : Nat} (hx : 0 < x) :
    (pndWithPrimeFactorsAtMost x (elementarySmoothCutoff x)).card <=
      x.sqrt * Nat.sqrt (Nat.sqrt x) := by
  calc
    (pndWithPrimeFactorsAtMost x (elementarySmoothCutoff x)).card <=
        x.sqrt * 2 ^ elementarySmoothCutoff x :=
      card_pndWithPrimeFactorsAtMost_le_sqrt_mul_two_pow
        x (elementarySmoothCutoff x)
    _ <= x.sqrt * Nat.sqrt (Nat.sqrt x) :=
      Nat.mul_le_mul_left x.sqrt (two_pow_elementarySmoothCutoff_le hx)

end

end LeanProofs.E469.Main
