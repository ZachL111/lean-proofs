-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PrimeMertensReduction.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PrimeEstimateRealization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reductions for the Mertens inputs

This module separates the classical Mertens estimates still needed by the
project from the elementary modifications of those estimates used in the
manuscript.  In particular, the modified logarithmic prime summand differs
from `log p / p` by an absolutely summable sequence.  All statements here
refer directly to the concrete finite functions from `PrimeFunctions`.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-! ## Exact product reduction -/

/-- The usual linear Mertens factor. -/
def mertensLinearFactor (p : Nat) : Real :=
  1 - (p : Real) ^ (-1 : Int)


def mertensSquareFactor (p : Nat) : Real :=
  1 - (p : Real) ^ (-2 : Int)


theorem finitePrimeFactor_eq_mertens_quotient {p : Nat} (hp : 2 <= p) :
    finitePrimeFactor p = mertensLinearFactor p / mertensSquareFactor p := by
  have hpR : (0 : Real) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hp)
  have hpR_ne : (p : Real) ≠ 0 := ne_of_gt hpR
  have hpR_one : (1 : Real) < p := by exact_mod_cast (show 1 < p by omega)
  have hsquare_pos : 0 < mertensSquareFactor p := by
    simp only [mertensSquareFactor, zpow_neg, zpow_ofNat, sub_pos]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  rw [eq_div_iff (ne_of_gt hsquare_pos)]
  simp only [finitePrimeFactor, mertensLinearFactor, mertensSquareFactor,
    zpow_neg, zpow_ofNat]
  field_simp [hpR_ne]
  ring

/-- The finite product `C` is exactly the quotient of the classical linear
Mertens product by the convergent square-factor product. -/
theorem finitePrimeC_eq_mertens_products (x : Nat) :
    finitePrimeC x =
      ((primesThrough x).prod mertensLinearFactor) /
        ((primesThrough x).prod mertensSquareFactor) := by
  rw [finitePrimeC, <- Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  exact finitePrimeFactor_eq_mertens_quotient (mem_primesThrough.mp hp).1.two_le

/-- The square Euler product over all integers from `2` through `k + 2`
telescopes exactly. -/
theorem integerSquareProduct_formula (k : Nat) :
    (Finset.Icc 2 (k + 2)).prod mertensSquareFactor =
      ((k + 3 : Nat) : Real) / (2 * ((k + 2 : Nat) : Real)) := by
  induction k with
  | zero =>
      norm_num [mertensSquareFactor]
  | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega,
        Finset.prod_Icc_succ_top (show 2 <= k + 2 + 1 by omega), ih]
      simp only [mertensSquareFactor, zpow_neg, zpow_ofNat]
      have hk2 : (0 : Real) < ((k + 2 : Nat) : Real) := by positivity
      have hk3 : (0 : Real) < ((k + 3 : Nat) : Real) := by positivity
      field_simp
      norm_num [Nat.cast_add]
      ring

/-- The all-integer square product from `2` through any frontier is at least
one half. -/
theorem half_le_integerSquareProduct {x : Nat} (hx : 2 <= x) :
    (1 / 2 : Real) <=
      (Finset.Icc 2 x).prod mertensSquareFactor := by
  rw [<- Nat.sub_add_cancel hx, integerSquareProduct_formula]
  have hxR : (0 : Real) < (((x - 2) + 2 : Nat) : Real) := by positivity
  rw [le_div_iff₀ (mul_pos (by norm_num) hxR)]
  norm_num [Nat.cast_add]
  ring_nf
  linarith


theorem mertensSquareFactor_nonneg {n : Nat} (hn : 2 <= n) :
    0 <= mertensSquareFactor n := by
  have hnR : (1 : Real) <= n := by
    exact_mod_cast (show 1 <= n by omega)
  simp only [mertensSquareFactor, zpow_neg, zpow_ofNat]
  rw [sub_nonneg]
  exact inv_le_one_of_one_le₀ (by nlinarith)


theorem mertensSquareFactor_le_one (n : Nat) : mertensSquareFactor n <= 1 := by
  simp only [mertensSquareFactor]
  exact sub_le_self _ (by positivity)

/-- Primes through `x` form a subset of the integers from `2` through `x`. -/
theorem primesThrough_subset_Icc (x : Nat) :
    primesThrough x ⊆ Finset.Icc 2 x := by
  intro p hp
  rw [Finset.mem_Icc]
  exact ⟨(mem_primesThrough.mp hp).1.two_le, (mem_primesThrough.mp hp).2⟩


theorem half_le_primeSquareProduct (x : Nat) :
    (1 / 2 : Real) <= (primesThrough x).prod mertensSquareFactor := by
  by_cases hx : 2 <= x
  · apply (half_le_integerSquareProduct hx).trans
    apply Finset.prod_le_prod_of_subset_of_le_one (primesThrough_subset_Icc x)
    · intro n hn
      exact mertensSquareFactor_nonneg (Finset.mem_Icc.mp hn).1
    · intro n _ _
      exact mertensSquareFactor_le_one n
  · have hprime : primesThrough x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hx ((mem_primesThrough.mp hp).1.two_le.trans (mem_primesThrough.mp hp).2)
    norm_num [hprime]


theorem primeSquareProduct_le_one (x : Nat) :
    (primesThrough x).prod mertensSquareFactor <= 1 := by
  apply Finset.prod_le_one
  · intro p hp
    exact mertensSquareFactor_nonneg (mem_primesThrough.mp hp).1.two_le
  · intro p _
    exact mertensSquareFactor_le_one p

/-- The classical linear Mertens product is nonnegative. -/
theorem linearMertensProduct_nonneg (x : Nat) :
    0 <= (primesThrough x).prod mertensLinearFactor := by
  apply Finset.prod_nonneg
  intro p hp
  have hpR : (1 : Real) <= p := by
    exact_mod_cast (mem_primesThrough.mp hp).1.one_le
  simp only [mertensLinearFactor, zpow_neg, zpow_ofNat, sub_nonneg]
  simpa using inv_le_one_of_one_le₀ hpR

/-- The finite function `C` is at least the classical linear Mertens
product. -/
theorem linearMertensProduct_le_finitePrimeC (x : Nat) :
    (primesThrough x).prod mertensLinearFactor <= finitePrimeC x := by
  rw [finitePrimeC_eq_mertens_products]
  exact (le_div_iff₀ (lt_of_lt_of_le (by norm_num : (0 : Real) < 1 / 2)
    (half_le_primeSquareProduct x))).2
      (mul_le_of_le_one_right (linearMertensProduct_nonneg x)
        (primeSquareProduct_le_one x))

/-- The finite function `C` is at most twice the classical linear Mertens
product. -/
theorem finitePrimeC_le_two_mul_linearMertensProduct (x : Nat) :
    finitePrimeC x <= 2 * (primesThrough x).prod mertensLinearFactor := by
  rw [finitePrimeC_eq_mertens_products]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : Real) < 1 / 2)
    (half_le_primeSquareProduct x))).2
  nlinarith [linearMertensProduct_nonneg x, half_le_primeSquareProduct x]

/-- The classical linear Mertens product at a real frontier. -/
def realFrontierLinearMertensProduct (x : Real) : Real :=
  (primesThrough (naturalPrimeFrontier x)).prod mertensLinearFactor

/-- A standard linear-product Mertens estimate suffices for both bounds on
the modified product `C`. -/
structure ClassicalMertensProductInput where
  cLower : Real
  cUpper : Real
  cLower_pos : 0 < cLower
  cUpper_nonneg : 0 <= cUpper
  lower : forall x : Real, 3 / 2 <= x ->
    cLower / Real.log (2 * x) <= realFrontierLinearMertensProduct x
  upper : forall x : Real, 3 / 2 <= x ->
    realFrontierLinearMertensProduct x <= cUpper / Real.log (2 * x)

namespace ClassicalMertensProductInput

/-- Transfer the lower classical Mertens product estimate to `C`. -/
theorem realFrontierPrimeC_lower (input : ClassicalMertensProductInput)
    (x : Real) (hx : 3 / 2 <= x) :
    input.cLower / Real.log (2 * x) <= realFrontierPrimeC x := by
  exact (input.lower x hx).trans
    (linearMertensProduct_le_finitePrimeC (naturalPrimeFrontier x))


theorem realFrontierPrimeC_upper (input : ClassicalMertensProductInput)
    (x : Real) (hx : 3 / 2 <= x) :
    realFrontierPrimeC x <=
      (2 * input.cUpper) / Real.log (2 * x) := by
  apply (finitePrimeC_le_two_mul_linearMertensProduct
    (naturalPrimeFrontier x)).trans
  calc
    2 * realFrontierLinearMertensProduct x <=
        2 * (input.cUpper / Real.log (2 * x)) := by
      gcongr
      exact input.upper x hx
    _ = (2 * input.cUpper) / Real.log (2 * x) := by ring

/-- The transferred upper constant is nonnegative. -/
theorem transferredCUpper_nonneg (input : ClassicalMertensProductInput) :
    0 <= 2 * input.cUpper := mul_nonneg (by norm_num) input.cUpper_nonneg

end ClassicalMertensProductInput

/-! ## Exact logarithmic-sum reduction -/

/-- The classical logarithmic prime summand occurring in Mertens' theorem. -/
def classicalPrimeLogTerm (p : Nat) : Real :=
  Real.log (p : Real) / (p : Real)

/-- Difference between the manuscript's summand and the classical one. -/
def primeLogCorrection (p : Nat) : Real :=
  finitePrimeLogTerm p - classicalPrimeLogTerm p


theorem finitePrimeS_eq_classical_add_correction (x : Nat) :
    finitePrimeS x =
      (primesThrough x).sum classicalPrimeLogTerm +
        (primesThrough x).sum primeLogCorrection := by
  simp only [finitePrimeS, primeLogCorrection]
  -- port: `simp only [primeLogCorrection]` no longer unfolds the unapplied constant; unfold it by `rfl`.
  rw [show primeLogCorrection = fun p => finitePrimeLogTerm p - classicalPrimeLogTerm p from rfl]
  rw [Finset.sum_sub_distrib]
  ring


theorem primeLogCorrection_eq {p : Nat} (hp : 1 <= p) :
    primeLogCorrection p =
      Real.log (1 + (p : Real) ^ (-1 : Int)) / ((p : Real) + 1) -
        Real.log (p : Real) / ((p : Real) * ((p : Real) + 1)) := by
  have hpR : (0 : Real) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpR_ne : (p : Real) ≠ 0 := ne_of_gt hpR
  have hone : (1 + (p : Real) ^ (-1 : Int)) ≠ 0 := by positivity
  have hfactor : (p : Real) + 1 = (p : Real) * (1 + (p : Real) ^ (-1 : Int)) := by
    simp only [zpow_neg, zpow_ofNat]
    field_simp
  have hlog :
      Real.log ((p : Real) + 1) =
        Real.log (p : Real) + Real.log (1 + (p : Real) ^ (-1 : Int)) := by
    rw [hfactor, Real.log_mul hpR_ne hone]
  rw [primeLogCorrection, finitePrimeLogTerm, classicalPrimeLogTerm, hlog]
  field_simp
  ring


theorem abs_primeLogCorrection_le {p : Nat} (hp : 1 <= p) :
    abs (primeLogCorrection p) <=
      (abs (Real.log (p : Real)) + 1) / (p : Real) ^ 2 := by
  have hpR : (0 : Real) < p := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpR_one : (1 : Real) <= p := by exact_mod_cast hp
  have hp1R : (0 : Real) < (p : Real) + 1 := by positivity
  have hlog_nonneg : 0 <= Real.log (p : Real) := Real.log_nonneg hpR_one
  have hinv_nonneg : 0 <= (p : Real) ^ (-1 : Int) := by positivity
  have hone_pos : 0 < 1 + (p : Real) ^ (-1 : Int) := by positivity
  have hsmall_nonneg :
      0 <= Real.log (1 + (p : Real) ^ (-1 : Int)) :=
    Real.log_nonneg (by linarith)
  have hsmall :
      Real.log (1 + (p : Real) ^ (-1 : Int)) <= (p : Real) ^ (-1 : Int) := by
    have h := Real.log_le_sub_one_of_pos hone_pos
    linarith
  rw [primeLogCorrection_eq hp]
  calc
    abs (Real.log (1 + (p : Real) ^ (-1 : Int)) / ((p : Real) + 1) -
        Real.log (p : Real) / ((p : Real) * ((p : Real) + 1))) <=
        abs (Real.log (1 + (p : Real) ^ (-1 : Int)) / ((p : Real) + 1)) +
          abs (Real.log (p : Real) / ((p : Real) * ((p : Real) + 1))) :=
      abs_sub _ _
    _ = Real.log (1 + (p : Real) ^ (-1 : Int)) / ((p : Real) + 1) +
          Real.log (p : Real) / ((p : Real) * ((p : Real) + 1)) := by
      rw [abs_of_nonneg (div_nonneg hsmall_nonneg hp1R.le),
        abs_of_nonneg (div_nonneg hlog_nonneg (mul_nonneg hpR.le hp1R.le))]
    _ <= (p : Real) ^ (-1 : Int) / ((p : Real) + 1) +
          Real.log (p : Real) / ((p : Real) * ((p : Real) + 1)) := by
      gcongr
    _ <= 1 / (p : Real) ^ 2 + Real.log (p : Real) / (p : Real) ^ 2 := by
      have hfirst :
          (p : Real) ^ (-1 : Int) / ((p : Real) + 1) <= 1 / (p : Real) ^ 2 := by
        simp only [zpow_neg, zpow_ofNat]
        rw [div_le_iff₀ hp1R, div_eq_mul_inv]
        field_simp
        nlinarith
      have hsecond :
          Real.log (p : Real) / ((p : Real) * ((p : Real) + 1)) <=
            Real.log (p : Real) / (p : Real) ^ 2 := by
        apply div_le_div_of_nonneg_left hlog_nonneg (sq_pos_of_pos hpR)
        nlinarith
      exact add_le_add hfirst hsecond
    _ = (abs (Real.log (p : Real)) + 1) / (p : Real) ^ 2 := by
      rw [abs_of_nonneg hlog_nonneg]
      ring


theorem summable_primeLogCorrection_majorant :
    Summable (fun n : Nat =>
      (abs (Real.log (n : Real)) + 1) / (n : Real) ^ 2) := by
  have hlog : Summable (fun n : Nat =>
      abs (Real.log (n : Real)) / (n : Real) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => ?_)
      ((Real.summable_nat_rpow.mpr
        (by norm_num : (-3 / 2 : Real) < -1)).mul_left 2)
    by_cases hn : n = 0
    · simp [hn]
    have hnR : (0 : Real) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnR_one : (1 : Real) <= n := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hbound := Real.log_natCast_le_rpow_div n
      (show (0 : Real) < 1 / 2 by norm_num)
    have hlog_nonneg : 0 <= Real.log (n : Real) := Real.log_nonneg hnR_one
    calc
      abs (Real.log (n : Real)) / (n : Real) ^ 2 <=
          ((n : Real) ^ (1 / 2 : Real) / (1 / 2 : Real)) / (n : Real) ^ 2 := by
        rw [abs_of_nonneg hlog_nonneg]
        gcongr
      _ = 2 * (n : Real) ^ (-3 / 2 : Real) := by
        calc
          (((n : Real) ^ (1 / 2 : Real) / (1 / 2 : Real)) /
              (n : Real) ^ 2) =
              2 * ((n : Real) ^ (1 / 2 : Real) / (n : Real) ^ 2) := by ring
          _ = 2 * ((n : Real) ^ (1 / 2 : Real) /
              (n : Real) ^ (2 : Real)) := by rw [Real.rpow_two]
          _ = 2 * (n : Real) ^ ((1 / 2 : Real) - 2) := by
            rw [<- Real.rpow_sub hnR]
          _ = 2 * (n : Real) ^ (-3 / 2 : Real) := by norm_num
  have hone : Summable (fun n : Nat => 1 / (n : Real) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa only [add_div] using hlog.add hone


theorem summable_primeLogCorrection : Summable primeLogCorrection := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    summable_primeLogCorrection_majorant
  by_cases hn : n = 0
  · simp [hn, primeLogCorrection, finitePrimeLogTerm, classicalPrimeLogTerm]
  · simpa [Real.norm_eq_abs] using
      abs_primeLogCorrection_le (Nat.one_le_iff_ne_zero.mpr hn)


theorem summable_primeLogCorrection_on_primes :
    Summable (fun p : Nat.Primes => primeLogCorrection p) :=
  summable_primeLogCorrection.subtype _


def primeLogCorrectionBound : Real :=
  ∑' n : Nat, abs (primeLogCorrection n)


theorem primeLogCorrectionBound_nonneg : 0 <= primeLogCorrectionBound := by
  exact tsum_nonneg fun _ => abs_nonneg _


theorem abs_sum_primeLogCorrection_le (s : Finset Nat) :
    abs (s.sum primeLogCorrection) <= primeLogCorrectionBound := by
  calc
    abs (s.sum primeLogCorrection) <=
        s.sum (fun p => abs (primeLogCorrection p)) :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑' p : Nat, abs (primeLogCorrection p) := by
      exact (summable_primeLogCorrection.norm.congr
        (fun n => by simp [Real.norm_eq_abs])).sum_le_tsum s
          (fun _ _ => abs_nonneg _)
    _ = primeLogCorrectionBound := rfl

/-- The manuscript's finite sum differs uniformly from the classical finite
prime sum by at most `primeLogCorrectionBound`. -/
theorem abs_finitePrimeS_sub_classical_le (x : Nat) :
    abs (finitePrimeS x - (primesThrough x).sum classicalPrimeLogTerm) <=
      primeLogCorrectionBound := by
  rw [finitePrimeS_eq_classical_add_correction]
  ring_nf
  exact abs_sum_primeLogCorrection_le (primesThrough x)

/-- The floor-extended version of the same uniform comparison. -/
theorem abs_realFrontierPrimeS_sub_classical_le (x : Real) :
    abs (realFrontierPrimeS x -
      (primesThrough (naturalPrimeFrontier x)).sum classicalPrimeLogTerm) <=
        primeLogCorrectionBound := by
  exact abs_finitePrimeS_sub_classical_le (naturalPrimeFrontier x)

/-- A bounded-error estimate for the classical logarithmic prime sum is the
only Mertens input needed to obtain the project's `S_error` field. -/
structure ClassicalPrimeLogMertensInput where
  H : Real
  H_nonneg : 0 <= H
  error : forall x : Real, 3 / 2 <= x ->
    abs (Real.log x -
      (primesThrough (naturalPrimeFrontier x)).sum classicalPrimeLogTerm) <= H

namespace ClassicalPrimeLogMertensInput

/-- Transfer a classical logarithmic-prime Mertens estimate to the exact
modified finite sum used by the project. -/
theorem realFrontierPrimeS_error (input : ClassicalPrimeLogMertensInput)
    (x : Real) (hx : 3 / 2 <= x) :
    abs (Real.log x - realFrontierPrimeS x) <=
      input.H + primeLogCorrectionBound := by
  let classicalSum :=
    (primesThrough (naturalPrimeFrontier x)).sum classicalPrimeLogTerm
  calc
    abs (Real.log x - realFrontierPrimeS x) =
        abs ((Real.log x - classicalSum) +
          (classicalSum - realFrontierPrimeS x)) := by
      congr 1
      ring
    _ <= abs (Real.log x - classicalSum) +
        abs (classicalSum - realFrontierPrimeS x) := abs_add_le _ _
    _ <= input.H + primeLogCorrectionBound := by
      apply add_le_add (input.error x hx)
      rw [abs_sub_comm]
      exact abs_realFrontierPrimeS_sub_classical_le x

/-- The transferred error constant is nonnegative. -/
theorem transferredH_nonneg (input : ClassicalPrimeLogMertensInput) :
    0 <= input.H + primeLogCorrectionBound :=
  add_nonneg input.H_nonneg primeLogCorrectionBound_nonneg

end ClassicalPrimeLogMertensInput

end

end LeanProofs.E469.Main
