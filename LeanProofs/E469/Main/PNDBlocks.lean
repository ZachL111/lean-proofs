-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PNDBlocks.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.RootSummation
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Data.Nat.Log

/-!
# Explicit PND blocks

This module constructs dyadic blocks from a `PNDCountingPackage`. The block
shift is chosen internally so that Avidon's exponential factor is dominated by
a fourth power of the logarithm. The resulting weighted block bound is then
compared with a shifted cubic p-series.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The positive coefficient `1 - epsilon` in Avidon's exponent. -/
def avidonDelta (counting : PNDCountingPackage) : Real :=
  1 - counting.epsilon

/-- The Avidon exponent coefficient is positive. -/
theorem avidonDelta_pos (counting : PNDCountingPackage) :
    0 < avidonDelta counting := by
  exact sub_pos.mpr counting.epsilon_lt_one

/-- A logarithmic scale large enough for the elementary decay estimate. -/
def pndDyadicTarget (counting : PNDCountingPackage) : Real :=
  max ((32 / avidonDelta counting ^ 2) ^ 2) (Real.exp 1)

/-- An Archimedean witness used to choose the dyadic shift. -/
def pndDyadicWitness (counting : PNDCountingPackage) : Nat :=
  Classical.choose
    (exists_nat_gt (pndDyadicTarget counting / Real.log 2))

/-- The dyadic shift simultaneously dominates the counting threshold and the
analytic witness. -/
def pndDyadicShift (counting : PNDCountingPackage) : Nat :=
  max counting.threshold (pndDyadicWitness counting)

/-- The dyadic logarithmic scale for block `k`. -/
def pndDyadicLogScale (counting : PNDCountingPackage) (k : Nat) : Real :=
  (k + pndDyadicShift counting + 1 : Nat) * Real.log 2

/-- The chosen logarithmic scale strictly exceeds the analytic target. -/
theorem pndDyadicTarget_lt_logScale (counting : PNDCountingPackage) (k : Nat) :
    pndDyadicTarget counting < pndDyadicLogScale counting k := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hwitness :
      pndDyadicTarget counting / Real.log 2 <
        (pndDyadicWitness counting : Real) :=
    Classical.choose_spec
      (exists_nat_gt (pndDyadicTarget counting / Real.log 2))
  have htarget : pndDyadicTarget counting <
      (pndDyadicWitness counting : Real) * Real.log 2 :=
    (div_lt_iff₀ hlogTwo).mp hwitness
  have hwitnessLe : pndDyadicWitness counting ≤ pndDyadicShift counting :=
    le_max_right _ _
  have hcastLe : (pndDyadicWitness counting : Real) ≤
      (pndDyadicShift counting : Real) := by
    exact_mod_cast hwitnessLe
  have hshiftLe :
      (pndDyadicShift counting : Real) * Real.log 2 ≤
        (k + pndDyadicShift counting + 1 : Nat) * Real.log 2 := by
    apply mul_le_mul_of_nonneg_right _ hlogTwo.le
    exact_mod_cast (show pndDyadicShift counting ≤
      k + pndDyadicShift counting + 1 by omega)
  exact htarget.trans_le (mul_le_mul_of_nonneg_right hcastLe hlogTwo.le |>.trans hshiftLe)

/-- The dyadic logarithmic scale is larger than `exp 1`. -/
theorem exp_one_lt_pndDyadicLogScale (counting : PNDCountingPackage) (k : Nat) :
    Real.exp 1 < pndDyadicLogScale counting k := by
  exact (le_max_right _ _).trans_lt (pndDyadicTarget_lt_logScale counting k)

/-- A general elementary form of the decay estimate used for the dyadic
majorant. -/
theorem exp_neg_sqrt_log_le_inv_pow_four {delta L : Real}
    (hdelta : 0 < delta) (hL : Real.exp 1 < L)
    (hlarge : 32 / delta ^ 2 ≤ Real.sqrt L) :
    Real.exp (-delta * Real.sqrt (L * Real.log L)) ≤ (L ^ 4)⁻¹ := by
  have hLpos : 0 < L := (Real.exp_pos 1).trans hL
  have hLnonneg : 0 ≤ L := hLpos.le
  have hlogPos : 0 < Real.log L := by
    apply (Real.lt_log_iff_exp_lt hLpos).2
    exact (Real.exp_strictMono zero_lt_one).trans hL
  have hsqrtNonneg : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hsqrtSq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLnonneg
  have hlogLe : Real.log L ≤ 2 * Real.sqrt L := by
    have h := Real.log_le_rpow_div hLnonneg (show (0 : Real) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    calc
      Real.log L ≤ Real.sqrt L / (1 / 2) := h
      _ = 2 * Real.sqrt L := by ring
  have hdeltaSq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have hthirtyTwo : 32 ≤ Real.sqrt L * delta ^ 2 := by
    exact (div_le_iff₀ hdeltaSq).mp hlarge
  have hrootBound : 32 * Real.sqrt L ≤ delta ^ 2 * L := by
    have hmul := mul_le_mul_of_nonneg_left hthirtyTwo hsqrtNonneg
    nlinarith
  have hlogBound : 16 * Real.log L ≤ delta ^ 2 * L := by
    linarith
  have hsquareBound : (4 * Real.log L) ^ 2 ≤
      (delta * Real.sqrt (L * Real.log L)) ^ 2 := by
    have hprodNonneg : 0 ≤ L * Real.log L :=
      mul_nonneg hLnonneg hlogPos.le
    have hsqrtProdSq : Real.sqrt (L * Real.log L) ^ 2 =
        L * Real.log L := Real.sq_sqrt hprodNonneg
    have hmul := mul_le_mul_of_nonneg_right hlogBound hlogPos.le
    nlinarith
  have hlinear : 4 * Real.log L ≤
      delta * Real.sqrt (L * Real.log L) := by
    have hleft : 0 ≤ 4 * Real.log L := mul_nonneg (by norm_num) hlogPos.le
    have hright : 0 ≤ delta * Real.sqrt (L * Real.log L) :=
      mul_nonneg hdelta.le (Real.sqrt_nonneg _)
    nlinarith
  calc
    Real.exp (-delta * Real.sqrt (L * Real.log L)) ≤
        Real.exp (-(4 * Real.log L)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = (L ^ 4)⁻¹ := by
      have hlogPow : Real.log (L ^ 4) = 4 * Real.log L := by
        exact Real.log_pow L 4
      rw [Real.exp_neg, ← hlogPow, Real.exp_log (pow_pos hLpos 4)]

/-- The internally chosen scales satisfy the hypothesis of the fourth-power
decay estimate. -/
theorem thirtyTwo_div_delta_sq_le_sqrt_logScale
    (counting : PNDCountingPackage) (k : Nat) :
    32 / avidonDelta counting ^ 2 ≤
      Real.sqrt (pndDyadicLogScale counting k) := by
  have hbase : 0 ≤ 32 / avidonDelta counting ^ 2 := by
    positivity
  apply (Real.le_sqrt hbase
    (le_of_lt (Real.exp_pos 1 |>.trans (exp_one_lt_pndDyadicLogScale counting k)))).2
  exact (le_max_left _ _).trans (pndDyadicTarget_lt_logScale counting k).le

/-- Avidon's exponential factor at every chosen dyadic endpoint has fourth
power logarithmic decay. -/
theorem pndDyadic_exp_decay (counting : PNDCountingPackage) (k : Nat) :
    Real.exp
      (-avidonDelta counting * Real.sqrt
        (pndDyadicLogScale counting k *
          Real.log (pndDyadicLogScale counting k))) ≤
      (pndDyadicLogScale counting k ^ 4)⁻¹ := by
  exact exp_neg_sqrt_log_le_inv_pow_four
    (avidonDelta_pos counting)
    (exp_one_lt_pndDyadicLogScale counting k)
    (thirtyTwo_div_delta_sq_le_sqrt_logScale counting k)

/-! ## Concrete dyadic blocks -/

/-- The exponent of the first shifted dyadic endpoint. -/
def pndDyadicBase (counting : PNDCountingPackage) : Nat :=
  pndDyadicShift counting + 1

/-- The block of `n` is its binary ceiling logarithm after removing the
initial shift. All smaller values are collected in block zero. -/
def pndDyadicBlockIndex (counting : PNDCountingPackage) (n : Nat) : Nat :=
  Nat.clog 2 n - pndDyadicBase counting

/-- The upper endpoint of shifted dyadic block `k`. -/
def pndDyadicBlockUpper (counting : PNDCountingPackage) (k : Nat) : Nat :=
  2 ^ (pndDyadicBase counting + k)

/-- The real logarithm of a dyadic endpoint is the chosen linear scale. -/
theorem log_pndDyadicBlockUpper (counting : PNDCountingPackage) (k : Nat) :
    Real.log (pndDyadicBlockUpper counting k : Real) =
      pndDyadicLogScale counting k := by
  rw [pndDyadicBlockUpper, Nat.cast_pow, Real.log_pow]
  simp only [pndDyadicBase, pndDyadicLogScale]
  push_cast
  ring

/-- Every value assigned to a block is at most its dyadic endpoint. -/
theorem le_pndDyadicBlockUpper_of_index (counting : PNDCountingPackage)
    {n k : Nat} (hindex : pndDyadicBlockIndex counting n = k) :
    n ≤ pndDyadicBlockUpper counting k := by
  have hclog : Nat.clog 2 n ≤ pndDyadicBase counting + k := by
    simp only [pndDyadicBlockIndex] at hindex
    omega
  exact (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hclog)

/-- Outside the initial block, the preceding dyadic endpoint is below every
member of the current block. -/
theorem pndDyadicBlockUpper_prev_lt (counting : PNDCountingPackage)
    {n k : Nat} (hk : 0 < k)
    (hindex : pndDyadicBlockIndex counting n = k) :
    2 ^ (pndDyadicShift counting + k) < n := by
  have hclog : Nat.clog 2 n = pndDyadicBase counting + k := by
    simp only [pndDyadicBlockIndex] at hindex
    omega
  apply (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp
  rw [hclog, pndDyadicBase]
  omega

/-- Every dyadic endpoint lies beyond the threshold in the counting package. -/
theorem pndDyadic_threshold_le_upper (counting : PNDCountingPackage) (k : Nat) :
    counting.threshold ≤ pndDyadicBlockUpper counting k := by
  have hthresholdShift : counting.threshold ≤ pndDyadicShift counting :=
    le_max_left _ _
  have hshiftPow : pndDyadicShift counting ≤
      2 ^ pndDyadicShift counting := by
    exact (show pndDyadicShift counting < 2 ^ pndDyadicShift counting from
      Nat.lt_two_pow_self).le
  have hpowMono : 2 ^ pndDyadicShift counting ≤
      pndDyadicBlockUpper counting k := by
    apply Nat.pow_le_pow_right (by norm_num : 0 < 2)
    simp only [pndDyadicBase]
    omega
  exact hthresholdShift.trans (hshiftPow.trans hpowMono)

/-- A pointwise weight bound for each shifted dyadic block. The initial block
uses a coarse finite bound; every later block includes reciprocal decay. -/
def pndDyadicPointBound (counting : PNDCountingPackage) (k : Nat) : Real :=
  if k = 0 then
    1 + pndDyadicLogScale counting k
  else
    2 * (1 + pndDyadicLogScale counting k) /
      (pndDyadicBlockUpper counting k : Real)

/-- The dyadic pointwise bounds are nonnegative. -/
theorem pndDyadicPointBound_nonneg (counting : PNDCountingPackage) (k : Nat) :
    0 ≤ pndDyadicPointBound counting k := by
  have hscale : 0 < pndDyadicLogScale counting k :=
    (Real.exp_pos 1).trans (exp_one_lt_pndDyadicLogScale counting k)
  simp only [pndDyadicPointBound]
  split <;> positivity

/-- The logarithm of a positive block member is at most the logarithmic scale
of its endpoint. -/
theorem log_natCast_le_pndDyadicLogScale_of_index
    (counting : PNDCountingPackage) {n k : Nat} (hn : 0 < n)
    (hindex : pndDyadicBlockIndex counting n = k) :
    Real.log (n : Real) ≤ pndDyadicLogScale counting k := by
  rw [← log_pndDyadicBlockUpper counting k]
  apply Real.log_le_log
  · exact_mod_cast hn
  · exact_mod_cast le_pndDyadicBlockUpper_of_index counting hindex

/-- The weight of a PND integer is at most the pointwise bound of its assigned
dyadic block. -/
theorem weightedPND_le_pndDyadicPointBound (counting : PNDCountingPackage)
    {n k : Nat} (hnPND : PND n)
    (hindex : pndDyadicBlockIndex counting n = k) :
    weightedPND n ≤ pndDyadicPointBound counting k := by
  have hn : 0 < n := hnPND.1.1
  have hnReal : (0 : Real) < n := by exact_mod_cast hn
  have hnOne : (1 : Real) ≤ n := by exact_mod_cast hn
  have hlogNonneg : 0 ≤ Real.log (n : Real) :=
    Real.log_nonneg hnOne
  have hlogLe : Real.log (n : Real) ≤
      pndDyadicLogScale counting k :=
    log_natCast_le_pndDyadicLogScale_of_index counting hn hindex
  have hnumNonneg : 0 ≤ 1 + Real.log (n : Real) := by positivity
  have hnumLe : 1 + Real.log (n : Real) ≤
      1 + pndDyadicLogScale counting k := by linarith
  rw [weightedPND, if_pos hnPND]
  by_cases hk : k = 0
  · rw [pndDyadicPointBound, if_pos hk]
    exact (div_le_self hnumNonneg hnOne).trans hnumLe
  · rw [pndDyadicPointBound, if_neg hk]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hlower : 2 ^ (pndDyadicShift counting + k) < n :=
      pndDyadicBlockUpper_prev_lt counting hkpos hindex
    have hupperEq : pndDyadicBlockUpper counting k =
        2 * 2 ^ (pndDyadicShift counting + k) := by
      rw [pndDyadicBlockUpper,
        show pndDyadicBase counting + k =
          (pndDyadicShift counting + k) + 1 by
            simp only [pndDyadicBase]
            omega,
        pow_succ]
      ring
    have hupperLe : pndDyadicBlockUpper counting k ≤ 2 * n := by
      rw [hupperEq]
      exact Nat.mul_le_mul_left 2 hlower.le
    have hupperPos : (0 : Real) < pndDyadicBlockUpper counting k := by
      rw [pndDyadicBlockUpper]
      exact_mod_cast (show 0 < 2 ^ (pndDyadicBase counting + k) from
        Nat.pow_pos (by norm_num : 0 < 2))
    have hinvBound : (1 : Real) / n ≤
        2 / (pndDyadicBlockUpper counting k : Real) := by
      apply (div_le_div_iff₀ hnReal hupperPos).2
      norm_num
      exact_mod_cast hupperLe
    calc
      (1 + Real.log (n : Real)) / (n : Real) =
          (1 + Real.log (n : Real)) * (1 / (n : Real)) := by ring
      _ ≤ (1 + pndDyadicLogScale counting k) *
          (2 / (pndDyadicBlockUpper counting k : Real)) := by
        exact mul_le_mul hnumLe hinvBound (by positivity)
          (hnumNonneg.trans hnumLe)
      _ = 2 * (1 + pndDyadicLogScale counting k) /
          (pndDyadicBlockUpper counting k : Real) := by ring

/-- Avidon's envelope at a dyadic endpoint, written in its logarithmic scale. -/
theorem avidonEnvelope_pndDyadicBlockUpper
    (counting : PNDCountingPackage) (k : Nat) :
    avidonEnvelope counting.epsilon (pndDyadicBlockUpper counting k) =
      (pndDyadicBlockUpper counting k : Real) *
        Real.exp
          (-avidonDelta counting *
            Real.sqrt
              (pndDyadicLogScale counting k *
                Real.log (pndDyadicLogScale counting k))) := by
  rw [avidonEnvelope, avidonDelta, log_pndDyadicBlockUpper]

/-- In every noninitial block, the endpoint in Avidon's envelope cancels the
reciprocal endpoint in the pointwise bound. -/
theorem pndDyadic_majorant_eq (counting : PNDCountingPackage) {k : Nat}
    (hk : k ≠ 0) :
    avidonEnvelope counting.epsilon (pndDyadicBlockUpper counting k) *
        pndDyadicPointBound counting k =
      2 * (1 + pndDyadicLogScale counting k) *
        Real.exp
          (-avidonDelta counting *
            Real.sqrt
              (pndDyadicLogScale counting k *
                Real.log (pndDyadicLogScale counting k))) := by
  rw [avidonEnvelope_pndDyadicBlockUpper, pndDyadicPointBound, if_neg hk]
  have hupper : (pndDyadicBlockUpper counting k : Real) ≠ 0 := by
    rw [pndDyadicBlockUpper]
    exact_mod_cast (show 2 ^ (pndDyadicBase counting + k) ≠ 0 from
      ne_of_gt (Nat.pow_pos (by norm_num : 0 < 2)))
  field_simp

/-- The numerical block majorant is bounded by the reciprocal cube of its
logarithmic scale. -/
theorem pndDyadic_majorant_le_inv_cube (counting : PNDCountingPackage)
    {k : Nat} (hk : k ≠ 0) :
    avidonEnvelope counting.epsilon (pndDyadicBlockUpper counting k) *
        pndDyadicPointBound counting k ≤
      4 / pndDyadicLogScale counting k ^ 3 := by
  let L := pndDyadicLogScale counting k
  have hLexp : Real.exp 1 < L := exp_one_lt_pndDyadicLogScale counting k
  have hLpos : 0 < L := (Real.exp_pos 1).trans hLexp
  have hLone : 1 ≤ L := by
    have : (1 : Real) < Real.exp 1 := by
      exact Real.one_lt_exp_iff.mpr (by norm_num)
    exact (this.trans hLexp).le
  have hdecay :
      Real.exp
          (-avidonDelta counting *
            Real.sqrt (L * Real.log L)) ≤
        (L ^ 4)⁻¹ := by
    exact pndDyadic_exp_decay counting k
  rw [pndDyadic_majorant_eq counting hk]
  change 2 * (1 + L) *
      Real.exp (-avidonDelta counting * Real.sqrt (L * Real.log L)) ≤
    4 / L ^ 3
  calc
    2 * (1 + L) *
        Real.exp (-avidonDelta counting * Real.sqrt (L * Real.log L)) ≤
        2 * (1 + L) * (L ^ 4)⁻¹ := by
      exact mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ ≤ 4 * L * (L ^ 4)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    _ = 4 / L ^ 3 := by
      field_simp

/-- A cubic p-series majorant normalized by `log 2`. -/
def pndDyadicCubicMajorant (k : Nat) : Real :=
  4 / (((k + 1 : Nat) : Real) * Real.log 2) ^ 3

/-- The logarithmic scale of block `k` dominates its unshifted positive
linear scale. -/
theorem pndDyadic_linearScale_le_logScale
    (counting : PNDCountingPackage) (k : Nat) :
    ((k + 1 : Nat) : Real) * Real.log 2 ≤
      pndDyadicLogScale counting k := by
  have hlogTwo : 0 ≤ Real.log 2 :=
    (Real.log_pos (by norm_num)).le
  apply mul_le_mul_of_nonneg_right _ hlogTwo
  exact_mod_cast (show k + 1 ≤ k + pndDyadicShift counting + 1 by omega)

/-- The reciprocal-cube scale bound is at most the normalized cubic
p-series term. -/
theorem inv_cube_logScale_le_pndDyadicCubicMajorant
    (counting : PNDCountingPackage) (k : Nat) :
    4 / pndDyadicLogScale counting k ^ 3 ≤
      pndDyadicCubicMajorant k := by
  have hlinearPos : 0 < ((k + 1 : Nat) : Real) * Real.log 2 := by
    positivity
  have hscalePos : 0 < pndDyadicLogScale counting k :=
    (Real.exp_pos 1).trans (exp_one_lt_pndDyadicLogScale counting k)
  apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hlinearPos 3)
  exact pow_le_pow_left₀ hlinearPos.le
    (pndDyadic_linearScale_le_logScale counting k) 3

/-- The normalized cubic majorant is summable. -/
theorem pndDyadicCubicMajorant_summable :
    Summable pndDyadicCubicMajorant := by
  have hp : Summable (fun n : Nat => (1 : Real) / (n : Real) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hpShift : Summable (fun k : Nat =>
      (1 : Real) / (((k + 1 : Nat) : Real) ^ 3)) := by
    exact (summable_nat_add_iff
      (f := fun n : Nat => (1 : Real) / (n : Real) ^ 3) 1).mpr hp
  refine (hpShift.mul_left (4 / Real.log 2 ^ 3)).congr ?_
  intro k
  simp only [pndDyadicCubicMajorant, mul_pow, div_eq_mul_inv,
    mul_inv_rev]
  ring

/-- The concrete envelope-times-point-bound majorants form a summable series. -/
theorem pndDyadic_majorant_summable (counting : PNDCountingPackage) :
    Summable fun k =>
      avidonEnvelope counting.epsilon (pndDyadicBlockUpper counting k) *
        pndDyadicPointBound counting k := by
  let f : Nat → Real := fun k =>
    avidonEnvelope counting.epsilon (pndDyadicBlockUpper counting k) *
      pndDyadicPointBound counting k
  have hcubicTail : Summable fun k => pndDyadicCubicMajorant (k + 1) :=
    (summable_nat_add_iff (f := pndDyadicCubicMajorant) 1).mpr
      pndDyadicCubicMajorant_summable
  have hfTail : Summable fun k => f (k + 1) := by
    apply hcubicTail.of_nonneg_of_le
    · intro k
      exact mul_nonneg
        (avidonEnvelope_nonneg counting.epsilon _)
        (pndDyadicPointBound_nonneg counting _)
    · intro k
      exact (pndDyadic_majorant_le_inv_cube counting (by omega)).trans
        (inv_cube_logScale_le_pndDyadicCubicMajorant counting (k + 1))
  exact (summable_nat_add_iff (f := f) 1).mp hfTail

/-- The concrete shifted dyadic package extracted from a PND counting
estimate. -/
def pndDyadicBlocks (counting : PNDCountingPackage) :
    PNDExponentialBlockPackage counting where
  blockIndex := pndDyadicBlockIndex counting
  blockUpper := pndDyadicBlockUpper counting
  pointBound := pndDyadicPointBound counting
  upper_after_threshold := pndDyadic_threshold_le_upper counting
  member_le_upper := fun _ _ hindex =>
    le_pndDyadicBlockUpper_of_index counting hindex
  pointBound_nonneg := pndDyadicPointBound_nonneg counting
  weighted_le_pointBound := fun _ _ hn hindex =>
    weightedPND_le_pndDyadicPointBound counting hn hindex
  majorant_summable := pndDyadic_majorant_summable counting

/-- A PND counting package alone implies the weighted PND summability used in
the root summation. -/
theorem weightedPND_summable_of_counting (counting : PNDCountingPackage) :
    Summable weightedPND :=
  (pndDyadicBlocks counting).weightedPND_summable counting

end

end LeanProofs.E469.Main
