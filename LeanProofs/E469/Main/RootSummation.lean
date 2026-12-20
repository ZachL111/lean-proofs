-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/RootSummation.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.Decoration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summing the decorated roots

This module formalizes the finite overlap-factor identities and the abstract
block argument used in Section 9. Avidon's counting estimate is exposed as an
explicit package. No external counting theorem is introduced as an unproved
declaration.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

local instance rootSummationDecidablePND : DecidablePred PND :=
  Classical.decPred PND

/-! ## The PND counting input -/

/-- The number of primitive nondeficient integers at or below `x`. -/
def pndCountThrough (x : Nat) : Nat :=
  ((Finset.range (x + 1)).filter PND).card

/-- A finite collection of PND integers bounded by `x` has cardinality at
most `pndCountThrough x`. -/
theorem pndFiltered_card_le_countThrough {s : Finset Nat} {x : Nat}
    (hbound : ∀ n ∈ s, n ≤ x) :
    (s.filter PND).card ≤ pndCountThrough x := by
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hbound n hn.1)), hn.2⟩

/-- The right side of Avidon's PND counting estimate for a fixed epsilon. -/
def avidonEnvelope (epsilon : Real) (x : Nat) : Real :=
  (x : Real) * Real.exp
    (-(1 - epsilon) *
      Real.sqrt (Real.log (x : Real) * Real.log (Real.log (x : Real))))

/-- The external PND counting input in the exact form needed by Section 9. -/
structure PNDCountingPackage where
  epsilon : Real
  threshold : Nat
  epsilon_pos : 0 < epsilon
  epsilon_lt_one : epsilon < 1
  threshold_ge_three : 3 ≤ threshold
  avidon : ∀ x : Nat, threshold ≤ x →
    (pndCountThrough x : Real) ≤ avidonEnvelope epsilon x

/-- Avidon's envelope is nonnegative. -/
theorem avidonEnvelope_nonneg (epsilon : Real) (x : Nat) :
    0 ≤ avidonEnvelope epsilon x := by
  exact mul_nonneg (Nat.cast_nonneg x) (Real.exp_pos _).le

/-! ## Abstract exponential blocks -/

/-- Nonnegative bounds on every finite block imply summability when the block
majorants form a summable series. -/
theorem summable_of_block_bounds {f majorant : Nat → Real}
    (blockIndex : Nat → Nat)
    (hf : ∀ n, 0 ≤ f n)
    (hmajorant : ∀ k, 0 ≤ majorant k)
    (hmajorantSum : Summable majorant)
    (hblock : ∀ k (s : Finset Nat),
      (∀ n ∈ s, blockIndex n = k) → s.sum f ≤ majorant k) :
    Summable f := by
  apply summable_of_sum_le hf
  intro s
  calc
    s.sum f =
        ∑ k ∈ s.image blockIndex,
          ∑ n ∈ s with blockIndex n = k, f n := by
            symm
            exact Finset.sum_fiberwise_of_maps_to
              (fun n hn => Finset.mem_image_of_mem blockIndex hn) f
    _ ≤ ∑ k ∈ s.image blockIndex, majorant k := by
      exact Finset.sum_le_sum fun k _ =>
        hblock k (s.filter fun n => blockIndex n = k) (by simp)
    _ ≤ ∑' k, majorant k := by
      exact hmajorantSum.sum_le_tsum (s.image blockIndex)
        (fun k _ => hmajorant k)

/-- The PND weight appearing in equation (9.5). -/
def weightedPND (n : Nat) : Real :=
  if PND n then (1 + Real.log (n : Real)) / (n : Real) else 0

/-- The weighted PND function is nonnegative. -/
theorem weightedPND_nonneg (n : Nat) : 0 ≤ weightedPND n := by
  by_cases hn : PND n
  · have hnpos : 0 < n := hn.1.1
    have hone : (1 : Real) ≤ (n : Real) := by exact_mod_cast hnpos
    have hlog : 0 ≤ Real.log (n : Real) := Real.log_nonneg hone
    simp only [weightedPND, if_pos hn]
    exact div_nonneg (add_nonneg zero_le_one hlog) (Nat.cast_nonneg n)
  · simp [weightedPND, hn]

/-- Data certifying the exponential-block consequence of an Avidon counting
package. The intended block is `exp k < n ≤ exp (k + 1)`. The final field is
the elementary summability check for the resulting numerical majorants. -/
structure PNDExponentialBlockPackage (counting : PNDCountingPackage) where
  blockIndex : Nat → Nat
  blockUpper : Nat → Nat
  pointBound : Nat → Real
  upper_after_threshold : ∀ k, counting.threshold ≤ blockUpper k
  member_le_upper : ∀ n k, blockIndex n = k → n ≤ blockUpper k
  pointBound_nonneg : ∀ k, 0 ≤ pointBound k
  weighted_le_pointBound : ∀ n k, PND n → blockIndex n = k →
    weightedPND n ≤ pointBound k
  majorant_summable : Summable fun k =>
    avidonEnvelope counting.epsilon (blockUpper k) * pointBound k

namespace PNDExponentialBlockPackage

/-- The sum over any finite part of one PND block is bounded by the Avidon
counting envelope times the pointwise weight bound. -/
theorem block_sum_le (counting : PNDCountingPackage)
    (blocks : PNDExponentialBlockPackage counting) (k : Nat)
    (s : Finset Nat) (hindex : ∀ n ∈ s, blocks.blockIndex n = k) :
    s.sum weightedPND ≤
      avidonEnvelope counting.epsilon (blocks.blockUpper k) *
        blocks.pointBound k := by
  classical
  have hfilter : (s.filter PND).sum weightedPND = s.sum weightedPND := by
    apply Finset.sum_filter_of_ne
    intro n _ hnzero
    by_contra hnot
    exact hnzero (by simp [weightedPND, hnot])
  have hcardNat :
      (s.filter PND).card ≤ pndCountThrough (blocks.blockUpper k) := by
    apply pndFiltered_card_le_countThrough
    intro n hn
    exact blocks.member_le_upper n k (hindex n hn)
  have hcardReal : ((s.filter PND).card : Real) ≤
      avidonEnvelope counting.epsilon (blocks.blockUpper k) := by
    calc
      ((s.filter PND).card : Real) ≤
          (pndCountThrough (blocks.blockUpper k) : Real) := by
            exact_mod_cast hcardNat
      _ ≤ avidonEnvelope counting.epsilon (blocks.blockUpper k) :=
        counting.avidon _ (blocks.upper_after_threshold k)
  calc
    s.sum weightedPND = (s.filter PND).sum weightedPND := hfilter.symm
    _ ≤ (s.filter PND).card • blocks.pointBound k := by
      exact Finset.sum_le_card_nsmul _ _ _ fun n hn => by
        have hnData := Finset.mem_filter.mp hn
        exact blocks.weighted_le_pointBound n k hnData.2
          (hindex n hnData.1)
    _ = ((s.filter PND).card : Real) * blocks.pointBound k := by
      simp [nsmul_eq_mul]
    _ ≤ avidonEnvelope counting.epsilon (blocks.blockUpper k) *
        blocks.pointBound k :=
      mul_le_mul_of_nonneg_right hcardReal (blocks.pointBound_nonneg k)

/-- An Avidon package together with valid exponential block bounds proves the
weighted PND summability required by equation (9.5). -/
theorem weightedPND_summable (counting : PNDCountingPackage)
    (blocks : PNDExponentialBlockPackage counting) :
    Summable weightedPND := by
  apply summable_of_block_bounds blocks.blockIndex weightedPND_nonneg
    (fun k => mul_nonneg
      (avidonEnvelope_nonneg counting.epsilon (blocks.blockUpper k))
      (blocks.pointBound_nonneg k))
    blocks.majorant_summable
  intro k s hs
  exact block_sum_le counting blocks k s hs

end PNDExponentialBlockPackage

/-- The reciprocal indicator of the PND family. -/
def reciprocalPND (n : Nat) : Real :=
  if PND n then ((n : Real)⁻¹) else 0

/-- The PND reciprocal indicator is nonnegative. -/
theorem reciprocalPND_nonneg (n : Nat) : 0 ≤ reciprocalPND n := by
  by_cases hn : PND n
  · simp [reciprocalPND, hn]
  · simp [reciprocalPND, hn]

/-- The reciprocal PND weight is bounded by the logarithmically weighted PND
function. -/
theorem reciprocalPND_le_weightedPND (n : Nat) :
    reciprocalPND n ≤ weightedPND n := by
  by_cases hn : PND n
  · have hnpos : 0 < n := hn.1.1
    have hnposReal : (0 : Real) < (n : Real) := by exact_mod_cast hnpos
    have hone : (1 : Real) ≤ (n : Real) := by exact_mod_cast hnpos
    have hlog : 0 ≤ Real.log (n : Real) := Real.log_nonneg hone
    simp only [reciprocalPND, weightedPND, if_pos hn, inv_eq_one_div]
    exact (div_le_div_iff_of_pos_right hnposReal).2 (by linarith)
  · simp [reciprocalPND, weightedPND, hn]

/-- Weighted PND summability also gives the direct reciprocal PND
summability used for the direct family. -/
theorem reciprocalPND_summable_of_weighted (hweighted : Summable weightedPND) :
    Summable reciprocalPND :=
  hweighted.of_nonneg_of_le reciprocalPND_nonneg reciprocalPND_le_weightedPND

/-! ## Finite overlap-factor sums -/

/-- The integer selected by a subset of prime factors. -/
def overlapChoiceValue (t : Finset Nat) : Nat :=
  t.prod id

/-- The finite reciprocal sum over all subset choices of prime factors of
`w`. These choices are the divisors of the squarefree radical of `w`. -/
def overlapReciprocalSum (w : Nat) : Real :=
  w.primeFactors.powerset.sum fun t => ((overlapChoiceValue t : Nat) : Real)⁻¹

/-- Exact finite product identity for the overlap reciprocal sum, corresponding
to equation (9.1). -/
theorem overlapReciprocalSum_eq_prod (w : Nat) :
    overlapReciprocalSum w =
      w.primeFactors.prod fun p => 1 + ((p : Real)⁻¹) := by
  rw [overlapReciprocalSum, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro t _
  simp [overlapChoiceValue, Nat.cast_prod]

/-- Every subset choice divides the original integer. -/
theorem overlapChoiceValue_dvd {w : Nat} {t : Finset Nat}
    (ht : t ⊆ w.primeFactors) : overlapChoiceValue t ∣ w := by
  have hrad : overlapChoiceValue t ∣ overlapChoiceValue w.primeFactors := by
    exact Finset.prod_dvd_prod_of_subset t w.primeFactors id ht
  exact hrad.trans (by simpa [overlapChoiceValue] using Nat.prod_primeFactors_dvd w)

/-- The finite logarithmic overlap sum. -/
def overlapLogSum (w : Nat) : Real :=
  w.primeFactors.powerset.sum fun t =>
    Real.log ((overlapChoiceValue t : Nat) : Real) *
      (((overlapChoiceValue t : Nat) : Real)⁻¹)

/-- The logarithmic overlap sum is at most `log w` times the reciprocal
overlap sum. -/
theorem overlapLogSum_le_log_mul (w : Nat) (hw : 0 < w) :
    overlapLogSum w ≤ Real.log (w : Real) * overlapReciprocalSum w := by
  rw [overlapLogSum, overlapReciprocalSum]
  calc
    w.primeFactors.powerset.sum (fun t =>
        Real.log ((overlapChoiceValue t : Nat) : Real) *
          (((overlapChoiceValue t : Nat) : Real)⁻¹)) ≤
        w.primeFactors.powerset.sum (fun t =>
          Real.log (w : Real) *
            (((overlapChoiceValue t : Nat) : Real)⁻¹)) := by
      apply Finset.sum_le_sum
      intro t ht
      have htSub : t ⊆ w.primeFactors := Finset.mem_powerset.mp ht
      have hdvd : overlapChoiceValue t ∣ w := overlapChoiceValue_dvd htSub
      have htpos : 0 < overlapChoiceValue t := Nat.pos_of_dvd_of_pos hdvd hw
      have htle : overlapChoiceValue t ≤ w := Nat.le_of_dvd hw hdvd
      have hlog :
          Real.log ((overlapChoiceValue t : Nat) : Real) ≤ Real.log (w : Real) := by
        apply Real.log_le_log
        · exact_mod_cast htpos
        · exact_mod_cast htle
      exact mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = Real.log (w : Real) *
        w.primeFactors.powerset.sum (fun t =>
          (((overlapChoiceValue t : Nat) : Real)⁻¹)) := by
      rw [Finset.mul_sum]

/-- A reciprocal overlap bound of three gives the logarithmic bound used in
equation (9.2). -/
theorem overlapLogSum_le_three_log (w : Nat) (hw : 0 < w)
    (hreciprocal : overlapReciprocalSum w ≤ 3) :
    overlapLogSum w ≤ 3 * Real.log (w : Real) := by
  calc
    overlapLogSum w ≤ Real.log (w : Real) * overlapReciprocalSum w :=
      overlapLogSum_le_log_mul w hw
    _ ≤ Real.log (w : Real) * 3 := by
      apply mul_le_mul_of_nonneg_left hreciprocal
      apply Real.log_nonneg
      exact_mod_cast hw
    _ = 3 * Real.log (w : Real) := by ring

/-! ## Powerful-number logarithmic moments -/

local instance rootSummationDecidablePowerful : DecidablePred Powerful :=
  Classical.decPred Powerful

/-- The Dirichlet weight of the powerful family at exponent `s`. -/
def powerfulDirichletWeight (s : Real) (n : Nat) : Real :=
  if Powerful n then (n : Real) ^ (-s) else 0

/-- The reciprocal logarithmic moment of order `j` on powerful numbers. -/
def powerfulLogMoment (j : Nat) (n : Nat) : Real :=
  if Powerful n then
    (1 + Real.log (n : Real)) ^ j / (n : Real)
  else 0

/-- Powerful Dirichlet weights are nonnegative. -/
theorem powerfulDirichletWeight_nonneg (s : Real) (n : Nat) :
    0 ≤ powerfulDirichletWeight s n := by
  by_cases hn : Powerful n
  · simp only [powerfulDirichletWeight, if_pos hn]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · simp [powerfulDirichletWeight, hn]

/-- Powerful reciprocal logarithmic moments are nonnegative. -/
theorem powerfulLogMoment_nonneg (j : Nat) (n : Nat) :
    0 ≤ powerfulLogMoment j n := by
  by_cases hn : Powerful n
  · have hlog : 0 ≤ Real.log (n : Real) := Real.log_natCast_nonneg n
    simp only [powerfulLogMoment, if_pos hn]
    exact div_nonneg (pow_nonneg (add_nonneg zero_le_one hlog) _)
      (Nat.cast_nonneg n)
  · simp [powerfulLogMoment, hn]

/-- A Dirichlet-series estimate and the standard pointwise logarithm-power
comparison imply summability of a powerful-number logarithmic moment. -/
theorem powerfulLogMoment_summable_of_comparison (j : Nat) (s C : Real)
    (hdirichlet : Summable (powerfulDirichletWeight s))
    (hcomparison : ∀ n,
      powerfulLogMoment j n ≤ C * powerfulDirichletWeight s n) :
    Summable (powerfulLogMoment j) := by
  have hmajorant : Summable fun n => C * powerfulDirichletWeight s n :=
    hdirichlet.mul_left C
  exact hmajorant.of_nonneg_of_le (powerfulLogMoment_nonneg j) hcomparison

end

end LeanProofs.E469.Main
