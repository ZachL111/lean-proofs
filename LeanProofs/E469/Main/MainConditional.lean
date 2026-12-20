-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/MainConditional.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PNDBlocks
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Conditional main theorem

This module fixes the exact reciprocal sequence from the theorem statement and
splits it into the direct PND and decorated non-PND contributions. Later
modules discharge the two contribution packages.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The set of primitive semiperfect positive integers. Positivity is already
part of `Semiperfect`. -/
def primitiveSemiperfectSet : Set ℕ := {n | PrimitiveSemiperfect n}

/-- The reciprocal sequence from the main theorem, extended by zero away from
primitive semiperfect integers. -/
def primitiveSemiperfectReciprocal : ℕ → ℝ :=
  primitiveSemiperfectSet.indicator fun n => (n : ℝ)⁻¹

/-- The direct PND part of the reciprocal sequence. -/
def pndPrimitiveReciprocal : ℕ → ℝ := by
  classical
  exact fun n => if PrimitiveSemiperfect n ∧ PND n then (n : ℝ)⁻¹ else 0

/-- The non-PND part assigned to decorated roots. -/
def decoratedPrimitiveReciprocal : ℕ → ℝ := by
  classical
  exact fun n => if PrimitiveSemiperfect n ∧ ¬PND n then (n : ℝ)⁻¹ else 0

/-- The two arithmetic branches partition the target sequence exactly. -/
theorem primitiveSemiperfectReciprocal_eq_parts (n : ℕ) :
    primitiveSemiperfectReciprocal n =
      pndPrimitiveReciprocal n + decoratedPrimitiveReciprocal n := by
  by_cases hprimitive : PrimitiveSemiperfect n
  · by_cases hpnd : PND n
    · simp [primitiveSemiperfectReciprocal, primitiveSemiperfectSet,
        pndPrimitiveReciprocal, decoratedPrimitiveReciprocal, hprimitive, hpnd]
    · simp [primitiveSemiperfectReciprocal, primitiveSemiperfectSet,
        pndPrimitiveReciprocal, decoratedPrimitiveReciprocal, hprimitive, hpnd]
  · simp [primitiveSemiperfectReciprocal, primitiveSemiperfectSet,
      pndPrimitiveReciprocal, decoratedPrimitiveReciprocal, hprimitive]

/-- Explicit hypothesis package for the direct PND contribution. -/
structure PNDContributionPackage : Prop where
  summable : Summable pndPrimitiveReciprocal

/-- Explicit hypothesis package for the decorated non-PND contribution. -/
structure DecoratedContributionPackage : Prop where
  summable : Summable decoratedPrimitiveReciprocal

/-- The direct primitive-PND sequence is nonnegative. -/
theorem pndPrimitiveReciprocal_nonneg (n : ℕ) :
    0 ≤ pndPrimitiveReciprocal n := by
  classical
  simp only [pndPrimitiveReciprocal]
  split_ifs <;> positivity

/-- The direct primitive-PND sequence is a subseries of the full PND
reciprocal sequence. -/
theorem pndPrimitiveReciprocal_le_reciprocalPND (n : ℕ) :
    pndPrimitiveReciprocal n ≤ reciprocalPND n := by
  classical
  by_cases hprimitive : PrimitiveSemiperfect n
  · by_cases hpnd : PND n
    · simp [pndPrimitiveReciprocal, reciprocalPND, hprimitive, hpnd]
    · simp [pndPrimitiveReciprocal, reciprocalPND, hprimitive, hpnd]
  · by_cases hpnd : PND n
    · simp [pndPrimitiveReciprocal, reciprocalPND, hprimitive, hpnd]
    · simp [pndPrimitiveReciprocal, reciprocalPND, hprimitive, hpnd]

/-- Weighted PND summability discharges the direct contribution package. -/
def PNDContributionPackage.ofWeightedPND
    (hweighted : Summable weightedPND) : PNDContributionPackage where
  summable :=
    (reciprocalPND_summable_of_weighted hweighted).of_nonneg_of_le
      pndPrimitiveReciprocal_nonneg pndPrimitiveReciprocal_le_reciprocalPND

/-- An Avidon counting package and its verified block construction discharge
the direct contribution package. -/
def PNDContributionPackage.ofCounting
    (counting : PNDCountingPackage)
    (blocks : PNDExponentialBlockPackage counting) : PNDContributionPackage :=
  PNDContributionPackage.ofWeightedPND (blocks.weightedPND_summable counting)

/-- Avidon's counting estimate alone discharges the direct PND contribution;
the dyadic block construction is internal. -/
def PNDContributionPackage.ofCountingEstimate
    (counting : PNDCountingPackage) : PNDContributionPackage :=
  PNDContributionPackage.ofWeightedPND
    (weightedPND_summable_of_counting counting)

/-- Summability of the two exhaustive contributions proves summability of the
target sequence on natural numbers. -/
theorem primitiveSemiperfectReciprocal_summable
    (hPND : PNDContributionPackage)
    (hDecorated : DecoratedContributionPackage) :
    Summable primitiveSemiperfectReciprocal := by
  apply (hPND.summable.add hDecorated.summable).congr
  intro n
  exact (primitiveSemiperfectReciprocal_eq_parts n).symm

/-- The indicator formulation is equivalent to summability on the subtype in
the theorem statement. -/
theorem primitiveSemiperfectSubtype_summable_iff :
    Summable (fun n : {n : ℕ // PrimitiveSemiperfect n} => ((n.1 : ℝ)⁻¹)) ↔
      Summable primitiveSemiperfectReciprocal := by
  change
    Summable ((fun n : ℕ => (n : ℝ)⁻¹) ∘
      (Subtype.val : primitiveSemiperfectSet → ℕ)) ↔
      Summable (primitiveSemiperfectSet.indicator fun n : ℕ => (n : ℝ)⁻¹)
  exact summable_subtype_iff_indicator

/-- Conditional form of the main theorem with every remaining global input
visible in the theorem signature. -/
theorem main_of_contribution_packages
    (hPND : PNDContributionPackage)
    (hDecorated : DecoratedContributionPackage) :
    Summable (fun n : {n : ℕ // PrimitiveSemiperfect n} => ((n.1 : ℝ)⁻¹)) :=
  primitiveSemiperfectSubtype_summable_iff.mpr
    (primitiveSemiperfectReciprocal_summable hPND hDecorated)

/-- The final theorem boundary after the internal dyadic construction: only
the cited PND counting estimate and the decorated contribution remain. -/
theorem main_of_counting_estimate
    (counting : PNDCountingPackage)
    (hDecorated : DecoratedContributionPackage) :
    Summable (fun n : {n : ℕ // PrimitiveSemiperfect n} => ((n.1 : ℝ)⁻¹)) :=
  main_of_contribution_packages
    (PNDContributionPackage.ofCountingEstimate counting) hDecorated

end

end LeanProofs.E469.Main
