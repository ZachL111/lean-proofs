-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ArtificialFrontier.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Artificial-frontier terminal mass

The finite tree argument supplies a uniform bound for every finite terminal
subfamily. The results below perform the countable monotone limit used in
Section 7 without invoking probability or martingale infrastructure.
-/

namespace LeanProofs.E469.Main

/-- Data needed after the finite Bellman induction for an artificial-frontier
terminal family. Every field is a proved obligation supplied by the arithmetic
tree construction. -/
structure ArtificialFrontierModel (ι : Type*) where
  reciprocal : ι → ℝ
  terminalPotential : ι → ℝ
  terminalLowerBound : ℝ
  rootCost : ℝ
  terminalLowerBound_pos : 0 < terminalLowerBound
  reciprocal_nonneg : ∀ i, 0 ≤ reciprocal i
  terminalPotential_lower : ∀ i,
    terminalLowerBound * reciprocal i ≤ terminalPotential i
  finitePotential_bound : ∀ terminals : Finset ι,
    ∑ i ∈ terminals, terminalPotential i ≤ rootCost

/-- Uniform finite terminal bounds imply summability of a nonnegative terminal
weight family. -/
theorem terminalWeight_summable_of_finite_bounds {ι : Type*}
    (weight : ι → ℝ) (rootCost : ℝ)
    (hweight : ∀ i, 0 ≤ weight i)
    (hfinite : ∀ terminals : Finset ι, ∑ i ∈ terminals, weight i ≤ rootCost) :
    Summable weight :=
  summable_of_sum_le hweight hfinite

/-- The countable terminal mass is bounded by the same root cost as every
finite terminal subfamily. -/
theorem terminalWeight_tsum_le_of_finite_bounds {ι : Type*}
    (weight : ι → ℝ) (rootCost : ℝ)
    (hweight : ∀ i, 0 ≤ weight i)
    (hfinite : ∀ terminals : Finset ι, ∑ i ∈ terminals, weight i ≤ rootCost) :
    ∑' i, weight i ≤ rootCost :=
  Real.tsum_le_of_sum_le hweight hfinite

/-- A positive terminal potential lower bound converts a potential-mass bound
into the unweighted reciprocal mass bound used in equation (7.1). -/
theorem reciprocalMass_le_of_terminalPotential
    {ι : Type*} {reciprocal potential : ι → ℝ} {c rootCost : ℝ}
    (hc : 0 < c) (hreciprocal : ∀ i, 0 ≤ reciprocal i)
    (hterminal : ∀ i, c * reciprocal i ≤ potential i)
    (hpotential : ∀ terminals : Finset ι,
      ∑ i ∈ terminals, potential i ≤ rootCost) :
    ∑' i, reciprocal i ≤ rootCost / c := by
  have hfinite : ∀ terminals : Finset ι,
      ∑ i ∈ terminals, reciprocal i ≤ rootCost / c := by
    intro terminals
    apply (le_div_iff₀ hc).2
    calc
      (∑ i ∈ terminals, reciprocal i) * c =
          ∑ i ∈ terminals, reciprocal i * c := by
            rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ terminals, potential i := by
        exact Finset.sum_le_sum fun i _ => by
          simpa [mul_comm] using hterminal i
      _ ≤ rootCost := hpotential terminals
  exact Real.tsum_le_of_sum_le hreciprocal hfinite

/-- Conditional artificial-frontier tree theorem. Once the finite arithmetic
tree supplies an `ArtificialFrontierModel`, the countable reciprocal terminal
family is summable and has the claimed uniform bound. -/
theorem artificialFrontierTree {ι : Type*} (model : ArtificialFrontierModel ι) :
    Summable model.reciprocal ∧
      ∑' i, model.reciprocal i ≤
        model.rootCost / model.terminalLowerBound := by
  have hfinite : ∀ terminals : Finset ι,
      ∑ i ∈ terminals, model.reciprocal i ≤
        model.rootCost / model.terminalLowerBound := by
    intro terminals
    apply (le_div_iff₀ model.terminalLowerBound_pos).2
    calc
      (∑ i ∈ terminals, model.reciprocal i) * model.terminalLowerBound =
          ∑ i ∈ terminals,
            model.reciprocal i * model.terminalLowerBound := by
              rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ terminals, model.terminalPotential i := by
        exact Finset.sum_le_sum fun i _ => by
          simpa [mul_comm] using model.terminalPotential_lower i
      _ ≤ model.rootCost := model.finitePotential_bound terminals
  exact ⟨summable_of_sum_le model.reciprocal_nonneg hfinite,
    Real.tsum_le_of_sum_le model.reciprocal_nonneg hfinite⟩

end LeanProofs.E469.Main
