-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/TreeInstantiation.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.FinitePrefixClosure
import LeanProofs.E469.Main.PrimeWords

/-!
# Prefix-tree instantiation

This module packages uniform `Admissible` proofs on finite prefix closures and
passes their finite terminal bounds to the artificial-frontier summability
theorem.
-/

namespace LeanProofs.E469.Main

open scoped BigOperators

noncomputable section

/-- Data connecting an indexed prefix-free terminal family to the generic
finite prefix-tree Bellman induction. -/
structure PrefixClosureModel (ι α : Type*) [DecidableEq ι] [DecidableEq α] where
  word : ι → List α
  word_injective : Function.Injective word
  word_prefixFree : ∀ i j, word i <+: word j → word i = word j
  edgeWeight : List α → α → ℝ
  terminalCharge : List α → ℝ
  budget : List α → ℝ
  edgeWeight_nonneg : ∀ pre a, 0 ≤ edgeWeight pre a
  admissible : ∀ terminals : Finset ι,
    PrefixTree.Admissible edgeWeight terminalCharge budget []
      (PrefixTree.prefixTrie (terminals.image word))

namespace PrefixClosureModel

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- The terminal potential attached to one indexed terminal word. -/
def terminalPotential (model : PrefixClosureModel ι α) (i : ι) : ℝ :=
  PrefixTree.pathWeight model.edgeWeight [] (model.word i) *
    model.terminalCharge (model.word i)

/-- Every finite image of the indexed family is prefix-free. -/
theorem image_prefixFree (model : PrefixClosureModel ι α)
    (terminals : Finset ι) :
    PrefixTree.IsPrefixFree (terminals.image model.word) := by
  intro u hu v hv huv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  exact model.word_prefixFree i j huv

/-- The Bellman induction on each finite prefix closure gives one uniform
bound for every finite indexed terminal subfamily. -/
theorem finiteTerminalPotential_bound (model : PrefixClosureModel ι α)
    (terminals : Finset ι) :
    ∑ i ∈ terminals, model.terminalPotential i ≤ model.budget [] := by
  have hbound := PrefixTree.sum_prefixFree_le_budget
    model.edgeWeight model.terminalCharge model.budget []
    (model.image_prefixFree terminals) model.edgeWeight_nonneg
    (model.admissible terminals)
  have hsum :
      (∑ word ∈ terminals.image model.word,
        PrefixTree.pathWeight model.edgeWeight [] word *
          model.terminalCharge word) =
      ∑ i ∈ terminals,
        PrefixTree.pathWeight model.edgeWeight [] (model.word i) *
          model.terminalCharge (model.word i) := by
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact model.word_injective hij
  simp only [List.nil_append] at hbound
  rw [hsum] at hbound
  simpa only [terminalPotential] using hbound

/-- Package a prefix-closure model and a terminal lower bound as an
`ArtificialFrontierModel`. -/
def toArtificialFrontierModel (model : PrefixClosureModel ι α)
    (reciprocal : ι → ℝ) (terminalLowerBound : ℝ)
    (hlower_pos : 0 < terminalLowerBound)
    (hreciprocal : ∀ i, 0 ≤ reciprocal i)
    (hlower : ∀ i,
      terminalLowerBound * reciprocal i ≤ model.terminalPotential i) :
    ArtificialFrontierModel ι where
  reciprocal := reciprocal
  terminalPotential := model.terminalPotential
  terminalLowerBound := terminalLowerBound
  rootCost := model.budget []
  terminalLowerBound_pos := hlower_pos
  reciprocal_nonneg := hreciprocal
  terminalPotential_lower := hlower
  finitePotential_bound := model.finiteTerminalPotential_bound

/-- Countable summability and the root-cost bound obtained from uniform
finite prefix-closure admissibility. -/
theorem artificialFrontierTree_of_prefixClosure
    (model : PrefixClosureModel ι α)
    (reciprocal : ι → ℝ) (terminalLowerBound : ℝ)
    (hlower_pos : 0 < terminalLowerBound)
    (hreciprocal : ∀ i, 0 ≤ reciprocal i)
    (hlower : ∀ i,
      terminalLowerBound * reciprocal i ≤ model.terminalPotential i) :
    Summable reciprocal ∧
      ∑' i, reciprocal i ≤ model.budget [] / terminalLowerBound := by
  exact artificialFrontierTree
    (model.toArtificialFrontierModel reciprocal terminalLowerBound
      hlower_pos hreciprocal hlower)

end PrefixClosureModel

/-- Prime-word specialization of the finite prefix-tree bound. -/
theorem primeWord_sum_le_budget
    (terminalCharge budget : List ℕ → ℝ) (words : Finset (List ℕ))
    (hfree : PrefixTree.IsPrefixFree words)
    (hadmissible : PrefixTree.Admissible reciprocalPrimeEdgeWeight
      terminalCharge budget [] (PrefixTree.prefixTrie words)) :
    (∑ word ∈ words,
      (((word.prod : ℕ) : ℝ)⁻¹ * terminalCharge word)) ≤ budget [] := by
  have hbound := PrefixTree.sum_prefixFree_le_budget
    reciprocalPrimeEdgeWeight terminalCharge budget [] hfree
    (by
      intro pre p
      exact inv_nonneg.mpr (Nat.cast_nonneg p))
    hadmissible
  simpa only [pathWeight_eq_inverse_prod, List.nil_append] using hbound

/-- Prime-word form of the Section 7 monotone-limit conclusion. A uniform
positive terminal charge converts the potential bound into summability of the
reciprocals of the prime-word products. -/
theorem reciprocalPrimeProduct_summable_of_prefixClosure
    {ι : Type*} [DecidableEq ι]
    (model : PrefixClosureModel ι ℕ)
    (hprime : model.edgeWeight = reciprocalPrimeEdgeWeight)
    (terminalLowerBound : ℝ) (hlower_pos : 0 < terminalLowerBound)
    (hcharge : ∀ i,
      terminalLowerBound ≤ model.terminalCharge (model.word i)) :
    Summable (fun i => (((model.word i).prod : ℕ) : ℝ)⁻¹) ∧
      ∑' i, (((model.word i).prod : ℕ) : ℝ)⁻¹ ≤
        model.budget [] / terminalLowerBound := by
  refine model.artificialFrontierTree_of_prefixClosure
    (fun i => (((model.word i).prod : ℕ) : ℝ)⁻¹)
    terminalLowerBound hlower_pos ?_ ?_
  · intro i
    exact inv_nonneg.mpr (Nat.cast_nonneg ((model.word i).prod))
  · intro i
    change terminalLowerBound * (((model.word i).prod : ℕ) : ℝ)⁻¹ ≤
      PrefixTree.pathWeight model.edgeWeight [] (model.word i) *
        model.terminalCharge (model.word i)
    rw [hprime, pathWeight_eq_inverse_prod]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hcharge i)
        (inv_nonneg.mpr (Nat.cast_nonneg ((model.word i).prod)))

end

end LeanProofs.E469.Main
