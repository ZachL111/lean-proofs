-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PrimeWords.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.Definitions
import LeanProofs.E469.Main.PrimeTree
import Mathlib.Data.List.Infix
import Mathlib.Data.Real.Basic

/-!
# Prime words and arithmetic frontiers

This module connects the generic finite prefix tree to the prime decorations
used in Sections 7 and 8. Prime words are strictly increasing lists of primes
above an artificial frontier. Their path weight is exactly the reciprocal of
their product.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- An arithmetic state retains the integer, its weirdness proof, and the
artificial prime frontier. -/
structure ArithmeticState where
  n : ℕ
  weird : Weird n
  frontier : ℕ

/-- A prime is eligible at a state if it is new, coprime to the current
integer, and above the artificial frontier. -/
def ArithmeticState.EligiblePrime (state : ArithmeticState) (p : ℕ) : Prop :=
  p.Prime ∧ state.frontier < p ∧ ¬p ∣ state.n

/-- A strictly increasing word of primes above a fixed frontier. -/
def IsPrimeWordAbove (frontier : ℕ) (word : List ℕ) : Prop :=
  word.Pairwise (· < ·) ∧ ∀ p ∈ word, frontier < p ∧ p.Prime

/-- The empty word is valid above every artificial frontier. -/
theorem isPrimeWordAbove_nil (frontier : ℕ) :
    IsPrimeWordAbove frontier [] := by
  simp [IsPrimeWordAbove]

/-- Every prefix of a valid prime word is valid above the same frontier. -/
theorem IsPrimeWordAbove.of_isPrefix {frontier : ℕ} {pre word : List ℕ}
    (hword : IsPrimeWordAbove frontier word) (hprefix : pre <+: word) :
    IsPrimeWordAbove frontier pre := by
  rcases hprefix with ⟨tail, rfl⟩
  constructor
  · exact (List.pairwise_append.mp hword.1).1
  · intro p hp
    exact hword.2 p (by simp [hp])

/-- Reciprocal-prime edge weights for the generic prefix tree. -/
def reciprocalPrimeEdgeWeight (_pre : List ℕ) (p : ℕ) : ℝ := (p : ℝ)⁻¹

/-- The path weight of a prime word is the product of its reciprocal primes. -/
theorem pathWeight_reciprocalPrimeEdgeWeight (pre word : List ℕ) :
    PrefixTree.pathWeight reciprocalPrimeEdgeWeight pre word =
      (word.map fun p => ((p : ℝ)⁻¹)).prod := by
  induction word generalizing pre with
  | nil => simp [PrefixTree.pathWeight]
  | cons p word ih =>
      simp [PrefixTree.pathWeight, reciprocalPrimeEdgeWeight, ih]

/-- The reciprocal-prime path weight is the reciprocal of the natural product
of the word. -/
theorem pathWeight_eq_inverse_prod (pre word : List ℕ) :
    PrefixTree.pathWeight reciprocalPrimeEdgeWeight pre word =
      ((word.prod : ℕ) : ℝ)⁻¹ := by
  induction word generalizing pre with
  | nil => simp [PrefixTree.pathWeight]
  | cons p word ih =>
      simp [PrefixTree.pathWeight, reciprocalPrimeEdgeWeight, ih, mul_comm]

end

end LeanProofs.E469.Main
