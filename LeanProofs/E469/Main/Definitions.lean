-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/Definitions.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Combinatorics.Additive.SubsetSum

/-!
# Core definitions

This module contains the arithmetic definitions used throughout the
formalization.
-/

namespace LeanProofs.E469.Main

open scoped ArithmeticFunction.sigma

/-- The sum of the positive divisors of `n`. -/
def sigma (n : ℕ) : ℕ := (ArithmeticFunction.sigma 1) n

/-- A positive integer is semiperfect if it is a sum of distinct proper divisors. -/
def Semiperfect (n : ℕ) : Prop :=
  0 < n ∧ n ∈ n.properDivisors.subsetSum

/-- A semiperfect integer with no semiperfect proper divisor. -/
def PrimitiveSemiperfect (n : ℕ) : Prop :=
  Semiperfect n ∧ ∀ d ∈ n.properDivisors, ¬Semiperfect d

/-- A positive integer whose divisor sum is strictly greater than twice itself. -/
def Abundant (n : ℕ) : Prop := 0 < n ∧ 2 * n < sigma n

/-- A positive integer whose divisor sum is at least twice itself. -/
def Nondeficient (n : ℕ) : Prop := 0 < n ∧ 2 * n ≤ sigma n

/-- A positive integer whose divisor sum is strictly less than twice itself. -/
def Deficient (n : ℕ) : Prop := 0 < n ∧ sigma n < 2 * n

/-- An abundant integer that is not semiperfect. -/
def Weird (n : ℕ) : Prop := Abundant n ∧ ¬Semiperfect n

/-- A nondeficient integer all of whose proper divisors are deficient. -/
def PND (n : ℕ) : Prop :=
  Nondeficient n ∧ ∀ d ∈ n.properDivisors, Deficient d

end LeanProofs.E469.Main
