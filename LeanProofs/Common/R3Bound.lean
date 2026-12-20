import LeanProofs.Common.APFree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The two shapes of an upper bound for three-term progression-free sets

The twelve upper-bound papers of the erdos-142 collection state their main theorems in one of two shapes.
Both are about `LeanProofs.r 3 N`, the largest size of a subset of `{1, ..., N}` with no nonconstant
three-term arithmetic progression (`LeanProofs/Common/APFree.lean`; equal to `rothNumberNat N`).

* `R3UpperBound β`: "there is `c > 0` such that `r_3(N) ≤ N exp(-c (log N)^β)` for all sufficiently large `N`".
* `DensityScaleBound e`: "`log N ≪ (3 + log(N/|E|))^e` for every nonempty progression-free `E ⊆ {1, ..., N}`",
  with an implied constant that does not depend on `N` or `E`.

All logarithms are natural (`Real.log`), as in the papers. Sanity lemmas are in `R3BoundSanity.lean`.
-/

namespace LeanProofs

/-- `r_3(N) ≤ N exp(-c (log N)^β)` for some `c > 0` and all sufficiently large `N`. -/
def R3UpperBound (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (r 3 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ β)

/-- `log N ≤ C (3 + log(N/|E|))^e` for every `N` and every nonempty `E ⊆ {1, ..., N}` in which
`x + z = 2y` forces `x = y` (Mathlib's `ThreeAPFree`), with one constant `C` for all `N` and `E`. -/
def DensityScaleBound (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 N → E.Nonempty →
    ThreeAPFree (E : Set ℕ) →
      Real.log (N : ℝ) ≤ C * (3 + Real.log ((N : ℝ) / (E.card : ℝ))) ^ e

end LeanProofs
