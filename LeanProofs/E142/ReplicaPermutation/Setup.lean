import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# replica-permutation: the standing hypothesis of Sections 3 to 7

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, lines 1712-1722 (opening of Section 3).

"Throughout this section we work on a sequence of finite abelian groups `G` of odd order with
`log_2 |G| ≤ M := L^8` as `L → ∞` ... Fix real parameters `1 ≤ A ≤ 2` and `0 < ω < 1/4`, and set
`m := L^A`, `W := L^ω`, `Q := log L`, `M := L^8`. We say that `(G, μ, L)` satisfies the *oversized
progression-free hypothesis* at `(A, ω)` if `|G|` is odd, `log_2 |G| ≤ M`,
`log |G| / (m W L^2) → ∞` (`L → ∞`), and `μ : G → [0, e^L]` is a probability density (`∫_G μ = 1`)
supported on a subset of `G` containing no nonconstant three-term arithmetic progressions."

The hypothesis is about a **sequence**. It is split here into

* `OversizedAt G μ L`: the conditions on one term (they do not involve `A`, `ω`);
* `OversizedSeq A ω`: a sequence of terms with `L → ∞` and `log |G| / (L^A L^ω L^2) → ∞`.

`∫_G` is the average over `G` (normalized Haar measure, line 1712), written `𝔼 x, μ x`. A subset `S` of a
group of odd order has no nonconstant three-term progression iff `x + z = 2y` with `x, y, z ∈ S` forces
`x = y`, which is Mathlib's `ThreeAPFree S`; "supported on such a subset" is stated as: the support
`{x | μ x ≠ 0}` is `ThreeAPFree` (equivalent, because `ThreeAPFree` passes to subsets).

Only definitions are in this file. Sanity lemmas are in `Sanity.lean`.
-/

open Filter
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

/-- One term of the oversized progression-free hypothesis (lines 1718-1722), without the asymptotic condition:
`|G|` odd, `log_2 |G| ≤ L^8`, and `μ : G → [0, e^L]` of mean one whose support has no nonconstant
three-term progression. -/
structure OversizedAt (G : Type) [AddCommGroup G] [Fintype G] (μ : G → ℝ) (L : ℝ) : Prop where
  odd_card : Odd (Fintype.card G)
  logb_card_le : Real.logb 2 (Fintype.card G) ≤ L ^ (8 : ℕ)
  nonneg : ∀ x, 0 ≤ μ x
  le_exp : ∀ x, μ x ≤ Real.exp L
  mean_one : 𝔼 x, μ x = 1
  free : ThreeAPFree {x : G | μ x ≠ 0}

/-- The quantity `log |G| / (m W L^2)` of eq. (sec3-oversized), with `m = L^A`, `W = L^ω`. -/
noncomputable def oversizedRatio (A ω : ℝ) (card : ℕ) (L : ℝ) : ℝ :=
  Real.log (card : ℝ) / (L ^ A * L ^ ω * L ^ (2 : ℕ))

/-- A sequence `(G_k, μ_k, L_k)` satisfying the oversized progression-free hypothesis at `(A, ω)`:
every term satisfies `OversizedAt`, `L_k → ∞`, and `log |G_k| / (L_k^A L_k^ω L_k^2) → ∞`. -/
structure OversizedSeq (A ω : ℝ) where
  G : ℕ → Type
  [instGroup : ∀ k, AddCommGroup (G k)]
  [instFintype : ∀ k, Fintype (G k)]
  μ : ∀ k, G k → ℝ
  L : ℕ → ℝ
  tendsto_L : Tendsto L atTop atTop
  term : ∀ k, OversizedAt (G k) (μ k) (L k)
  tendsto_ratio : Tendsto (fun k => oversizedRatio A ω (Fintype.card (G k)) (L k)) atTop atTop

attribute [instance] OversizedSeq.instGroup OversizedSeq.instFintype


def OversizedSeqExists (A ω : ℝ) : Prop := Nonempty (OversizedSeq A ω)

end LeanProofs.E142.ReplicaPermutation
