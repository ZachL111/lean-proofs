import LeanProofs.Common.APFree
import LeanProofs.Common.BohrAnalysis
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements: rank-saving (erdos-142 collection)

Paper: `erdos142-publication-20261217/rank-saving/manuscript.md` (Z. J. Lewis, December 2026), at erdos-142 commit
1d79401. Only definitions and closed `Prop` statements live here.

Conventions of Section A1 (lines 23-33 of the manuscript), which are those of `LeanProofs/Common/BohrAnalysis.lean`:
`G` finite abelian of odd order `M`, uniform averages `𝔼`, `μ_C = 1_C/β_C` (`mu`),
`f̂(χ) = 𝔼ₓ f(x) conj χ(x)` (`ft`), `B(Γ, r) = {x : |1 - χ(x)| ≤ r ∀ χ ∈ Γ}` (`bohr`), `d = |Γ| ≥ 1`, host radii
in `(0, 1]` (`IsBohrPresentation`), regularity with constant `100` (`IsRegular`). `r_3(n)` is `LeanProofs.r 3 n`
(subsets of `{1, ..., n}` with no nonconstant three-term progression).
-/

namespace LeanProofs.E142.RankSaving

open LeanProofs.FinAnalysis

/-- Theorem A (manuscript line 13). There is an absolute `c_* > 0` such that
`r_3(n) ≤ n exp(-c_* (log n)^{1/6})` for every `n ≥ 3`. -/
def Theorem_A : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
    (LeanProofs.r 3 n : ℝ) ≤ (n : ℝ) * Real.exp (-c * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 6))

/-- Lemma A2 (local spectral lemma, manuscript line 55). `Y ⊆ B` of relative density `ξ > 0` in a regular Bohr set
`B` of rank `d` and radius `r`; `0 < δ, ν ≤ 1`, `R = δ^{-2} log(2/ξ)`. Then some regular Bohr set `B_*` of rank
at most `d + O(R)` and radius between `c₁ r ν/(d² R)` and `r` satisfies `|1 - χ(z)| ≤ ν` for `z ∈ B_*` and every
`χ` with `|μ̂_Y(χ)| ≥ δ`. The constants `c₁ > 0` and `K` (the `O`) are absolute. -/
def Lemma_A2 : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
    ∀ Y : Finset G, Y ⊆ bohr Γ r → Y.Nonempty →
    ∀ δ ν : ℝ, 0 < δ → δ ≤ 1 → 0 < ν → ν ≤ 1 →
      let ξ : ℝ := (Y.card : ℝ) / ((bohr Γ r).card : ℝ)
      let R : ℝ := δ⁻¹ ^ 2 * Real.log (2 / ξ)
      ∃ (Γ' : Finset (AddChar G ℂ)) (r' : ℝ), IsBohrPresentation Γ' r' ∧ IsRegular Γ' r' ∧
        (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + K * R ∧
        c₁ * r * ν / ((Γ.card : ℝ) ^ 2 * R) ≤ r' ∧ r' ≤ r ∧
        ∀ z ∈ bohr Γ' r', ∀ χ : AddChar G ℂ, δ ≤ ‖ft (mu Y) χ‖ → ‖1 - χ z‖ ≤ ν

end LeanProofs.E142.RankSaving
