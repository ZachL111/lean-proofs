import LeanProofs.E142.FiveTerms.Statements
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Statements: front-matter records of the erdos-142 collection (`e142/_readme/*`)

Source: erdos-142 commit 1d79401, `README.md` and `COMPARISON.md`. Only definitions and closed `Prop`
statements live here. This file holds the records that come from the paper `five-terms`
(`e142/_readme/R10` and `e142/_readme/R6`).
-/

namespace LeanProofs.E142.Readme

open LeanProofs.E142.FiveTerms

/-- The binary coefficient `6 (log₂(3/2))^{1/3}` of the five-terms construction. -/
noncomputable def coeffFiveTerms : ℝ := 6 * Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ)

/-- Record `e142/_readme/R10` (README.md, "Five through seven terms", "Earlier five-term construction"):
with `L = log₂ N`, `r₅(N) ≫ N L^{-1/3} 2^{-6 (log₂(3/2))^{1/3} L^{1/3}}` (five-terms paper), and the same bound
for six terms by inclusion. `≫`: an absolute constant `c > 0` and a threshold `N₀`. -/
def Record_R10 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L : ℝ := Real.logb 2 N
    c * N * L ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-6 * Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) ≤
        (r 5 N : ℝ) ∧
      c * N * L ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-6 * Real.logb 2 (3 / 2) ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) ≤
        (r 6 N : ℝ)

/-- The binary coefficient `6 (log₂(5/3))^{1/3}` that COMPARISON.md quotes for A. S. Donahue's constant-weight
five-term construction. Only its numerical value is used here (ruling R4). -/
noncomputable def coeffDonahue : ℝ := 6 * Real.logb 2 (5 / 3) ^ (1 / 3 : ℝ)

/-- Record `e142/_readme/R6` (COMPARISON.md, "Earlier five-term comparison"; README.md, "Five through seven
terms"). Source: "The two-thirds alphabet uses a real-valued weight and a narrow interval for the sum of the
weights. The five-term benchmark is Donahue's constant-weight construction. The respective limiting alphabet
densities are 2/3 and 3/5. The exact binary coefficients are 6(log2(3/2))^(1/3) and 6(log2(5/3))^(1/3). Each
five-term bound applies at length six as well." README.md: the coefficient "decreases from approximately
5.419597 to 5.017961 relative to Alexander Stephen Donahue's construction".

Formalized, under ruling R4 (comparisons with other people's bounds), as the collection's own half and the
arithmetic of both numbers:
(i) the five-terms bound `r_k(N) ≥ c N L^{-1/3} 2^{-C L^{1/3}}` for `k = 5, 6` with `C = coeffFiveTerms`;
(ii) the comparison "from approximately 5.419597 to 5.017961" as two decimal enclosures: `coeffDonahue`
`= 6 (log₂(5/3))^{1/3}` lies in `[5.4195965, 5.4195975)` and `coeffFiveTerms = 6 (log₂(3/2))^{1/3}` lies in
`[5.0179605, 5.0179615)`;
(iii) the alphabet `X_η = [-1/3, -η] ∪ [η, 1/3)` of the five-terms paper (signed representatives, one period
`[-1/2, 1/2)`) has Lebesgue measure `2/3 - 2η` for `0 < η < 1/3`, which tends to `2/3` as `η → 0⁺` ("limiting
alphabet density 2/3").
Donahue's bound (the coefficient `6 (log₂(5/3))^{1/3}` in a lower bound for `r_5` and `r_6`) and his limiting
alphabet density `3/5` are quoted from his work, as COMPARISON.md takes them, and are not asserted here as
theorems. -/
def Record_R6 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L : ℝ := Real.logb 2 N
    c * N * L ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-(coeffFiveTerms * L ^ (1 / 3 : ℝ))) ≤ (r 5 N : ℝ) ∧
      c * N * L ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-(coeffFiveTerms * L ^ (1 / 3 : ℝ))) ≤ (r 6 N : ℝ)) ∧
  ((5.4195965 : ℝ) ≤ coeffDonahue ∧ coeffDonahue < 5.4195975) ∧
  ((5.0179605 : ℝ) ≤ coeffFiveTerms ∧ coeffFiveTerms < 5.0179615) ∧
  (∀ η : ℝ, 0 < η → η < 1 / 3 →
    MeasureTheory.volume {x : ℝ | x ∈ Set.Ico (-1 / 2) (1 / 2) ∧ InX η x} = ENNReal.ofReal (2 / 3 - 2 * η)) ∧
  Filter.Tendsto (fun η : ℝ => (MeasureTheory.volume {x : ℝ | x ∈ Set.Ico (-1 / 2) (1 / 2) ∧ InX η x}).toReal)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3))

end LeanProofs.E142.Readme
