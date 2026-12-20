import LeanProofs.E142.RepeatedSmoothing.Section6Main
import LeanProofs.E142.RepeatedSmoothing.Prop6Main

/-!
# Repeated smoothing: Theorem 1

The main theorem of the paper, `Theorem_1` (for every `0 < ε < 1/4` there are `c > 0` and `N₀` with
`r_3(N) ≤ N exp(−c (log N)^{1/4−ε})` for all `N ≥ N₀`), from Proposition 6 (`Prop6Main.lean`) and Section 6
(`Section6Main.lean`). Nothing is proved in this file beyond putting the two together, and restating the result
with Mathlib's own Roth number, so that it can be read without any definition of this library.
-/

namespace LeanProofs.E142.RepeatedSmoothing

theorem theorem_1 : Theorem_1 := theorem_1_of_proposition_6 proposition_6

/-- Theorem 1 stated with Mathlib's `rothNumberNat` (the largest size of a three-term-progression-free subset of
`{0, …, N − 1}`), using `LeanProofs.r_three_eq_rothNumberNat`. No definition of this library occurs in the
statement. -/
theorem theorem_1_rothNumberNat :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (rothNumberNat N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ((1 : ℝ) / 4 - ε)) := by
  intro ε hε hε'
  obtain ⟨c, hc, N₀, h⟩ := theorem_1 ε hε hε'
  refine ⟨c, hc, N₀, fun N hN => ?_⟩
  have := h N hN
  rwa [LeanProofs.r_three_eq_rothNumberNat] at this

end LeanProofs.E142.RepeatedSmoothing
