import LeanProofs.E142.SignedTower.Defs
import LeanProofs.E142.SignedTower.Data
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# signed-tower: the witness pair `f` of Lemma 5 (definition only)

"The two rows of witness.txt each contain `n + 1` positive integers `u_{ij}` indexed by `0 ≤ j ≤ n`.
Prescribe `f_i(-3/8 + j/n) = u_{ij}` and use linear interpolation." On `z ∈ I`, `x = (z + 3/8) n ∈ [0, n]`,
`j = min(n - 1, ⌊x⌋)`, `f_i(z) = u_{ij} + (x - j)(u_{i,j+1} - u_{ij})`. (Outside `I` the formula extends the
end pieces linearly; only `I` is used.)
-/

namespace LeanProofs.E142.SignedTower

/-- The witness pair: linear interpolation of the rows of `witness.txt` on the grid `-3/8 + j/n`. -/
noncomputable def fW (i : Fin 2) (z : ℝ) : ℝ :=
  let x := (z + 3 / 8) * n
  let j := min (n - 1) ⌊x⌋₊
  (wit i j : ℝ) + (x - j) * ((wit i (j + 1) : ℝ) - wit i j)

end LeanProofs.E142.SignedTower
