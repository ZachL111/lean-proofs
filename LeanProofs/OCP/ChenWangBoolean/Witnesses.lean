import LeanProofs.OCP.ChenWangBoolean.Statements
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# A non-degenerate witness for Proposition 4 of chen-wang-boolean

The paper's example after Proposition 4 (p. 4): three copies of the row `(1,0)`, five copies of `(0,1)` and one
row `(2,1)`. Then `d = (5, 6)`, the only non-unit row is `(2,1)`, `D = 30`, `η = 7/15`, and (6) reads
`2/(7/15) = 30/7 ≤ 5` and `1/(7/15) = 15/7 ≤ 6`.
-/

namespace LeanProofs.OCP.ChenWangBoolean

open Finset

/-- The paper's matrix: rows `0,1,2` are `(1,0)`, rows `3,…,7` are `(0,1)`, row `8` is `(2,1)`. -/
def exampleA (i : Fin 9) (j : Fin 2) : ℕ :=
  if i.val < 3 then (if j = 0 then 1 else 0) else if i.val < 8 then (if j = 1 then 1 else 0) else
    (if j = 0 then 2 else 1)

theorem exampleA_R :
    ({i | ¬ ∃ j₀, ∀ j, exampleA i j = if j = j₀ then 1 else 0} : Finset (Fin 9)) = {8} := by decide

theorem exampleA_d0 : ∑ i, exampleA i 0 = 5 := by decide

theorem exampleA_d1 : ∑ i, exampleA i 1 = 6 := by decide

theorem exampleA_D :
    ({j | 0 < exampleA 8 j} : Finset (Fin 2)).lcm
      (fun j => (∑ i, exampleA i j) / Nat.gcd (∑ i, exampleA i j) (exampleA 8 j)) = 30 := by decide

/-- Non-vacuity of Proposition 4 with `R` nonempty: the paper's example meets every hypothesis, with the
paper's values `R = {(2,1)}`, `D = 30`, `η = 7/15` (and `d = (5,6)`: `exampleA_d0`, `exampleA_d1`). -/
theorem proposition_4_nonvacuous_paper :
    ∃ (r c : ℕ) (A : Fin r → Fin c → ℕ), (∀ i, ∃ j, 0 < A i j) ∧ (∀ j, ∃ i, 0 < A i j) ∧
      let d : Fin c → ℕ := fun j => ∑ i, A i j
      let R : Finset (Fin r) := {i | ¬ ∃ j₀, ∀ j, A i j = if j = j₀ then 1 else 0}
      let w : Fin r → ℚ := fun i => ∑ j, (A i j : ℚ) / d j
      let D : Fin r → ℕ := fun i =>
        ({j | 0 < A i j} : Finset (Fin c)).lcm fun j => d j / Nat.gcd (d j) (A i j)
      let η : Fin r → ℚ := fun i => 1 - w i + 1 / (D i : ℚ)
      R.Nonempty ∧ (∀ i ∈ R, 0 < η i) ∧ (∀ j, ∑ i ∈ R, (A i j : ℚ) / η i ≤ d j) ∧
      (∀ i ∈ R, D i = 30 ∧ η i = 7 / 15) := by
  refine ⟨9, 2, exampleA, by decide, by decide, ?_⟩
  have hη : (1 : ℚ) - ∑ j, (exampleA 8 j : ℚ) / (∑ i, exampleA i j : ℕ) +
      1 / ((({j | 0 < exampleA 8 j} : Finset (Fin 2)).lcm
        (fun j => (∑ i, exampleA i j) / Nat.gcd (∑ i, exampleA i j) (exampleA 8 j)) : ℕ) : ℚ) = 7 / 15 := by
    rw [exampleA_D, Fin.sum_univ_two, exampleA_d0, exampleA_d1]
    norm_num [exampleA]
  dsimp only
  rw [exampleA_R]
  refine ⟨singleton_nonempty _, ?_, ?_, ?_⟩
  · intro i hi
    rw [mem_singleton] at hi
    subst hi
    rw [hη]; norm_num
  · intro j
    rw [sum_singleton, hη]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [exampleA_d0]; norm_num [exampleA]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [exampleA_d1]; norm_num [exampleA]
  · intro i hi
    rw [mem_singleton] at hi
    subst hi
    exact ⟨exampleA_D, hη⟩

end LeanProofs.OCP.ChenWangBoolean
