import LeanProofs.OCP.CatalanTriangleParity.Statements

/-! Non-vacuity of Proposition 12 (hypotheses `p ≥ 1`, `n' ≥ 1`, `m + p` odd), one instance for each branch:
`m = 1, p = 2, n' = 1` (the `m ≥ 1` branch) and `m = 0, p = 1, n' = 1` (the `m = 0` branch). -/

namespace LeanProofs.OCP.CatalanTriangleParity

theorem proposition_12_nonvacuous :
    (∃ m p n' : ℕ, 1 ≤ p ∧ 1 ≤ n' ∧ (m + p) % 2 = 1 ∧ 1 ≤ m) ∧
      ∃ p n' : ℕ, 1 ≤ p ∧ 1 ≤ n' ∧ (0 + p) % 2 = 1 :=
  ⟨⟨1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩, 1, 1, by norm_num, by norm_num, by norm_num⟩

end LeanProofs.OCP.CatalanTriangleParity
