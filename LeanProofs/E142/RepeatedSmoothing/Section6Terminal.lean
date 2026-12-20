import LeanProofs.E142.RepeatedSmoothing.Section6StepDefs

/-!
# repeated-smoothing, Section 6, node T1i: the terminal count (lines 981-986)

"The terminal count (26) consists only of diagonal solutions and is at most `α_0 M`. Both inner radii there are
at least `(c_loc/(4d))² r`, so (2) gives
`log M ≤ log 4 + 2 log(1/α_0) + 2d log(8(4d/c_loc)²/r)`."
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **The terminal bound** (lines 981-986). If (26) holds for a progression-free `A` with `|A| ≤ α₀ M` and
relative density `α ≥ α₀` in `V(Γ, r)`, then `log M ≤ log 4 + 2 log(1/α₀) + 2d log(8(4d/c_loc)²/r)`. -/
theorem terminal_bound {Γ : Finset (AddChar G ℂ)} (hΓ : Γ.Nonempty) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {A : Finset G} (hA : ThreeAPFree (A : Set G)) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hAc : (A.card : ℝ) ≤ α₀ * Fintype.card G)
    (hαα : α₀ ≤ (A.card : ℝ) / (bohr Γ r).card) (hcount : StepCount Γ r A) :
    Real.log (Fintype.card G) ≤ Real.log 4 + 2 * Real.log (1 / α₀) +
      2 * Γ.card * Real.log (8 * (4 * Γ.card / cloc) ^ 2 / r) := by
  obtain ⟨r₁, r₂, h₁, h₁', h₂, h₂', hc⟩ := hcount
  set d := Γ.card with hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hΓ.card_pos
  have hc0 := cloc_pos
  set x : ℝ := (cloc / (4 * d)) ^ 2 * r with hx
  have hx0 : 0 < x := by positivity
  have hM : (0 : ℝ) < Fintype.card G := card_pos_real
  set M : ℝ := (Fintype.card G : ℝ) with hMdef
  -- `|B_i| ≥ M (x/8)^d`
  have hB : ∀ ρ : ℝ, x ≤ ρ → ρ ≤ 1 → M * (x / 8) ^ d ≤ (bohr Γ ρ).card := by
    intro ρ hρ hρ1
    have h := pow_le_beta_bohr Γ (lt_of_lt_of_le hx0 hρ) hρ1
    unfold beta at h
    rw [le_div_iff₀ hM] at h
    have : (x / 8) ^ d ≤ (ρ / 8) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    nlinarith [pow_pos (show 0 < x / 8 by positivity) d]
  have hB1 := hB r₁ h₁ h₁'
  have hB2 := hB r₂ h₂ h₂'
  -- the count is at most `|A| ≤ α₀ M`
  have hcA : (threeAPCount A : ℝ) ≤ A.card := by exact_mod_cast threeAPCount_le_card hA
  set α := (A.card : ℝ) / (bohr Γ r).card with hα
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hαα
  have hy : 0 < (x / 8) ^ d := by positivity
  have key : M * (α₀ ^ 2 * ((x / 8) ^ d) ^ 2) ≤ 4 := by
    have h3 : α₀ ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ hα₀.le hαα 3
    have h4 : α₀ ^ 3 * (M * (x / 8) ^ d) * (M * (x / 8) ^ d) / 4 ≤
        α ^ 3 * (bohr Γ r₁).card * (bohr Γ r₂).card / 4 := by
      have h5 : α₀ ^ 3 * (M * (x / 8) ^ d) * (M * (x / 8) ^ d) ≤
          α ^ 3 * (bohr Γ r₁).card * (bohr Γ r₂).card := by
        apply mul_le_mul (mul_le_mul h3 hB1 (by positivity) (by positivity)) hB2 (by positivity)
          (by positivity)
      linarith
    have h6 : α₀ ^ 3 * (M * (x / 8) ^ d) * (M * (x / 8) ^ d) / 4 ≤ α₀ * M := by linarith
    have e : α₀ ^ 3 * (M * (x / 8) ^ d) * (M * (x / 8) ^ d) / 4 =
        (α₀ * M) * (M * (α₀ ^ 2 * ((x / 8) ^ d) ^ 2)) / 4 := by ring
    rw [e, div_le_iff₀ (by norm_num)] at h6
    exact le_of_mul_le_mul_left h6 (by positivity)
  have hlog := Real.log_le_log (by positivity) key
  rw [Real.log_mul hM.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have e1 : Real.log (1 / α₀) = -Real.log α₀ := by rw [one_div, Real.log_inv]
  have e2 : Real.log (8 * (4 * d / cloc) ^ 2 / r) = -Real.log (x / 8) := by
    rw [← Real.log_inv]; congr 1; rw [hx]; field_simp
  rw [e1, e2]
  push_cast at hlog ⊢
  linarith

end LeanProofs.E142.RepeatedSmoothing
