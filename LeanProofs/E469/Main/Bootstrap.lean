-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/Bootstrap.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Constructive finite bootstrap

Section 6 chooses finitely many low-frontier coefficients by backward
induction. This module makes that induction executable. Each row computes the
constant and logarithmic coefficients contributed by already chosen later
frontiers. The current coefficient is the nonnegative maximum of those two
numbers.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- An affine upper cost `constant + logCoeff * y`. -/
structure AffineCost where
  constant : ℝ
  logCoeff : ℝ

namespace AffineCost

/-- Evaluate an affine cost. -/
def eval (cost : AffineCost) (y : ℝ) : ℝ := cost.constant + cost.logCoeff * y

/-- A single coefficient dominating both affine coefficients dominates the
cost by `a * (1 + y)` for nonnegative `y`. -/
theorem eval_le_mul_one_add {cost : AffineCost} {a y : ℝ}
    (hy : 0 ≤ y) (hc : cost.constant ≤ a) (hl : cost.logCoeff ≤ a) :
    cost.eval y ≤ a * (1 + y) := by
  simp only [eval]
  nlinarith [mul_le_mul_of_nonneg_right hl hy]

end AffineCost

/-- A low-frontier row computes its affine child cost from the coefficients
already selected at larger frontiers. -/
abbrev BootstrapRow := List ℝ → AffineCost

/-- Select a nonnegative coefficient dominating both affine coefficients. -/
def chooseBootstrapCoefficient (cost : AffineCost) : ℝ :=
  max 0 (max cost.constant cost.logCoeff)

/-- Explicit backward recursion for the finite low-frontier coefficients. -/
def backwardBootstrap : List BootstrapRow → List ℝ
  | [] => []
  | row :: rows =>
      let later := backwardBootstrap rows
      chooseBootstrapCoefficient (row later) :: later

/-- A list of coefficients certifies every row if its head dominates the row
computed from the certified tail. -/
inductive BootstrapCertificate : List BootstrapRow → List ℝ → Prop
  | nil : BootstrapCertificate [] []
  | cons {row rows a later} :
      0 ≤ a →
      (row later).constant ≤ a →
      (row later).logCoeff ≤ a →
      BootstrapCertificate rows later →
      BootstrapCertificate (row :: rows) (a :: later)

/-- The explicit backward recursion always produces a valid certificate. -/
theorem backwardBootstrap_certified (rows : List BootstrapRow) :
    BootstrapCertificate rows (backwardBootstrap rows) := by
  induction rows with
  | nil => exact BootstrapCertificate.nil
  | cons row rows ih =>
      simp only [backwardBootstrap]
      apply BootstrapCertificate.cons
      · exact le_max_left 0 _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
      · exact ih

end

end LeanProofs.E469.Main
