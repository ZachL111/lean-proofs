-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CandidatePotential.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact candidate telescoping

This module isolates the algebra behind equations (4.4) and (4.5) of the
manuscript. A frontier stores the current values of `C`, `R`, and `log Sigma`.
Advancing the frontier changes `C` and `R`, while the corresponding child
potential also adds `log (p + 1)` to `log Sigma`.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- Numeric data at a candidate frontier. -/
structure CandidateFrontier where
  c : ℝ
  r : ℝ
  logSigma : ℝ

namespace CandidateFrontier

/-- The candidate potential `C(P) * (log Sigma + R(P))`. -/
def potential (s : CandidateFrontier) : ℝ := s.c * (s.logSigma + s.r)

/-- Update `C` and `R` when the next frontier value is `p`. -/
def advance (s : CandidateFrontier) (p : ℝ) : CandidateFrontier where
  c := s.c * p / (p + 1)
  r := s.r - Real.log (p + 1) / (p + 1)
  logSigma := s.logSigma

/-- The potential at the child whose divisor sum is multiplied by `p + 1`. -/
def childPotential (s : CandidateFrontier) (p : ℝ) : ℝ :=
  (s.advance p).c *
    (s.logSigma + Real.log (p + 1) + (s.advance p).r)

/-- The reciprocal-prime weighted cost of a candidate child. -/
def edgeCost (s : CandidateFrontier) (p : ℝ) : ℝ := s.childPotential p / p

/-- Advance through a finite ordered list of frontier values. -/
def advancePath : CandidateFrontier → List ℝ → CandidateFrontier
  | s, [] => s
  | s, p :: ps => advancePath (s.advance p) ps

/-- Sum the candidate edge costs along a finite ordered list. -/
def pathCost : CandidateFrontier → List ℝ → ℝ
  | _, [] => 0
  | s, p :: ps => s.edgeCost p + pathCost (s.advance p) ps

/-- Equation (4.5): one candidate edge costs exactly the potential drop. -/
theorem edgeCost_eq_potential_sub_advance (s : CandidateFrontier) {p : ℝ}
    (hp : 0 < p) :
    s.edgeCost p = s.potential - (s.advance p).potential := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hp1 : p + 1 ≠ 0 := ne_of_gt (by linarith)
  simp only [edgeCost, childPotential, potential, advance]
  field_simp [hp0, hp1]
  ring

/-- Equation (4.4): exact telescoping over any finite ordered frontier path. -/
theorem pathCost_eq_potential_sub_advancePath (s : CandidateFrontier)
    (ps : List ℝ) (hps : ∀ p ∈ ps, 0 < p) :
    s.pathCost ps = s.potential - (s.advancePath ps).potential := by
  induction ps generalizing s with
  | nil => simp [pathCost, advancePath]
  | cons p ps ih =>
      have hp : 0 < p := hps p (by simp)
      have htail : ∀ q ∈ ps, 0 < q := by
        intro q hq
        exact hps q (by simp [hq])
      rw [pathCost, advancePath, edgeCost_eq_potential_sub_advance s hp,
        ih (s := s.advance p) htail]
      ring

/-- A nonnegative residual potential makes the finite path cost no larger than
the initial potential. -/
theorem pathCost_le_potential (s : CandidateFrontier) (ps : List ℝ)
    (hps : ∀ p ∈ ps, 0 < p)
    (hres : 0 ≤ (s.advancePath ps).potential) :
    s.pathCost ps ≤ s.potential := by
  rw [pathCost_eq_potential_sub_advancePath s ps hps]
  linarith

end CandidateFrontier

end

end LeanProofs.E469.Main
