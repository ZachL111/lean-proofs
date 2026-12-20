import LeanProofs.OCP.DavenportCodes.Lemma4Tables
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic


namespace LeanProofs.OCP.DavenportCodes.L4

open Finset Matrix

theorem formL_ne_zero : ∀ l, formL l ≠ 0 := by decide

theorem norm_exists : ∀ v : Fin 3 → ZMod 3, v ≠ 0 → ∃ l, v = formL l ∨ v = -formL l := by decide

theorem formL_pm_inj : ∀ l₁ l₂, formL l₁ = formL l₂ ∨ formL l₁ = -formL l₂ → l₁ = l₂ := by decide

theorem formL_ne_neg : ∀ l, formL l ≠ -formL l := by decide

theorem emul : ∀ e u : ZMod 3, e ≠ 0 → (e * u = 0 ↔ u = 0) := by decide

theorem bal_sign : ∀ e u v : ZMod 3, (e = 1 ∨ e = -1) → bal3 (e * u) * bal3 v = bal3 u * bal3 (e * v) := by decide

/-- The example of the paper: forms `z, y, y+z, y-z, x, x+y, x-y-z` with coefficient one, `h = z`. -/
def b₀ : Fin 13 → ZMod 3 := ![1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1]
def h₀ : Fin 3 → ZMod 3 := ![0, 0, 1]

theorem p₀_mem : Profile b₀ h₀ ∧ suppL b₀ = 7 := by
  unfold Profile suppL; decide +kernel

def A1 : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![1, 1, 0], ![0, 1, 2], ![0, 0, 1]]
def A2 : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![1, 2, 2], ![0, 1, 1], ![0, 0, 1]]

theorem stab_cands : ∀ l₀ l₁ : Fin 13, b₀ l₀ = 1 → b₀ l₁ = 1 →
    (∀ l, b₀ l = 1 → ∃ l', b₀ l' = 1 ∧ formL l ᵥ* Matrix.of ![formL l₀, formL l₁, h₀] = formL l') →
    Matrix.of ![formL l₀, formL l₁, h₀] = A1 ∨ Matrix.of ![formL l₀, formL l₁, h₀] = A2 ∨
      Matrix.of ![formL l₀, formL l₁, h₀] = 1 := by
  decide +kernel

theorem b₀_val : ∀ l, b₀ l = 0 ∨ b₀ l = 1 := by decide

end LeanProofs.OCP.DavenportCodes.L4
