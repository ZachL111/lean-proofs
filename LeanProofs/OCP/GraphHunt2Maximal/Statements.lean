import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Real.Basic


namespace LeanProofs.OCP.GraphHunt2Maximal

open Matrix

/-- The site `j = i - 40` of index `i`. -/
def site (i : Fin 44) : ℤ := (i : ℤ) - 40

/-- `λ = 310`. -/
def lam : ℝ := 310

/-- The matrix of the system: row `j` is `λ u_j + 4^{-j}(u_j - u_{j+1}) + 2·4^{-j}·1_{j>-a}(u_j - u_{j-1})`. -/
noncomputable def Amat : Matrix (Fin 44) (Fin 44) ℝ := fun i i' =>
  if i' = i then lam + (4 : ℝ) ^ (-site i) + (if (i : ℕ) = 0 then 0 else 2 * (4 : ℝ) ^ (-site i))
  else if (i' : ℕ) = (i : ℕ) + 1 then -(4 : ℝ) ^ (-site i)
  else if (i' : ℕ) + 1 = (i : ℕ) then -(2 * (4 : ℝ) ^ (-site i))
  else 0

/-- `R f = A⁻¹ (λ f)`, the solution `u` of the system with data `f`. -/
noncomputable def Rop (f : Fin 44 → ℝ) : Fin 44 → ℝ := Amat⁻¹ *ᵥ (lam • f)

/-- `e_0 = 1_{\{0\}}` on `J` (index `40`). -/
def e0 : Fin 44 → ℝ := Pi.single 40 1

/-- **Lemma 2** (Lemma `lem:finite`, page 2). `(R^k e_0)_{-a} > 0.3393` with `k = 256`. -/
def Lemma_2 : Prop := (Rop^[256] e0) 0 > 0.3393

end LeanProofs.OCP.GraphHunt2Maximal
