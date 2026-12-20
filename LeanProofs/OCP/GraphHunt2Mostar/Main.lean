import LeanProofs.OCP.GraphHunt2Mostar.Conjecture14
import LeanProofs.OCP.GraphHunt2Mostar.Statements

/-! # Bridges for graph-hunt-2/mostar: Theorems 1 and 5 from the paper's Lean -/

namespace LeanProofs.OCP.GraphHunt2Mostar

theorem theorem_1 : Paper.Theorem_1 := by
  intro V _ G _ c
  exact conjecture14 c

theorem theorem_5 : Paper.Theorem_5 := by
  intro V _ G _ c w hw
  have h1 := mostar_le c w (fun x => (hw x).le)
  have h2 := eq_iff c w hw
  have hs : Paper.sigmaW G w = transmission G w := rfl
  rw [hs]
  refine ⟨?_, ?_⟩
  · simpa [Paper.mostarW, mostar, charge, Paper.mass, mass, minimum, Paper.sigmaW, transmission,
      mul_comm] using h1
  · simpa [Paper.mostarW, mostar, charge, Paper.mass, mass, minimum, Paper.sigmaW, transmission,
      mul_comm] using h2

/-- Non-vacuity: a connected graph (one vertex) with positive weights exists. -/
theorem theorem_5_nonvacuous : (⊤ : SimpleGraph Unit).Connected ∧ ∀ x : Unit, (0 : ℝ) < (fun _ => 1) x :=
  ⟨SimpleGraph.connected_top, fun _ => one_pos⟩

end LeanProofs.OCP.GraphHunt2Mostar

namespace LeanProofs.OCP.GraphHunt2Mostar

theorem theorem_1_nonvacuous : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top

end LeanProofs.OCP.GraphHunt2Mostar
