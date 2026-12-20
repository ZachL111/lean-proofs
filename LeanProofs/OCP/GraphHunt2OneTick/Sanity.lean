import LeanProofs.OCP.GraphHunt2OneTick.Attain

/-!
# Sanity lemmas and non-vacuity witnesses for `graph-hunt-2/one-tick`
-/

namespace LeanProofs.OCP.GraphHunt2OneTick

open LeanProofs Finset Matrix

example : Bd 1 = 1 / 4 := by norm_num [Bd]
example : Bd 2 = 8 / 27 := by norm_num [Bd]

/-- The clock of the theorem for `d = 1`: hold or tick with probability `1/2` each. -/
example : IsOneWayClock halfClock (fun _ => 1) := by
  refine ⟨1, by norm_num, ?_, ?_, ?_⟩
  · funext i; fin_cases i; simp
  · intro i j; fin_cases i; fin_cases j; simp [halfClock]; norm_num
  · intro i; fin_cases i; simp [halfClock]; norm_num

/-- The clock of the theorem for `d = 2`. -/
noncomputable def oneWay2 : Clock 2 (Fin 2) where
  T := ![!![1/3, 2/3; 0, 1/3], !![0, 0; 2/3, 0]]
  nonneg := fun a i j => by fin_cases a <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  stochastic := fun i => by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

theorem oneWay2_isOneWay : IsOneWayClock oneWay2 (Pi.single 0 1) := by
  refine ⟨1, by norm_num, by simp, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [oneWay2] <;> norm_num
  · intro i; fin_cases i <;> simp [oneWay2, Fin.sum_univ_two] <;> norm_num

/-- `P(τ = 3) = 8/27 = B_2` for this clock. -/
example : oneWay2.firstTickProb (Pi.single 0 1) 3 = Bd 2 := oneWay_attains _ _ oneWay2_isOneWay

/-- The hypotheses of Theorem 1 can be met (`d = 2`, the clock above, `L = 3`), including equality. -/
theorem nonvacuity_theorem_1 :
    ∃ (c : Clock 2 (Fin 2)) (μ : Fin 2 → ℝ), μ ∈ stdSimplex ℝ (Fin 2) ∧ 2 < 3 ∧ IsOneWayClock c μ :=
  ⟨oneWay2, Pi.single 0 1, ⟨fun i => by fin_cases i <;> simp, by simp⟩, by norm_num, oneWay2_isOneWay⟩

end LeanProofs.OCP.GraphHunt2OneTick
