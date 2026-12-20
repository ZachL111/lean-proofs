import LeanProofs.OCP.Erdos470ICarries.Statements
import LeanProofs.OCP.Erdos470ICarries.Five
import LeanProofs.OCP.Erdos470ISquares.Bridge

/-! Proofs for `erdos470-i/carries`, bridges to the ported `Carries.lean`, `Five.lean` and the squares
project's `two_target_test`. -/

namespace LeanProofs.OCP.Erdos470ICarries

open ArithmeticFunction LeanProofs.OCP.Erdos470ISquares

theorem theorem_1 : Theorem_1 := by
  intro c q hc hq hqc
  have hcap : WeirdSquares.Cap q c = (sigma 1 c - 1) / (q - 1) := by
    rw [WeirdSquares.Cap, σ_eq]
  simp only
  rw [← hcap]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [Nat.mul_comm c, Nat.mul_comm c, ← Erdos470ISquares.weird_iff, ← Erdos470ISquares.weird_iff]
    exact WeirdSquares.stabilization hc hq hqc ha
  · rw [Nat.mul_comm c] at ha ⊢
    exact WeirdSquares.rep_at_cap hc hq hqc ha
  · rw [Nat.mul_comm c, ← σ_eq] at ha ⊢
    exact WeirdSquares.nondeficient_at_cap hc hq hqc ha

theorem theorem_3 : Theorem_3 := by
  intro c q ho hw hq hqc hsize
  have hw' : WeirdSquares.Weird c := (Erdos470ISquares.weird_iff c).mpr hw
  have hs' : WeirdSquares.σ c < 3 * q := by rw [σ_eq]; exact hsize
  have hE : ∀ e : ℕ, excess c = e → WeirdSquares.σ c = 2 * c + e := fun e h =>
    (sigma_eq_iff_excess c e).mpr h
  refine ⟨fun hpat a ha => ?_, fun h7 h5 => ⟨?_, fun a ha => ?_⟩⟩
  · have hpat' : WeirdSquares.ThreePatterns c := by
      rcases hpat with ⟨h15, h | h⟩ | ⟨h21, h⟩
      · exact Or.inl ⟨dvd_trans (by norm_num) h15, dvd_trans (by norm_num) h15, Or.inl (hE 7 h)⟩
      · exact Or.inl ⟨dvd_trans (by norm_num) h15, dvd_trans (by norm_num) h15, Or.inr (hE 11 h)⟩
      · exact Or.inr ⟨dvd_trans (by norm_num) h21, dvd_trans (by norm_num) h21, hE 15 h⟩
    rw [mul_comm, ← Erdos470ISquares.weird_iff, ← allRep_iff, ← allRep_iff]
    exact WeirdSquares.two_target_test ho hw' hpat' hq hqc hs' ha
  · have := Erdos470ICarries.WeirdSquares.five_test ho hw' h7 (hE 5 h5) hq hqc hs' (a := 1) one_pos
    rw [pow_one, Erdos470ISquares.weird_iff] at this
    simp only [Erdos470ISquares.allRep_iff] at this
    rw [mul_comm, this]
    simp
  · have := Erdos470ICarries.WeirdSquares.five_test ho hw' h7 (hE 5 h5) hq hqc hs' (a := a) (by omega)
    rw [Erdos470ISquares.weird_iff] at this
    simp only [Erdos470ISquares.allRep_iff] at this
    rw [mul_comm, this]
    simp [ha]

end LeanProofs.OCP.Erdos470ICarries

namespace LeanProofs.OCP.Erdos470ICarries

/-- Non-vacuity of Theorem 1: its hypotheses hold for `c = 10`, `q = 7` (the paper's example). -/
theorem theorem_1_hypotheses : ∃ c q : ℕ, 1 ≤ c ∧ q.Prime ∧ ¬ q ∣ c :=
  ⟨10, 7, by norm_num, by norm_num, by norm_num⟩

end LeanProofs.OCP.Erdos470ICarries
