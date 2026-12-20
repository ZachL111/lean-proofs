import LeanProofs.OCP.DavenportCodes.Lemma4DP
import LeanProofs.OCP.DavenportCodes.Lemma4Chunk0
import LeanProofs.OCP.DavenportCodes.Lemma4Chunk1
import LeanProofs.OCP.DavenportCodes.Lemma4Chunk2
import Mathlib.Tactic.IntervalCases


namespace LeanProofs.OCP.DavenportCodes.L4

open Finset

/-- The nine chunk values. -/
def chunkVal (u u' : ℕ) : ℕ := if u = 0 then (if u' = 0 then 236952656254253670198767854631794862012759701901690062596646895616 else if u' = 1 then 592381640635634175265705510361121654300456927703406944397612285952 else 592381640635634175265705510361121654300456927703406944397612285952) else if u = 1 then (if u' = 0 then 592381640635634175265705510361121654300456927703406944397612285952 else if u' = 1 then 1092751251876972603280769783541680647794995507868035489648157855957925883432235171840 else 1092751251876972603280769783541680647794995507868035489648157855957925883432235171840) else (if u' = 0 then 592381640635634175265705510361121654300456927703406944397612285952 else if u' = 1 then 1092751251876972603280769783541680647794995507868035489648157855957925883432235171840 else 1092751251876972603280769783541680647794995507868035489648157855957925883432235171840)

theorem chunk_eq (u : ℕ) (hu : u < 3) (u' : ℕ) (hu' : u' < 3) :
    node 8 (0 + wl 9 u + wl 8 u') (0 + fl 9 u + fl 8 u') (0 + nz u + nz u') = chunkVal u u' := by
  interval_cases u <;> interval_cases u'
  · exact chunk_0_0
  · exact chunk_0_1
  · exact chunk_0_2
  · exact chunk_1_0
  · exact chunk_1_1
  · exact chunk_1_2
  · exact chunk_2_0
  · exact chunk_2_1
  · exact chunk_2_2

theorem chunkVal_sum : ∑ u ∈ range 3, ∑ u' ∈ range 3, chunkVal u u' = TOTAL := by
  simp only [sum_range_succ, sum_range_zero, chunkVal]
  norm_num [TOTAL]

theorem node10_val : node 10 0 0 0 = TOTAL :=
  (node_succ 9 0 0 0).trans <|
    (sum_congr rfl fun u hu => (node_succ 8 (0 + wl 9 u) (0 + fl 9 u) (0 + nz u)).trans
      (sum_congr rfl fun u' hu' => chunk_eq u (mem_range.mp hu) u' (mem_range.mp hu'))).trans chunkVal_sum

end LeanProofs.OCP.DavenportCodes.L4
