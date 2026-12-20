import LeanProofs.OCP.GraphHunt2EulerLeaves.Statements
import LeanProofs.OCP.GraphHunt2EulerLeaves.Weight

/-!
# Lemma 3 (the sorted sum is the minimum for a fixed degree list)

From the shared greedy theorem (`LeanProofs/Common/GreedyTreeMain.lean`) with the Euler-Sombor weight, which is
symmetric and strictly submodular on positive integers (`Weight.lean`).
-/

namespace LeanProofs.OCP.GraphHunt2EulerLeaves

open SimpleGraph Classical
open LeanProofs.OCP.GraphHunt2EulerDiameter.Paper (I fl)

theorem I_eq_greedyEdgeSum {n : ℕ} (f : ℕ → ℕ → ℝ) (G : SimpleGraph (Fin n)) :
    I f G = LeanProofs.greedyEdgeSum f G := rfl

theorem exists_isMaxDegree {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ∃ r, IsMaxDegree G r := by
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨r, fun v => hr v (Finset.mem_univ v)⟩

/-- The degree list of Lemma 3 is a tree degree list: `n` positive entries with sum `2(n-1)`. -/
theorem lemma3_list {n k : ℕ} (hn : 3 ≤ n) (hkn : k ≤ n - 1) (D : Multiset ℕ)
    (hcard : Multiset.card D = pp n k) (hD2 : ∀ d ∈ D, 2 ≤ d) (hsum : D.sum = MM n k) :
    Multiset.card (D + Multiset.replicate k 1) = n ∧ (∀ d ∈ D + Multiset.replicate k 1, 1 ≤ d) ∧
      (D + Multiset.replicate k 1).sum = 2 * (n - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Multiset.card_add, Multiset.card_replicate, hcard]; unfold pp; omega
  · intro d hd
    rcases Multiset.mem_add.mp hd with h | h
    · exact le_trans (by norm_num) (hD2 d h)
    · rw [Multiset.eq_of_mem_replicate h]
  · rw [Multiset.sum_add, Multiset.sum_replicate, hsum, smul_eq_mul, mul_one]; unfold MM; omega

theorem lemma_3 : Lemma_3 := by
  intro n k hn hk hkn D hcard hD2 hsum
  obtain ⟨hc, hp, hs⟩ := lemma3_list hn hkn D hcard hD2 hsum
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT, h⟩ := LeanProofs.greedyTree_exists (D + Multiset.replicate k 1) hc (by omega) hp hs
    exact ⟨T, hT, h.1, by rw [I_eq_greedyEdgeSum, h.2 (fl 1) fl1_symm fl1_submod]; rfl⟩
  · intro T hT hdeg
    obtain ⟨r0, hr0⟩ := exists_isMaxDegree (by omega) T
    have h0 := LeanProofs.greedyTree_le_and_eq_iff (fl 1) fl1_symm fl1_submod hT r0 hr0
    have hdeg' : (Finset.univ.val.map fun v => T.degree v) = D + Multiset.replicate k 1 := hdeg
    rw [hdeg'] at h0
    refine ⟨by rw [I_eq_greedyEdgeSum]; exact h0.1, fun r hr => ?_⟩
    have h1 := LeanProofs.greedyTree_le_and_eq_iff (fl 1) fl1_symm fl1_submod hT r hr
    rw [hdeg'] at h1
    rw [I_eq_greedyEdgeSum]
    exact h1.2

end LeanProofs.OCP.GraphHunt2EulerLeaves
