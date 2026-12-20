import LeanProofs.OCP.DerivativeTree.Statements
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Proof of Lemma 3 of the derivative-tree paper: the argument of the ported `Pruning.lean` (`budget`,
`common_stage`, `retained`), restated for an arbitrary vertex type with pairwise disjoint child sets as in the
paper (the ported file assumed instead that children determine their parent through `D`). -/

namespace LeanProofs.OCP.DerivativeTree

open Finset
open scoped Classical

theorem lemma_3 : Lemma_3 := by
  intro V _ K w E B hdisj hw hE Bs h0 hs
  -- the stages increase
  have step : ∀ j, Bs j ⊆ Bs (j + 1) := by
    intro j
    induction j with
    | zero => rw [h0, hs 0]; exact Set.subset_union_left
    | succ j ih =>
      intro n hn
      rw [hs (j + 1)]
      rw [hs j] at hn
      rcases hn with hn | hn
      · exact Or.inl hn
      · refine Or.inr (le_trans hn (sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hw x))
        intro m hm
        simp only [mem_filter] at hm ⊢
        exact ⟨hm.1, ih hm.2⟩
  have mono : ∀ {i j}, i ≤ j → Bs i ⊆ Bs j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (step _)
  -- every finite part of `B_j` weighs at most `2B`
  have budget : ∀ j, ∀ I : Finset V, (↑I : Set V) ⊆ Bs j → ∑ n ∈ I, w n ≤ 2 * B := by
    have hB : 0 ≤ B := by simpa using hE ∅ (by simp)
    intro j
    induction j with
    | zero =>
      intro I hI
      have := hE I (h0 ▸ hI)
      linarith
    | succ j ih =>
      intro I hI
      let A := I.filter (fun n => n ∉ E)
      let T (n : V) := (K n).filter (· ∈ Bs j)
      have disj : Set.PairwiseDisjoint (A : Set V) T := by
        intro x _ y _ hxy
        exact disjoint_filter_filter (hdisj x y hxy)
      have hu : ∑ m ∈ A.biUnion T, w m ≤ 2 * B := by
        apply ih
        intro m hm
        obtain ⟨n, _, hn⟩ := mem_biUnion.mp hm
        exact (mem_filter.mp hn).2
      rw [sum_biUnion disj] at hu
      have ha : 2 * ∑ n ∈ A, w n ≤ 2 * B := by
        rw [mul_sum]
        refine le_trans (sum_le_sum ?_) hu
        intro n hn
        obtain ⟨hin, he⟩ := mem_filter.mp hn
        have := hI hin
        rw [hs j] at this
        exact this.resolve_left he
      have hb := hE (I.filter (· ∈ E)) (fun x hx => (mem_filter.mp hx).2)
      rw [← sum_filter_add_sum_filter_not I (· ∈ E) w]
      change (∑ n ∈ I.filter (· ∈ E), w n) + (∑ n ∈ A, w n) ≤ _
      linarith
  -- a finite subset of `B_∞` lies in one stage
  have common : ∀ I : Finset V, (↑I : Set V) ⊆ ⋃ j, Bs j → ∃ j, (↑I : Set V) ⊆ Bs j := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | @insert a I _ ih =>
      intro hI
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hI (mem_insert_self a I))
      obtain ⟨j, hj⟩ := ih (fun x hx => hI (mem_insert_of_mem hx))
      refine ⟨max k j, ?_⟩
      intro n hn
      rcases mem_insert.mp hn with rfl | hn
      · exact mono (le_max_left _ _) hk
      · exact mono (le_max_right _ _) (hj hn)
  refine ⟨fun I hI => ?_, fun n hn => ?_⟩
  · obtain ⟨j, hj⟩ := common I hI
    exact budget j I hj
  · obtain ⟨j, hj⟩ := common ((K n).filter (· ∈ ⋃ j, Bs j)) (fun x hx => (mem_filter.mp hx).2)
    by_contra! hge
    refine hn (Set.mem_iUnion.mpr ⟨j + 1, ?_⟩)
    rw [hs j]
    refine Or.inr (hge.trans (sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => hw m))
    intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, hj hm⟩

end LeanProofs.OCP.DerivativeTree
