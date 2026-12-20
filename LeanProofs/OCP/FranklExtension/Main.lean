import LeanProofs.OCP.FranklExtension.Extension
import LeanProofs.OCP.FranklExtension.Statements
import Mathlib.Order.SupClosed

/-! # Theorem 2 of frankl-extension from the paper's Lean (`extend`) -/

namespace LeanProofs.OCP.FranklExtension

open Finset

variable {β : Type} [DecidableEq β]

theorem neg_card (F : Finset (Finset β)) (B : Finset β) : (negative F B).card = Paper.a F B := by
  unfold negative Paper.a
  congr 1
  exact filter_congr fun A _ => disjoint_comm

theorem pos_card (F : Finset (Finset β)) (B : Finset β) : (positive F B).card = Paper.b F B := rfl

theorem good_iff (F : Finset (Finset β)) (B : Finset β) : Good F B ↔ Paper.Witness F B := by
  unfold Good Paper.Witness; rw [neg_card, pos_card]

theorem U_mem {F : Finset (Finset β)} (h : Paper.Fam F) : Paper.U F ∈ F := by
  have hne : F.Nonempty := by
    obtain ⟨x, hx⟩ := h.2
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    simp [Paper.U, e] at hx
  have hs : SupClosed (F : Set (Finset β)) := fun A hA C hC => h.1 A hA C hC
  simpa [Paper.U] using hs.finsetSup_mem hne (f := id) (fun i hi => hi)

theorem nonempty_row {G : Finset (Finset β)} (h : 2 ≤ G.card) : ∃ A ∈ G, A.Nonempty := by
  obtain ⟨A, hA, C, hC, hAC⟩ := one_lt_card.mp h
  by_cases e : A = ∅
  · refine ⟨C, hC, nonempty_iff_ne_empty.mpr fun e' => hAC (e.trans e'.symm)⟩
  · exact ⟨A, hA, nonempty_iff_ne_empty.mpr e⟩

theorem theorem_2 : Paper.Theorem_2 := by
  intro β _ F hF B hB hBU hW hno
  have hT := U_mem hF
  have full : ∀ S ∈ F, S ⊆ Paper.U F := fun S hS => le_sup (f := id) hS
  have good : Good F B := (good_iff F B).mpr hW
  have noext : ∀ i ∈ Paper.U F, i ∉ B → ¬ Good F (insert i B) := fun i hi hiB hg =>
    hno ⟨i, mem_sdiff.mpr ⟨hi, hiB⟩, (good_iff F _).mp hg⟩
  have ha : 2 ≤ Paper.a F B := by
    by_contra hsmall
    obtain ⟨i, hi, hiB, hg⟩ := extend hF.1 hT full hB hBU good
      (fun G _ _ h3 _ hsz => absurd hsz (by rw [neg_card]; omega))
    exact noext i hi hiB hg
  refine ⟨ha, ?_⟩
  by_contra hc
  obtain ⟨i, hi, hiB, hg⟩ := extend hF.1 hT full hB hBU good
    (fun G hG hUC h3 hlt hsz => by
      by_contra hhalf
      apply hc
      refine ⟨G, hG, ⟨hUC, nonempty_row (by omega), fun i => ?_⟩, by rw [hsz, neg_card], ?_⟩
      · have := not_exists.mp hhalf i
        unfold Paper.freq
        omega
      · rw [neg_card] at hsz; omega)
  exact noext i hi hiB hg

theorem theorem_2_nonvacuous : ∃ F : Finset (Finset ℕ), Paper.Fam F ∧
    ∃ B : Finset ℕ, B.Nonempty ∧ B ⊂ Paper.U F ∧ Paper.Witness F B := by
  refine ⟨{∅, {0}, {0, 1}}, ⟨by unfold Paper.UC; decide, ⟨0, by decide⟩⟩, {0}, ⟨0, by simp⟩,
    by decide, by unfold Paper.Witness; decide⟩

end LeanProofs.OCP.FranklExtension
