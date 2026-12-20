import LeanProofs.OCP.RenaudCompact.Compact
import LeanProofs.OCP.RenaudCompact.Statements

/-! # Theorem 1 of renaud-compact from the paper's Lean (`five_lower`, `six_lower`) -/

namespace LeanProofs.OCP.RenaudCompact

open Finset

theorem le_maxFreq {β : Type} [DecidableEq β] (G : Finset (Finset β)) (x : β) (hx : 1 ≤ Paper.freq G x) :
    Paper.freq G x ≤ Paper.maxFreq G := by
  apply Finset.le_sup (f := Paper.freq G)
  obtain ⟨A, hA⟩ := card_pos.mp (show 0 < #{A ∈ G | x ∈ A} from hx)
  obtain ⟨hAG, hxA⟩ := mem_filter.mp hA
  exact (show A ≤ G.sup id from Finset.le_sup (f := id) hAG) hxA

theorem maxFreq_famA : Paper.maxFreq Paper.famA = 4 := by decide
theorem maxFreq_famF : Paper.maxFreq Paper.famF = 4 := by decide

theorem no_embedding_A (g : Finset ℕ → Finset (Fin 3))
    (h : ∀ A ∈ Paper.famA, ∀ B ∈ Paper.famA, g A ⊆ g B ↔ A ⊆ B) : False := by
  have strict : ∀ A ∈ Paper.famA, ∀ B ∈ Paper.famA, A ⊂ B → (g A).card < (g B).card := by
    intro A ha B hb ab
    exact card_lt_card ⟨(h A ha B hb).mpr ab.1, fun p => ab.2 ((h B hb A ha).mp p)⟩
  have h0 : 0 < (g {1}).card := by
    by_contra e
    have z := card_eq_zero.mp (Nat.eq_zero_of_not_pos e)
    have sub : g {1} ⊆ g {2} := by rw [z]; exact empty_subset _
    exact (by decide : ¬ ({1} : Finset ℕ) ⊆ {2}) ((h {1} (by decide) {2} (by decide)).mp sub)
  have h1 := strict {1} (by decide) {1, 2} (by decide) (by decide)
  have h2 := strict {1, 2} (by decide) {1, 2, 3} (by decide) (by decide)
  have h3 := strict {1, 2, 3} (by decide) {1, 2, 3, 4} (by decide) (by decide)
  have h4 := card_le_univ (g {1, 2, 3, 4})
  rw [Fintype.card_fin] at h4
  omega

theorem theorem_1 : Paper.Theorem_1 := by
  refine ⟨⟨by unfold Paper.UC; decide, by decide, by decide, fun β _ G hG h5 hne => ?_⟩,
    ⟨by unfold Paper.UC; decide, by decide, fun β _ G hG h6 => ?_⟩,
    fun ⟨g, hg⟩ => no_embedding_A g hg, by decide, by decide, by decide, by decide,
    by unfold Paper.Separating; decide, by unfold Paper.Separating; decide⟩
  · obtain ⟨x, hx⟩ := five_lower (F := G) hG h5.ge hne
    rw [maxFreq_famA]
    exact hx.trans (le_maxFreq G x (by unfold Paper.freq; exact le_trans (by norm_num) hx))
  · obtain ⟨x, hx⟩ := six_lower (F := G) hG h6.ge
    rw [maxFreq_famF]
    exact hx.trans (le_maxFreq G x (by unfold Paper.freq; exact le_trans (by norm_num) hx))

end LeanProofs.OCP.RenaudCompact
