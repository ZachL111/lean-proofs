import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Fintype.Card

/-! Copied from open-conjectures-public problems/renaud-compact/lean/Compact.lean at commit ba5d7c6
(namespace changed only).

Five nonempty sets and six arbitrary sets. Formal checks of the counterexamples
to Renaud 2B (1991) and Bruhn--Schaudt Question 39 (arXiv:1309.3297). -/
namespace LeanProofs.OCP.RenaudCompact
open Finset

variable {α : Type*} [DecidableEq α]

def UC (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def freq (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter fun A => x ∈ A).card

private lemma chain {F : Finset (Finset α)} (h : UC F) (n : 5 ≤ F.card)
    (cap : ∀ x, freq F x ≤ 3) (x : α) :
    ∃ A ∈ F, ∃ B ∈ F, A ⊂ B ∧ x ∉ B := by
  have size := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  have hcap := cap x
  unfold freq at hcap
  have many : 1 < (F.filter (fun A => x ∉ A)).card := by omega
  obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp many
  obtain ⟨ha, xa⟩ := mem_filter.mp hA
  obtain ⟨hb, xb⟩ := mem_filter.mp hB
  have hu := h A ha B hb
  have xu : x ∉ A ∪ B := by simp [xa, xb]
  by_cases e : A = A ∪ B
  · exact ⟨B, hb, A ∪ B, hu, Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_right, fun p => hne (e.trans p.symm)⟩, xu⟩
  · exact ⟨A, ha, A ∪ B, hu, Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, e⟩, xu⟩

private lemma saturated {F : Finset (Finset α)} {x : α} (cap : freq F x ≤ 3)
    {A B T U : Finset α} (a : A ∈ F) (b : B ∈ F) (t : T ∈ F) (u : U ∈ F)
    (ab : A ⊂ B) (at' : A ≠ T) (bt : B ≠ T)
    (xa : x ∈ A) (xt : x ∈ T) (xu : x ∈ U) : U = A ∨ U = B ∨ U = T := by
  have sub : ({A,B,T} : Finset (Finset α)) ⊆ F.filter (fun S => x ∈ S) := by
    intro S hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨a,xa⟩
    · exact mem_filter.mpr ⟨b,ab.1 xa⟩
    · exact mem_filter.mpr ⟨t,xt⟩
  have size : ({A,B,T} : Finset (Finset α)).card = 3 := by
    rw [card_insert_of_notMem (by simp [(Finset.ssubset_iff_subset_ne.mp ab).2, at']),
      card_insert_of_notMem (by simp [bt]), card_singleton]
  have eq := eq_of_subset_of_card_le sub (size.symm ▸ cap : freq F x ≤
    ({A,B,T} : Finset (Finset α)).card)
  have mem : U ∈ ({A,B,T} : Finset (Finset α)) := eq.symm ▸ mem_filter.mpr ⟨u,xu⟩
  simpa using mem

omit [DecidableEq α] in
private lemma differ {A B : Finset α} {x : α} (p : x ∈ A) (q : x ∉ B) : A ≠ B :=
  fun h => q (h ▸ p)

/-- The maximum frequency is at least four, with no bound on the ground set. -/
theorem five_lower {F : Finset (Finset α)} (h : UC F) (n : 5 ≤ F.card)
    (ne : ∀ A ∈ F, A.Nonempty) : ∃ x, 4 ≤ freq F x := by
  by_contra bad
  have cap : ∀ x, freq F x ≤ 3 := fun x => Nat.le_of_not_gt (fun hx => bad ⟨x,hx⟩)
  obtain ⟨X, hX⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨x, hx⟩ := ne X hX
  obtain ⟨A,ha,B,hb,ab,xb⟩ := chain h n cap x
  obtain ⟨y,ya⟩ := ne A ha
  have yb := ab.1 ya
  let T := B ∪ X
  have ht : T ∈ F := h B hb X hX
  have xt : x ∈ T := mem_union_right _ hx
  have yt : y ∈ T := mem_union_left _ yb
  have bt : B ≠ T := (differ xt xb).symm
  obtain ⟨C,hc,D,hd,cd,yd⟩ := chain h n cap y
  have yc : y ∉ C := fun p => yd (cd.1 p)
  have dis : ∀ z ∈ C, z ∉ B := by
    intro z zc zb
    have zt : z ∈ T := mem_union_left _ zb
    rcases saturated (cap z) hc hd ht hb cd (differ yt yc).symm
      (differ yt yd).symm zc zt zb with e|e|e
    · exact differ yb yc e
    · exact differ yb yd e
    · exact bt e
  obtain ⟨z, zc⟩ := ne C hc
  obtain ⟨w, wb, wa⟩ := (ssubset_iff_of_subset ab.1).mp ab
  have wu : w ∉ A ∪ C := fun p => (mem_union.mp p).elim wa (fun wc => dis _ wc wb)
  have zu : z ∈ A ∪ C := mem_union_right _ zc
  have yu : y ∈ A ∪ C := mem_union_left _ ya
  have wt : w ∈ T := mem_union_left _ wb
  have at' : A ≠ T := (differ wt wa).symm
  rcases saturated (cap y) ha hb ht (h A ha C hc) ab at' bt ya yt yu with e|e|e
  · exact differ zu (fun za => dis z zc (ab.1 za)) e
  · exact differ wb wu e.symm
  · exact differ wt wu e.symm

theorem six_lower {F : Finset (Finset α)} (h : UC F) (n : 6 ≤ F.card) :
    ∃ x, 4 ≤ freq F x := by
  have h' : UC (F.erase ∅) := by
    intro A a B b
    obtain ⟨na,ha⟩ := mem_erase.mp a
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr na
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨x,mem_union_left _ hx⟩,
      h A ha B (mem_erase.mp b).2⟩
  have n' : 5 ≤ (F.erase ∅).card := by rw [card_erase_eq_ite]; split <;> omega
  obtain ⟨x,hx⟩ := five_lower h' n' (fun _ a => nonempty_iff_ne_empty.mpr (mem_erase.mp a).1)
  refine ⟨x, hx.trans (card_le_card ?_)⟩
  intro A a
  obtain ⟨a,b⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨(mem_erase.mp a).2,b⟩

abbrev Row := Finset (Fin 4)
def five : Finset Row := {{0}, {1}, {0,1}, {0,1,2}, {0,1,2,3}}
def six : Finset Row := insert ∅ five

theorem table5 : five.card = 5 ∧ UC five ∧ (∀ A ∈ five, A ≠ ∅) ∧
    (∀ x, freq five x ≤ 4) ∧ freq five 0 = 4 := by
  unfold UC
  decide

theorem table6 : six.card = 6 ∧ UC six ∧ (∀ x, freq six x ≤ 4) ∧ freq six 0 = 4 ∧
    (∀ x, 0 < freq six x) ∧
    (∀ x y : Fin 4, x ≠ y → ∃ A ∈ six, (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)) ∧
    six.card ≤ 2 ^ (Fintype.card (Fin 4) - 1) := by
  unfold UC
  decide

/-- No inclusion-order representation in a three-cube, even allowing empty rows. -/
theorem no_embedding (g : Row → Finset (Fin 3))
    (h : ∀ A ∈ five, ∀ B ∈ five, g A ⊆ g B ↔ A ⊆ B) : False := by
  have strict : ∀ A ∈ five, ∀ B ∈ five, A ⊂ B → (g A).card < (g B).card := by
    intro A ha B hb ab
    exact card_lt_card ⟨(h A ha B hb).mpr ab.1, fun p => ab.2 ((h B hb A ha).mp p)⟩
  have h0 : 0 < (g {0}).card := by
    by_contra e
    have z := card_eq_zero.mp (Nat.eq_zero_of_not_pos e)
    have sub : g {0} ⊆ g {1} := by rw [z]; exact empty_subset _
    exact (by decide : ¬ ({0} : Row) ⊆ {1}) ((h {0} (by decide) {1} (by decide)).mp sub)
  have h1 := strict {0} (by decide) {0,1} (by decide) (by decide)
  have h2 := strict {0,1} (by decide) {0,1,2} (by decide) (by decide)
  have h3 := strict {0,1,2} (by decide) {0,1,2,3} (by decide) (by decide)
  have h4 := card_le_univ (g {0,1,2,3})
  rw [Fintype.card_fin] at h4
  omega

end LeanProofs.OCP.RenaudCompact
