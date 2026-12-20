import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Max

/-! Copied from open-conjectures-public problems/frankl-extension/lean/Extension.lean at commit ba5d7c6
(namespace changed only).

Extension of any Bouchard witness under the half-frequency hypothesis
on smaller union-closed subfamilies. -/
namespace LeanProofs.OCP.FranklExtension
open Finset
variable {α : Type*} [DecidableEq α]

def UC (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def positive (F : Finset (Finset α)) (B : Finset α) :=
  F.filter (fun A => B ⊆ A)

def negative (F : Finset (Finset α)) (B : Finset α) :=
  F.filter (fun A => Disjoint B A)

def Good (F : Finset (Finset α)) (B : Finset α) : Prop :=
  (negative F B).card ≤ (positive F B).card

def Half (F : Finset (Finset α)) : Prop :=
  ∃ i, F.card ≤ 2 * (F.filter (fun S => i ∈ S)).card

omit [DecidableEq α] in
private lemma upper (C : Finset (Finset α)) (k : ℕ) (bound : k ≤ C.card) :
    ∃ D ⊆ C, D.card = k ∧ ∀ A ∈ D, ∀ S ∈ C, A ⊆ S → S ∈ D := by
  classical
  by_cases eq : k = C.card
  · exact ⟨C,Subset.rfl,eq.symm,fun _ _ _ hs _ => hs⟩
  obtain ⟨T,ht,small⟩ := C.exists_min_image Finset.card
    (card_pos.mp (by omega))
  have less := card_erase_of_mem ht
  obtain ⟨D,hd,size,h⟩ := upper (C.erase T) k (by omega)
  refine ⟨D,hd.trans (erase_subset _ _),size,?_⟩
  intro A ha S hs sub
  apply h A ha S _ sub
  refine mem_erase.mpr ⟨?_,hs⟩
  intro e
  have hat := mem_erase.mp (hd ha)
  subst S
  exact hat.1 (eq_of_subset_of_card_le sub (small A hat.2))
termination_by C.card
decreasing_by omega

private lemma cut {F : Finset (Finset α)} (h : UC F) {B : Finset α}
    (b : B.Nonempty) (k : ℕ) (bound : k ≤ (positive F B).card) :
    ∃ G ⊆ F, UC G ∧ G.card = (negative F B).card + k ∧
      (∀ i ∈ B, (G.filter (fun S => i ∈ S)).card ≤ k) ∧
      G ⊆ negative F B ∪ positive F B := by
  obtain ⟨D,hd,size,up⟩ := upper (positive F B) k bound
  let N := negative F B
  have dn : Disjoint N D := by
    refine disjoint_left.mpr ?_
    intro S hs sd
    obtain ⟨i,hi⟩ := b
    exact disjoint_left.mp (mem_filter.mp hs).2 hi ((mem_filter.mp (hd sd)).2 hi)
  have nf : N ⊆ F := filter_subset _ _
  have df : D ⊆ F := hd.trans (filter_subset _ _)
  refine ⟨N ∪ D,union_subset nf df,?_,?_,?_,union_subset_union Subset.rfl hd⟩
  · intro A ha S hs
    have hf := h A (union_subset nf df ha) S (union_subset nf df hs)
    rcases mem_union.mp ha with na|da
    · rcases mem_union.mp hs with ns|ds
      · exact mem_union_left _ (mem_filter.mpr ⟨hf,disjoint_union_right.mpr
          ⟨(mem_filter.mp na).2,(mem_filter.mp ns).2⟩⟩)
      · exact mem_union_right _ (up S ds _ (mem_filter.mpr
          ⟨hf,Subset.trans (mem_filter.mp (hd ds)).2 subset_union_right⟩) subset_union_right)
    · exact mem_union_right _ (up A da _ (mem_filter.mpr
        ⟨hf,Subset.trans (mem_filter.mp (hd da)).2 subset_union_left⟩) subset_union_left)
  · rw [card_union_of_disjoint dn, size]
  · intro i hi
    rw [← size]
    apply card_le_card
    intro A ha
    obtain ⟨m,hx⟩ := mem_filter.mp ha
    exact (mem_union.mp m).resolve_left (fun hn =>
      disjoint_left.mp (mem_filter.mp hn).2 hi hx)

private lemma lift_count {F G : Finset (Finset α)} {B : Finset α} {i : α}
    (g : G ⊆ negative F B ∪ positive F B) :
    (G.filter (fun S => i ∈ S)).card + (negative F (insert i B)).card ≤
      (negative F B).card + (positive F (insert i B)).card := by
  let N := negative F B
  let P := positive F (insert i B)
  have sub : (G.filter (fun S => i ∈ S)) ⊆ (N.filter (fun S => i ∈ S)) ∪ P := by
    intro A ha
    obtain ⟨m,hi⟩ := mem_filter.mp ha
    rcases mem_union.mp (g m) with n|p
    · exact mem_union_left _ (mem_filter.mpr ⟨n,hi⟩)
    · obtain ⟨hf,hb⟩ := mem_filter.mp p
      exact mem_union_right _ (mem_filter.mpr ⟨hf,insert_subset hi hb⟩)
  have sub' : negative F (insert i B) ⊆ N.filter (fun S => i ∉ S) := by
    intro A ha
    obtain ⟨hf,hb⟩ := mem_filter.mp ha
    obtain ⟨hi,dis⟩ := disjoint_insert_left.mp hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf,dis⟩,hi⟩
  have a := (card_le_card sub).trans (card_union_le _ _)
  have d := card_le_card sub'
  have e := card_filter_add_card_filter_not (s := N) (fun S => i ∈ S)
  change _ ≤ N.card + P.card
  omega

/-- A stuck nonempty witness gives a strictly smaller odd counterexample.
Equivalently the extension holds whenever all smaller odd UC subfamilies
of size at least three have the Frankl property. -/
theorem extend {F : Finset (Finset α)} {T B : Finset α}
    (h : UC F) (t : T ∈ F) (full : ∀ S ∈ F, S ⊆ T)
    (b : B.Nonempty) (prop : B ⊂ T) (good : Good F B)
    (oracle : ∀ G ⊆ F, UC G → 3 ≤ G.card → G.card < F.card →
      G.card = 2 * (negative F B).card - 1 → Half G) :
    ∃ i ∈ T, i ∉ B ∧ Good F (insert i B) := by
  let a := (negative F B).card
  by_cases small : a ≤ 1
  · obtain ⟨i,hi,hn⟩ := (ssubset_iff_of_subset prop.1).mp prop
    refine ⟨i,hi,hn,?_⟩
    have hp : 0 < (positive F (insert i B)).card :=
      card_pos.mpr ⟨T,mem_filter.mpr ⟨t,insert_subset hi prop.1⟩⟩
    have s : negative F (insert i B) ⊆ negative F B := by
      intro S hs
      obtain ⟨m,d⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨m,(disjoint_insert_left.mp d).2⟩
    exact (card_le_card s).trans (small.trans hp)
  change a ≤ (positive F B).card at good
  obtain ⟨G,g,u,size,cap,sub⟩ := cut h b (a-1) (by omega)
  obtain ⟨H,hf,_,hs,_,_⟩ := cut h b a good
  have sz := card_le_card hf
  change G.card = a + (a - 1) at size
  change H.card = a + a at hs
  obtain ⟨i,hi⟩ := oracle G g u (by omega) (by omega) (by unfold a at *; omega)
  have large : a ≤ (G.filter (fun S => i ∈ S)).card := by omega
  obtain ⟨X,hX⟩ := card_pos.mp (show 0 < (G.filter (fun S => i ∈ S)).card by omega)
  obtain ⟨hx,ix⟩ := mem_filter.mp hX
  refine ⟨i,full X (g hx) ix,fun ib => ?_,?_⟩
  · have c := cap i ib
    omega
  · have d := lift_count (i := i) sub
    change _ ≤ a + _ at d
    unfold Good
    omega

/-- Under Frankl on all nontrivial UC subfamilies a prescribed nonempty
witness can be extended through every larger size. -/
theorem all_sizes {F : Finset (Finset α)} {T B : Finset α}
    (h : UC F) (t : T ∈ F) (full : ∀ S ∈ F, S ⊆ T)
    (b : B.Nonempty) (sub : B ⊆ T) (good : Good F B)
    (oracle : ∀ G ⊆ F, UC G → 3 ≤ G.card → G.card < F.card → Half G)
    (k : ℕ) (le : B.card ≤ k) (upperBound : k ≤ T.card) :
    ∃ C, B ⊆ C ∧ C ⊆ T ∧ C.card = k ∧ Good F C := by
  by_cases eq : B.card = k
  · exact ⟨B, Subset.rfl, sub, eq, good⟩
  have strict : B ⊂ T :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => by subst B; omega⟩
  obtain ⟨i,hi,ni,more⟩ := extend h t full b strict good
    (fun G g u size lt _ => oracle G g u size lt)
  have len := card_insert_of_notMem ni
  obtain ⟨C,bc,ct,size,cg⟩ := all_sizes h t full (insert_nonempty i B)
    (insert_subset hi sub) more oracle k (by omega) upperBound
  exact ⟨C, (subset_insert i B).trans bc, ct, size, cg⟩
termination_by k-B.card
decreasing_by omega

end LeanProofs.OCP.FranklExtension
