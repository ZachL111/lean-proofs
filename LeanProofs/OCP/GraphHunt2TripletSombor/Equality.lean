import LeanProofs.OCP.GraphHunt2TripletSombor.Edges
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Copied from open-conjectures-public problems/graph-hunt-2/triplet-sombor/lean/Triplet/Equality.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Equality forces all edges between two parts of sizes floor(n/2)
and ceil(n/2). Conversely every such graph attains the bound. -/
namespace LeanProofs.OCP.GraphHunt2TripletSombor
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Finset V}
local notation "N" => Fintype.card V

def cut (s : Finset V) : SimpleGraph V where
  Adj x y := (x ∈ s ∧ y ∉ s) ∨ (y ∈ s ∧ x ∉ s)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.2 e.1) (fun e => e.2 e.1)⟩

def Extremal (G : SimpleGraph V) : Prop := ∃ s : Finset V, s.card = N/2 ∧ G = cut s

omit [Fintype V] in
theorem cut_adj {x y : V} :
    (cut s).Adj x y ↔ (x ∈ s ∧ y ∉ s) ∨ (y ∈ s ∧ x ∉ s) := Iff.rfl

omit [Fintype V] in
theorem cut_free (s : Finset V) : NoTriangle (cut s) := by
  intro x y z a b c
  simp only [cut_adj] at a b c
  grind

theorem cut_degree {x : V} :
    (cut s).degree x = if x ∈ s then N-s.card else s.card := by
  have h : (cut s).neighborFinset x = if x ∈ s then sᶜ else s := by
    ext y
    by_cases hx : x ∈ s <;> simp [hx,cut_adj]
  rw [← card_neighborFinset_eq_degree, h]
  split
  · exact card_compl _
  · rfl

theorem cut_full (hn : 4 ≤ N) (hs : s.card=N/2) : Full (cut s) := by
  constructor
  · intro x
    rw [cut_degree,hs]
    split <;> omega
  · intro x y a
    rcases cut_adj.mp a with ⟨hx,hy⟩|⟨hy,hx⟩
    · exact Or.inr (by simp [cut_degree,hx,hy,hs])
    · exact Or.inl (by simp [cut_degree,hx,hy,hs])

omit [Fintype V] in
theorem free_iff : NoTriangle G ↔ G.CliqueFree 3 := by
  constructor
  · intro h s hs
    obtain ⟨_,_,_,a,b,c,_⟩ := is3Clique_iff.mp hs
    exact h a b c
  · exact fun h _ _ _ a b c => h _ (is3Clique_triple_iff.mpr ⟨a,b,c⟩)

theorem cut_connected (hn : 4 ≤ N) (hs : s.card=N/2) : (cut s).Connected := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (sᶜ : Finset V).card by rw [card_compl]; omega)
  have h := mem_compl.mp hv
  have a (x y : V) (i : x ∈ s) (j : y ∉ s) :=
    (cut_adj.mpr (Or.inl ⟨i,j⟩)).reachable
  let : Nonempty V := ⟨u⟩
  refine ⟨?_⟩
  intro x y
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · exact (a x v hx h).trans (a y v hy h).symm
    · exact a x y hx hy
  · by_cases hy : y ∈ s
    · exact (a y x hy hx).symm
    · exact (a u x hu hx).symm.trans (a u y hu hy)

theorem NoTriangle.extremal (h : NoTriangle G) (hn : 4 ≤ N) (full : Full G) :
    Extremal G := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < N by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [card_neighborFinset_eq_degree]; exact full.1 _)
  obtain ⟨x,hx⟩ : ∃ x, G.degree x=N/2 := by
    rcases full.2 ((G.mem_neighborFinset v _).mp hw) with e|e
    · exact ⟨v,e.1⟩
    · exact ⟨w,e.1⟩
  let s := G.neighborFinset x
  have c : s.card=N/2 := (G.card_neighborFinset_eq_degree x).trans hx
  have part (y : V) (hy : y ∈ s) : G.neighborFinset y = sᶜ := by
    have a := (G.mem_neighborFinset x _).mp hy
    have b := (full.2 a).total
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_compl.mpr (fun hz' => (disjoint_left.mp (h.disjoint a)) hz' hz)
    · rw [card_compl,c,G.card_neighborFinset_eq_degree]
      omega
  have cross (y z : V) (hy : y ∈ s) : G.Adj y z ↔ z ∉ s := by
    rw [← G.mem_neighborFinset,part y hy,mem_compl]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < s.card by omega)
  refine ⟨s,c,?_⟩
  ext y z
  rw [cut_adj]
  by_cases hy : y ∈ s
  · simp [hy, cross y z hy]
  · by_cases hz : z ∈ s
    · rw [G.adj_comm y z]
      simp [hz,cross z y hz]
    · have bad : ¬G.Adj y z := h ((cross p y hp).mpr hy) ((cross p z hp).mpr hz)
      simp [bad,hy,hz]

end
end LeanProofs.OCP.GraphHunt2TripletSombor
