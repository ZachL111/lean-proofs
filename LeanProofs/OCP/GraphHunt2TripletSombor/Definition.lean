import LeanProofs.OCP.GraphHunt2TripletSombor.Triples
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Copied from open-conjectures-public problems/graph-hunt-2/triplet-sombor/lean/Triplet/Definition.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Identify the center-based formula for triples with connectivity
of Mathlib induced subgraphs on the actual three-element subsets. -/
namespace LeanProofs.OCP.GraphHunt2TripletSombor
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {s : Finset V}

theorem centered_iff (hc : s.card=3) :
    (∃ x, Center G s x) ↔ (G.induce (↑s : Set V)).Connected := by
  constructor
  · rintro ⟨x,hx,adj⟩
    let v : (↑s : Set V) := ⟨x,hx⟩
    let : Nonempty (↑s : Set V) := ⟨v⟩
    have path (y : (↑s : Set V)) : (G.induce (↑s : Set V)).Reachable v y := by
      by_cases eq : y.val = x
      · have e : y=v := Subtype.ext eq
        rw [e]
      · exact (show (G.induce (↑s : Set V)).Adj v y from adj y y.property eq).reachable
    exact ⟨fun y z => (path y).symm.trans (path z)⟩
  · intro conn
    let : Nontrivial (↑s : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by
      simp [hc])
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    have next (p : V) (hp : p ∈ s) : ∃ q ∈ s, G.Adj p q := by
      obtain ⟨q,a⟩ := conn.preconnected.exists_adj_of_nontrivial ⟨p,hp⟩
      exact ⟨q,q.property,a⟩
    obtain ⟨y,hy,a⟩ := next x hx
    obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({x,y} : Finset V)) (t := s) (by rw [hc,card_pair a.ne]; decide)
    simp only [mem_insert,mem_singleton,not_or] at nz
    have eq : ({x,y,z} : Finset V) = s := by
      apply eq_of_subset_of_card_le
      · intro u hu
        simp only [mem_insert,mem_singleton] at hu
        rcases hu with rfl|rfl|rfl <;> assumption
      · rw [hc,card_eq_three.mpr ⟨x,y,z,a.ne,Ne.symm nz.1,Ne.symm nz.2,rfl⟩]
    have cases3 (w : V) (hw : w ∈ s) : w=x ∨ w=y ∨ w=z := by
      rw [← eq] at hw
      simpa only [mem_insert,mem_singleton] using hw
    obtain ⟨w,hw,b⟩ := next z hz
    rcases cases3 w hw with rfl|rfl|rfl
    · refine ⟨_,hw,fun p hp n => ?_⟩
      rcases cases3 p hp with rfl|rfl|rfl
      · exact (n rfl).elim
      · exact a
      · exact b.symm
    · refine ⟨_,hw,fun p hp n => ?_⟩
      rcases cases3 p hp with rfl|rfl|rfl
      · exact a.symm
      · exact (n rfl).elim
      · exact b.symm
    · exact (b.ne rfl).elim

variable [Fintype V]

/-- The sum on connected induced three-vertex subsets with degrees in G. -/
def index (G : SimpleGraph V) :=
  ∑ s ∈ (powersetCard 3 (univ : Finset V)).filter
      (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x:ℝ)^2)

theorem index_eq (G : SimpleGraph V) : index G = TSO G := by
  unfold index TSO weight
  apply sum_congr _ (fun _ _ => rfl)
  ext s
  rw [mem_filter,mem_powersetCard,mem_triples]
  simp only [subset_univ,true_and]
  by_cases h : s.card=3
  · rw [centered_iff h]
  · simp [h]

end
end LeanProofs.OCP.GraphHunt2TripletSombor
