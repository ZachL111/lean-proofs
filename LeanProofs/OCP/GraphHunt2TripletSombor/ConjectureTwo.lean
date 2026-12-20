import LeanProofs.OCP.GraphHunt2TripletSombor.Equality
import LeanProofs.OCP.GraphHunt2TripletSombor.Definition

/-! Copied from open-conjectures-public problems/graph-hunt-2/triplet-sombor/lean/Triplet.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Ding, Zuo and Jahanbani, MATCH 98 (2027), Conjecture 2.
We include all triangle-free graphs in the upper bound. -/
namespace LeanProofs.OCP.GraphHunt2TripletSombor
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
local notation "N" => Fintype.card V

/-- The value and equality case over arbitrary triangle-free graphs. -/
theorem bound (hn : 4 ≤ N) (hf : G.CliqueFree 3) :
    index G ≤ optimum N / 2 ∧ (index G = optimum N / 2 ↔ Extremal G) := by
  rw [index_eq]
  have h := free_iff.mpr hf
  obtain ⟨le,e⟩ := h.sharp hn
  refine ⟨by linarith,fun eq => h.extremal hn (e.mp (by linarith)),?_⟩
  rintro ⟨s,hs,rfl⟩
  have r := e.mpr (cut_full hn hs)
  linarith

/-- The maximum is attained by a connected graph on the same vertex type. -/
theorem attained (hn : 4 ≤ N) :
    ∃ H : SimpleGraph V, H.Connected ∧ H.CliqueFree 3 ∧ index H = optimum N / 2 := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show N/2 ≤ (univ : Finset V).card by rw [card_univ]; omega)
  have h := free_iff.mp (cut_free s)
  exact ⟨cut s,cut_connected hn hs,h,(bound hn h).2.mpr ⟨s,hs,rfl⟩⟩

/-- Exact connected version. The maximizing graphs are precisely the cuts
with smaller side of cardinality floor(n/2) and all cross edges present. -/
theorem conjecture_two (hn : 4 ≤ N) (hf : G.CliqueFree 3) :
    (G.Connected ∧ ∀ H : SimpleGraph V, H.Connected → H.CliqueFree 3 → index H ≤ index G) ↔
      ∃ s : Finset V, s.card = N/2 ∧
        ∀ x y, G.Adj x y ↔ (x ∈ s ∧ y ∉ s) ∨ (y ∈ s ∧ x ∉ s) := by
  constructor
  · rintro ⟨_,best⟩
    obtain ⟨H,c,f,eq⟩ := attained hn
    obtain ⟨s,hs,rfl⟩ := (bound hn hf).2.mp
      (le_antisymm (bound hn hf).1 (eq ▸ best H c f))
    exact ⟨s,hs,fun _ _ => cut_adj⟩
  · rintro ⟨s,hs,e⟩
    have eg : G = cut s := by ext x y; exact e x y
    subst G
    exact ⟨cut_connected hn hs, fun _ _ a =>
      (bound hn a).1.trans_eq ((bound hn hf).2.mpr ⟨s,hs,rfl⟩).symm⟩

/-- Even across different vertex types the optimal graphs are isomorphic.
The fiber equivalence follows EulerDiameter.same_chain in this repository. -/
theorem unique {U : Type*} [Fintype U] {H : SimpleGraph U}
    (hG : Extremal G) (hH : Extremal H) (e : N=Fintype.card U) :
    Nonempty (G.Iso H) := by
  obtain ⟨s,hs,rfl⟩ := hG
  obtain ⟨t,ht,rfl⟩ := hH
  let f (x : V) := decide (x ∈ s)
  let g (x : U) := decide (x ∈ t)
  have same (i : Bool) : Fintype.card {x // f x = i} = Fintype.card {x // g x = i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    cases i
    · have a : univ.filter (fun x => f x = false) = sᶜ := by ext; simp [f]
      have b : univ.filter (fun x => g x = false) = tᶜ := by ext; simp [g]
      rw [a,b,card_compl,card_compl,hs,ht,e]
    · have a : univ.filter (fun x => f x = true) = s := by ext; simp [f]
      have b : univ.filter (fun x => g x = true) = t := by ext; simp [g]
      rw [a,b,hs,ht,e]
  let p := fun i => Fintype.equivOfCardEq (same i)
  let E := ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight p)).trans
    (Equiv.sigmaFiberEquiv g)
  have h (x : V) : g (E x) = f x := (p (f x) ⟨x,rfl⟩).property
  have he (x : V) : E x ∈ t ↔ x ∈ s := by
    simpa only [g,f,decide_eq_true_eq] using (show g (E x)=true ↔ f x=true by rw [h])
  refine ⟨⟨E,?_⟩⟩
  intro x y
  simp only [cut_adj, he]

end
end LeanProofs.OCP.GraphHunt2TripletSombor
