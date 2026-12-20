import LeanProofs.OCP.GraphSearch.Upper

/-! Copied from open-conjectures-public problems/graph-search/lean/Ratio/Frame.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! A double star with an extra vertex attached to one center,
all the leaves of the other, and some leaves of its own. -/

namespace LeanProofs.OCP.GraphSearch
open SimpleGraph Finset
open scoped Classical
noncomputable section

structure Frame (V : Type*) (k : ℕ) where
  x : V
  y : V
  z : V
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  X : Finset V
  Y : Finset V
  E : Finset V
  xX : x ∉ X
  yX : y ∉ X
  zX : z ∉ X
  xY : x ∉ Y
  yY : y ∉ Y
  zY : z ∉ Y
  sub : E ⊆ Y
  sep : Disjoint X Y
  all : ∀ v, v = x ∨ v = y ∨ v = z ∨ v ∈ X ∨ v ∈ Y
  sizeX : #X = k
  sizeE : 1 ≤ #E
  balance : #E + k = #Y + 2
  large : 5 < k

theorem make_frame (V : Type*) [Fintype V] (h : 5 < p (Fintype.card V)) :
    Nonempty (Frame V (p (Fintype.card V))) := by
  let k := p (Fintype.card V)
  have big : 5 < k := h
  have n : 2*k+2 ≤ Fintype.card V ∧ Fintype.card V ≤ 2*k+3 := by unfold k p at big ⊢; omega
  let U := (univ : Finset V)
  have cu : #U = Fintype.card V := card_univ
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #U)
  have ex := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < #(U.erase x))
  have ey := card_erase_of_mem hy
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < #((U.erase x).erase y))
  let T := ((U.erase x).erase y).erase z
  have ct : #T = Fintype.card V - 3 := by
    unfold T
    rw [card_erase_of_mem hz,ey,ex,cu]
    omega
  obtain ⟨X,sx,cx⟩ := exists_subset_card_eq (by omega : k ≤ #T)
  let Y := T \ X
  have cy : #Y = #T - #X := card_sdiff_of_subset sx
  obtain ⟨E,se,ce⟩ := exists_subset_card_eq (by omega : #Y+2-k ≤ #Y)
  have nt : ∀ v ∈ T, v ≠ x ∧ v ≠ y ∧ v ≠ z := by
    intro v hv
    simp only [T,mem_erase] at hv
    exact ⟨hv.2.2.1,hv.2.1,hv.1⟩
  have sy : Y ⊆ T := sdiff_subset
  refine ⟨⟨x,y,z,(mem_erase.mp hy).1.symm,(mem_erase.mp (mem_erase.mp hz).2).1.symm,
    (mem_erase.mp hz).1.symm,X,Y,E,
    fun ht => (nt _ (sx ht)).1 rfl, fun ht => (nt _ (sx ht)).2.1 rfl,
    fun ht => (nt _ (sx ht)).2.2 rfl, fun ht => (nt _ (sy ht)).1 rfl,
    fun ht => (nt _ (sy ht)).2.1 rfl, fun ht => (nt _ (sy ht)).2.2 rfl,
    se,disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),?_,cx,
    by omega,by change #E + k = #Y + 2; omega,h⟩⟩
  intro v
  by_cases a : v = x
  · exact .inl a
  by_cases b : v = y
  · exact .inr (.inl b)
  by_cases c : v = z
  · exact .inr (.inr (.inl c))
  right; right; right
  by_cases d : v ∈ X
  · exact .inl d
  · exact .inr (mem_sdiff.mpr ⟨by simp [T,U,a,b,c],d⟩)

namespace Frame
variable {V : Type*} {k : ℕ} (t : Frame V k)

theorem xE : t.x ∉ t.E := fun h => t.xY (t.sub h)
theorem yE : t.y ∉ t.E := fun h => t.yY (t.sub h)
theorem zE : t.z ∉ t.E := fun h => t.zY (t.sub h)
theorem dis : Disjoint t.X t.E := Disjoint.mono_right t.sub t.sep

def forward (u v : V) : Prop :=
  (u = t.x ∧ (v = t.y ∨ v ∈ t.X)) ∨
  (u = t.y ∧ (v = t.z ∨ v ∈ t.Y)) ∨
  (u = t.z ∧ (v ∈ t.X ∨ v ∈ t.E))

def graph : SimpleGraph V where
  Adj u v := t.forward u v ∨ t.forward v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro v h
    have no : ¬t.forward v v := by
      rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
      · exact h.elim t.xy t.xX
      · exact h.elim t.yz t.yY
      · exact h.elim t.zX t.zE
    exact h.elim no no

theorem adjX (v : V) : t.graph.Adj t.x v ↔ v=t.y ∨ v ∈ t.X := by
  simp [graph,forward,t.xy,t.xz,t.xX,t.xY,t.xE]

theorem adjY (v : V) : t.graph.Adj t.y v ↔ v=t.x ∨ v=t.z ∨ v ∈ t.Y := by
  simp [graph,forward,t.xy.symm,t.yz,t.yX,t.yY,t.yE,or_comm,or_left_comm,or_assoc]

theorem adjZ (v : V) : t.graph.Adj t.z v ↔ v=t.y ∨ v ∈ t.X ∨ v ∈ t.E := by
  simp [graph,forward,t.xz.symm,t.yz.symm,t.zX,t.zY,t.zE,or_comm,or_left_comm,or_assoc]

theorem connected : t.graph.Connected := by
  have : Nonempty V := ⟨t.x⟩
  have to_all (v : V) : t.graph.Reachable t.y v := by
    have a := ((t.adjY t.x).mpr (.inl rfl)).reachable
    rcases t.all v with rfl|rfl|rfl|hx|hy
    · exact a
    · exact .refl _
    · exact ((t.adjY _).mpr (.inr (.inl rfl))).reachable
    · exact a.trans ((t.adjX _).mpr (.inr hx)).reachable
    · exact ((t.adjY _).mpr (.inr (.inr hy))).reachable
  exact ⟨fun u v => (to_all u).symm.trans (to_all v)⟩

end Frame
end
end LeanProofs.OCP.GraphSearch
