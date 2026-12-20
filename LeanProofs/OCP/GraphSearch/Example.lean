import LeanProofs.OCP.GraphSearch.Frame

/-! Copied from open-conjectures-public problems/graph-search/lean/Ratio/Example.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! The distinguished vertex is the unique vertex of maximum degree.
Deletion leaves a dominating pair. Every maximal independent set is large. -/

namespace LeanProofs.OCP.GraphSearch.Frame
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {k : ℕ} (t : Frame V k)

theorem outside {v : V} (h : v ∈ t.X ∨ v ∈ t.Y) :
    v ≠ t.x ∧ v ≠ t.y ∧ v ≠ t.z := by
  constructor
  · rintro rfl; exact h.elim t.xX t.xY
  constructor
  · rintro rfl; exact h.elim t.yX t.yY
  · rintro rfl; exact h.elim t.zX t.zY

theorem leaf_adj {v : V} (h : v ∈ t.X ∨ v ∈ t.Y) {u : V} (a : t.graph.Adj u v) :
    (u = t.x ∧ v ∈ t.X) ∨ (u = t.y ∧ v ∈ t.Y) ∨ (u = t.z ∧ (v ∈ t.X ∨ v ∈ t.E)) := by
  obtain ⟨n,m,b⟩ := t.outside h
  simpa only [graph,forward,n,m,b,false_and,false_or,or_false] using a

variable [Fintype V]

theorem dx : deg t.graph t.x = k+1 := by
  have e : N t.graph t.x = insert t.y t.X := by ext v; simp [t.adjX]
  rw [← card_N,e,card_insert_of_notMem t.yX,t.sizeX]

theorem dy : deg t.graph t.y = #t.Y+2 := by
  have e : N t.graph t.y = insert t.x (insert t.z t.Y) := by ext v; simp [t.adjY]
  rw [← card_N,e,card_insert_of_notMem (by simp [t.xz,t.xY]),card_insert_of_notMem t.zY]

theorem dz : deg t.graph t.z = k + #t.E + 1 := by
  have e : N t.graph t.z = insert t.y (t.X ∪ t.E) := by ext v; simp [t.adjZ]
  rw [← card_N,e,card_insert_of_notMem (by simp [t.yX,t.yE]),
    card_union_of_disjoint t.dis,t.sizeX]

theorem best (v : V) (ne : v ≠ t.z) : deg t.graph v < deg t.graph t.z := by
  rw [t.dz]
  have r := t.balance
  have s := t.sizeE
  have b := t.large
  rcases t.all v with rfl|rfl|e|h
  · rw [t.dx]; omega
  · rw [t.dy]; omega
  · contradiction
  have sub : N t.graph v ⊆ insert t.x ({t.y,t.z} : Finset V) := by
    intro u hu
    have a := t.leaf_adj h (mem_N.mp hu).symm
    simp only [mem_insert,mem_singleton]
    exact a.imp And.left (fun e => e.imp And.left And.left)
  have lim := card_le_card sub
  rw [card_N,card_insert_of_notMem (by simp [t.xy,t.xz]),card_pair t.yz] at lim
  omega

theorem max_set : M t.graph = {t.z} := by
  have : Nonempty V := ⟨t.z⟩
  have sub (v : V) (h : v ∈ M t.graph) : v = t.z := by
    by_contra ne
    have l : deg t.graph t.z ≤ Δ t.graph := t.graph.degree_le_maxDegree _
    have m := mem_M.mp h
    have := t.best v ne
    omega
  obtain ⟨w,hw⟩ := max_vertex t.graph
  have same := sub w hw
  ext v
  rw [mem_singleton]
  exact ⟨sub v,fun e => by rwa [e,← same]⟩

theorem denominator : denom t.graph ≤ 5 := by
  have a := alpha_le t.graph
  rw [t.max_set,card_singleton] at a
  have s : ({t.x,t.y} : Finset V) ⊆ Q t.graph := by
    simp [Q,t.max_set,t.xz.symm,t.yz.symm]
  have d : Covers t.graph {t.x,t.y} (Q t.graph) := by
    intro v hv
    rw [Q,t.max_set,mem_compl,mem_singleton] at hv
    rcases t.all v with rfl|rfl|e|hx|hy
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · contradiction
    · exact Or.inr ⟨t.x,by simp,(t.adjX _).mpr (.inr hx)⟩
    · exact Or.inr ⟨t.y,by simp,(t.adjY _).mpr (.inr (.inr hy))⟩
  have g := gamma_le s d
  rw [card_pair t.xy] at g
  have sq := Nat.pow_le_pow_left g 2
  unfold denom
  norm_num at sq
  omega

theorem lower : k ≤ i t.graph := by
  obtain ⟨S,f,c,e⟩ := minimum t.graph
  rw [← e]
  have leaves (hy : t.y ∉ S) (v : V) (hv : v ∈ t.Y) : v ∈ S ∨ (v ∈ t.E ∧ t.z ∈ S) := by
    rcases c (mem_univ v) with b|⟨u,hu,a⟩
    · exact .inl b
    have no : v ∉ t.X := fun h => disjoint_left.mp t.sep h hv
    rcases t.leaf_adj (.inr hv) a with ⟨_,h⟩|⟨rfl,_⟩|⟨rfl,h⟩
    · contradiction
    · contradiction
    · exact .inr ⟨h.resolve_left no,hu⟩
  have b := t.balance
  have m := t.sizeE
  have k6 := t.large
  by_cases z : t.z ∈ S
  · have x : t.x ∈ S := by
      rcases c (mem_univ t.x) with h|⟨v,hv,a⟩
      · exact h
      have u := (t.adjX v).mp a.symm
      have adj := (t.adjZ v).mpr (u.imp_right Or.inl)
      exact False.elim (f z hv adj)
    have y : t.y ∉ S := fun h => f x h ((t.adjX _).mpr (.inl rfl))
    have sub : insert t.x (insert t.z (t.Y \ t.E)) ⊆ S := by
      refine insert_subset x (insert_subset z ?_)
      intro v hv
      obtain ⟨h,h'⟩ := mem_sdiff.mp hv
      exact (leaves y v h).resolve_right (fun g => h' g.1)
    have r := card_le_card sub
    rw [card_insert_of_notMem (by simp [t.xz,t.xY]),card_insert_of_notMem (by simp [t.zY]),
      card_sdiff_of_subset t.sub] at r
    omega
  by_cases x : t.x ∈ S
  · have y : t.y ∉ S := fun h => f x h ((t.adjX _).mpr (.inl rfl))
    have ys : t.Y ⊆ S := fun v hv => (leaves y v hv).resolve_right (fun g => z g.2)
    have r := card_le_card (insert_subset x ys)
    rw [card_insert_of_notMem t.xY] at r
    omega
  · have sub : t.X ⊆ S := by
      intro v hv
      rcases c (mem_univ v) with q|⟨u,hu,a⟩
      · exact q
      rcases t.leaf_adj (.inl hv) a with ⟨rfl,_⟩|⟨_,w⟩|⟨rfl,_⟩
      · contradiction
      · exact False.elim (disjoint_left.mp t.sep hv w)
      · contradiction
    simpa [t.sizeX] using card_le_card sub

end
end LeanProofs.OCP.GraphSearch.Frame
