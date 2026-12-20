import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! Copied from open-conjectures-public problems/graph-search/lean/Ratio/Basic.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Invariants for the sharp replacement of Graffiti.pc 422b. -/

namespace LeanProofs.OCP.GraphSearch
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {x y : V}

def Free (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬G.Adj x y

def Covers (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ T → x ∈ S ∨ ∃ y ∈ S, G.Adj y x

theorem free_iff : Free G S ↔ G.IsIndepSet S := by
  constructor
  · exact fun h _ hx _ hy _ => h hx hy
  · exact fun h _ hx _ hy a => h hx hy a.ne a

theorem Free.sub (h : Free G S) (p : T ⊆ S) : Free G T :=
  fun _ hx _ hy => h (p hx) (p hy)

theorem free_one (G : SimpleGraph V) (x : V) : Free G {x} := by
  intro u hu v hv
  simp only [mem_singleton] at hu hv
  exact fun a => a.ne (hu.trans hv.symm)

theorem Free.add (h : Free G S) (e : ∀ y ∈ S, ¬G.Adj y x) : Free G (insert x S) := by
  intro u hu v hv a
  rcases mem_insert.mp hu with rfl|p <;> rcases mem_insert.mp hv with rfl|q
  · exact a.ne rfl
  · exact e _ q a.symm
  · exact e _ p a
  · exact h p q a

theorem free_two (h : ¬G.Adj x y) : Free G {x,y} :=
  (free_one G y).add (fun z hz a => h (by rw [mem_singleton.mp hz] at a; exact a.symm))

variable [Fintype V]

def N (G : SimpleGraph V) (x : V) := G.neighborFinset x
def deg (G : SimpleGraph V) (x : V) := G.degree x
def Δ (G : SimpleGraph V) := G.maxDegree
def M (G : SimpleGraph V) := univ.filter fun x => deg G x = Δ G
def Q (G : SimpleGraph V) := (M G)ᶜ

@[simp] theorem mem_N : y ∈ N G x ↔ G.Adj x y := by simp [N]
@[simp] theorem card_N : #(N G x) = deg G x := G.card_neighborFinset_eq_degree _
@[simp] theorem mem_M : x ∈ M G ↔ deg G x = Δ G := by simp [M]
@[simp] theorem mem_Q : x ∈ Q G ↔ deg G x < Δ G := by
  have : deg G x ≤ Δ G := G.degree_le_maxDegree x
  rw [Q,mem_compl,mem_M]
  omega

theorem max_vertex (G : SimpleGraph V) [Nonempty V] : ∃ x, x ∈ M G := by
  obtain ⟨x,h⟩ := G.exists_maximal_degree_vertex
  exact ⟨x,mem_M.mpr h.symm⟩

theorem extend (h : Free G S) :
    ∃ T, S ⊆ T ∧ Free G T ∧ Covers G T univ := by
  let F := univ.filter (fun A : Finset V => S ⊆ A ∧ Free G A)
  have ex : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,Subset.rfl,h⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_max_image F card ex
  obtain ⟨sub,fr⟩ := (mem_filter.mp hT).2
  refine ⟨T,sub,fr,?_⟩
  intro x _
  by_cases e : x ∈ T
  · exact Or.inl e
  right
  by_contra no
  have h' := fr.add (x:=x) (fun y hy a => no ⟨y,hy,a⟩)
  have b := hm (insert x T) (mem_filter.mpr ⟨mem_univ _,
    sub.trans (subset_insert _ _),h'⟩)
  rw [card_insert_of_notMem e] at b
  omega

theorem maximal_iff :
    Maximal G.IsIndepSet S ↔ Free G S ∧ Covers G S univ := by
  rw [isMaximalIndepSet_iff,← free_iff]
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨T,sub,fr,c⟩ := extend h
    have e : T = S := Subset.antisymm (m T (free_iff.mp fr) sub) sub
    exact ⟨h,e ▸ c⟩
  · rintro ⟨h,c⟩
    refine ⟨h,?_⟩
    intro T ht sub x hx
    rcases c (mem_univ x) with z|⟨y,hy,a⟩
    · exact z
    · exact False.elim (ht (sub hy) hx a.ne a)

def alpha (G : SimpleGraph V) : ℕ :=
  (univ.filter (fun S : Finset V => S ⊆ M G ∧ Free G S)).sup card

theorem alpha_ge (h : Free G S) (s : S ⊆ M G) : #S ≤ alpha G :=
  Finset.le_sup (f:=card) (mem_filter.mpr ⟨mem_univ _,s,h⟩)

theorem alpha_pos (G : SimpleGraph V) [Nonempty V] : 1 ≤ alpha G := by
  obtain ⟨x,h⟩ := max_vertex G
  simpa using alpha_ge (free_one G x) (singleton_subset_iff.mpr h)

theorem alpha_le (G : SimpleGraph V) : alpha G ≤ #(M G) := by
  apply Finset.sup_le
  intro S hS
  exact card_le_card (mem_filter.mp hS).2.1

theorem dom_exists (G : SimpleGraph V) :
    ∃ n, ∃ S : Finset V, S ⊆ Q G ∧ Covers G S (Q G) ∧ #S = n :=
  ⟨_,Q G,Subset.rfl,fun _ hx => Or.inl hx,rfl⟩

def gamma (G : SimpleGraph V) := Nat.find (dom_exists G)

theorem domination (G : SimpleGraph V) :
    ∃ S : Finset V, S ⊆ Q G ∧ Covers G S (Q G) ∧ #S = gamma G :=
  Nat.find_spec (dom_exists G)

theorem gamma_le (s : S ⊆ Q G) (h : Covers G S (Q G)) : gamma G ≤ #S :=
  Nat.find_min' (dom_exists G) ⟨S,s,h,rfl⟩

theorem min_exists (G : SimpleGraph V) :
    ∃ n, ∃ S : Finset V, Maximal G.IsIndepSet S ∧ #S = n := by
  obtain ⟨T,_,fr,c⟩ := extend (G:=G) (S:=∅) (by simp [Free])
  exact ⟨_,T,maximal_iff.mpr ⟨fr,c⟩,rfl⟩

def i (G : SimpleGraph V) := Nat.find (min_exists G)

theorem minimum (G : SimpleGraph V) : ∃ S : Finset V, Free G S ∧ Covers G S univ ∧ #S = i G := by
  obtain ⟨S,h,e⟩ := Nat.find_spec (min_exists G)
  exact ⟨S,(maximal_iff.mp h).1,(maximal_iff.mp h).2,e⟩

theorem i_le (fr : Free G S) (c : Covers G S univ) : i G ≤ #S :=
  Nat.find_min' (min_exists G) ⟨S,maximal_iff.mpr ⟨fr,c⟩,rfl⟩

end
end LeanProofs.OCP.GraphSearch
