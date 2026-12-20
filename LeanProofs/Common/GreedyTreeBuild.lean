import LeanProofs.Common.GreedyTreeRoot
import LeanProofs.Common.GreedyTreeRearr
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat

/-!
# The sorted realization of a tree degree list

For a decreasing list `l = [d₀, d₁, …, d_{n-1}]` of positive integers with sum `2(n-1)`, vertex `i` owns
`slots i = dᵢ - [i ≠ 0]` parent slots, allocated in order; `cum i` is the number of slots of the vertices
`0, …, i`, and the owner `o j` of slot `j` (`1 ≤ j ≤ n - 1`) is the least `i` with `j ≤ cum i`. Vertex `j` is
joined to `o j`. This is the realization in the proof of euler-leaves Lemma 3 and elliptic-trees Theorem 3.
-/

namespace LeanProofs.GreedyTree

open SimpleGraph Finset

section build

variable (l : List ℕ)

/-- The degree of vertex `i` in the sorted list (`0` past the end). -/
def bd (i : ℕ) : ℕ := l.getD i 0

/-- The number of parent slots of vertex `i`. -/
def slots (i : ℕ) : ℕ := bd l i - if i = 0 then 0 else 1

/-- The number of parent slots of the vertices `0, …, i`. -/
def cum (i : ℕ) : ℕ := ∑ m ∈ range (i + 1), slots l m

open Classical in
/-- The owner of slot `j`: the least `i` with `j ≤ cum i` (`0` if there is none). -/
noncomputable def owner (j : ℕ) : ℕ := if h : ∃ i, j ≤ cum l i then Nat.find h else 0

variable {l}

theorem cum_succ (i : ℕ) : cum l (i + 1) = cum l i + slots l (i + 1) := by
  unfold cum; rw [Finset.sum_range_succ]

theorem cum_zero : cum l 0 = bd l 0 := by simp [cum, slots]

theorem cum_mono {i i' : ℕ} (h : i ≤ i') : cum l i ≤ cum l i' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [cum_succ]; omega

theorem sum_range_getD (l : List ℕ) : ∑ m ∈ range l.length, l.getD m 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; ring

theorem getD_of_lt (l : List ℕ) {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_of_ge (l : List ℕ) {i : ℕ} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

variable {n : ℕ}

/-- The hypotheses on the list. -/
structure Good (l : List ℕ) (n : ℕ) : Prop where
  sorted : l.Pairwise (· ≥ ·)
  length : l.length = n
  pos : ∀ x ∈ l, 1 ≤ x
  sum : l.sum = 2 * (n - 1)
  two : 2 ≤ n

theorem Good.bd_pos (hl : Good l n) {i : ℕ} (hi : i < n) : 1 ≤ bd l i := by
  unfold bd
  rw [getD_of_lt l (hl.length ▸ hi)]
  exact hl.pos _ (List.getElem_mem _)

theorem Good.bd_anti (hl : Good l n) {i i' : ℕ} (h : i ≤ i') : bd l i' ≤ bd l i := by
  unfold bd
  by_cases hi' : i' < l.length
  · rw [getD_of_lt l hi', getD_of_lt l (by omega)]
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hl.sorted i i' (by omega) hi' hlt
  · rw [getD_of_ge l (by omega)]; exact Nat.zero_le _

theorem Good.cum_add (hl : Good l n) (k : ℕ) (hk : k + 1 ≤ n) :
    cum l k + k = ∑ m ∈ range (k + 1), bd l m := by
  induction k with
  | zero => simp [cum, slots]
  | succ k ih =>
    rw [cum_succ, Finset.sum_range_succ, ← ih (by omega)]
    have := hl.bd_pos (i := k + 1) (by omega)
    simp only [slots, if_neg (Nat.succ_ne_zero k)]
    omega

theorem Good.cum_last (hl : Good l n) : cum l (n - 1) = n - 1 := by
  have h := hl.cum_add (n - 1) (by have := hl.two; omega)
  rw [Nat.sub_add_cancel (by have := hl.two; omega)] at h
  have hs : ∑ m ∈ range n, bd l m = 2 * (n - 1) := by
    unfold bd; rw [← hl.length, sum_range_getD, hl.sum, hl.length]
  rw [hs] at h
  omega

theorem Good.cum_stable (hl : Good l n) {j : ℕ} (hj : bd l j ≤ 1) :
    ∀ k, cum l (j + k) = cum l j := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, cum_succ, ih]
    have := hl.bd_anti (i := j) (i' := j + k + 1) (by omega)
    simp only [slots, if_neg (Nat.succ_ne_zero _)]
    omega

theorem Good.cum_ge (hl : Good l n) : ∀ i, 2 ≤ bd l i → i + 2 ≤ cum l i := by
  intro i
  induction i with
  | zero => intro h; rw [cum_zero]; omega
  | succ i ih =>
    intro h
    have := ih (le_trans h (hl.bd_anti (Nat.le_succ i)))
    rw [cum_succ]
    simp only [slots, if_neg (Nat.succ_ne_zero _)]
    omega

/-- Every slot `1 ≤ j ≤ n - 1` lies among the slots of the vertices before `j`. -/
theorem Good.le_cum_pred (hl : Good l n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    j ≤ cum l (j - 1) := by
  by_cases h : 2 ≤ bd l (j - 1)
  · have := hl.cum_ge (j - 1) h; omega
  · have hs := hl.cum_stable (j := j - 1) (by omega) (n - 1 - (j - 1))
    rw [show j - 1 + (n - 1 - (j - 1)) = n - 1 by omega, hl.cum_last] at hs
    omega

theorem owner_spec {j i : ℕ} (hj : j ≤ cum l i) :
    j ≤ cum l (owner l j) ∧ owner l j ≤ i ∧ ∀ i' < owner l j, cum l i' < j := by
  have hex : ∃ i, j ≤ cum l i := ⟨i, hj⟩
  unfold owner
  rw [dif_pos hex]
  exact ⟨Nat.find_spec hex, Nat.find_min' hex hj, fun i' hi' => by
    have := Nat.find_min hex hi'; omega⟩

theorem owner_eq_iff {j i : ℕ} (hj : j ≤ cum l i) (hlo : i = 0 ∨ cum l (i - 1) < j) :
    owner l j = i := by
  obtain ⟨h1, h2, h3⟩ := owner_spec hj
  rcases Nat.eq_or_lt_of_le h2 with h | h
  · exact h
  · exfalso
    rcases hlo with rfl | hlo
    · omega
    · have := cum_mono (l := l) (show owner l j ≤ i - 1 by omega); omega

theorem Good.owner_lt (hl : Good l n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) : owner l j < j := by
  have := (owner_spec (hl.le_cum_pred hj1 hjn)).2.1; omega

theorem owner_mono {j j' : ℕ} (h : j ≤ j') (i : ℕ) (hj' : j' ≤ cum l i) : owner l j ≤ owner l j' := by
  have hj : j ≤ cum l i := le_trans h hj'
  obtain ⟨-, -, h3⟩ := owner_spec hj
  obtain ⟨h1', -, -⟩ := owner_spec hj'
  by_contra hc
  have := h3 (owner l j') (by omega); omega

/-- The slots of vertex `i` are the `j` with `lo i < j ≤ cum i`. -/
theorem Good.owner_eq_iff' (hl : Good l n) {i j : ℕ} (hi : i ≤ n - 1) :
    (1 ≤ j ∧ j ≤ n - 1 ∧ owner l j = i) ↔
      ((if i = 0 then 0 else cum l (i - 1)) < j ∧ j ≤ cum l i) := by
  constructor
  · rintro ⟨hj1, hjn, rfl⟩
    have hjc : j ≤ cum l (n - 1) := by rw [hl.cum_last]; exact hjn
    obtain ⟨h1, -, h3⟩ := owner_spec hjc
    refine ⟨?_, h1⟩
    split_ifs with h0
    · omega
    · exact h3 _ (by omega)
  · rintro ⟨hlo, hj⟩
    have hcn : cum l i ≤ n - 1 := hl.cum_last ▸ cum_mono hi
    refine ⟨by split_ifs at hlo <;> omega, by omega, owner_eq_iff hj ?_⟩
    split_ifs at hlo with h0
    · exact Or.inl h0
    · exact Or.inr hlo

end build

section graph

variable {l : List ℕ} {n : ℕ}

/-- The sorted realization on `Fin n`: vertex `j ≥ 1` is joined to the owner of slot `j`. -/
def buildGraph (l : List ℕ) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => 1 ≤ y.val ∧ owner l y.val = x.val

noncomputable instance buildGraphDec (l : List ℕ) (n : ℕ) : DecidableRel (buildGraph l n).Adj := Classical.decRel _

theorem buildGraph_adj {x y : Fin n} : (buildGraph l n).Adj x y ↔ x ≠ y ∧
    ((1 ≤ y.val ∧ owner l y.val = x.val) ∨ (1 ≤ x.val ∧ owner l x.val = y.val)) := by
  simp [buildGraph, SimpleGraph.fromRel_adj]

/-- The parent map of the realization. -/
noncomputable def bpar (l : List ℕ) (n : ℕ) (j : Fin n) : Fin n :=
  if h : owner l j.val < n then ⟨owner l j.val, h⟩ else j

theorem Good.bpar_val (hl : Good l n) {j : Fin n} (hj : 1 ≤ j.val) : (bpar l n j).val = owner l j.val := by
  have := hl.owner_lt hj (by omega : j.val ≤ n - 1)
  simp [bpar, show owner l j.val < n by omega]

/-- The root `0`. -/
def root0 (hl : Good l n) : Fin n := ⟨0, by have := hl.two; omega⟩

theorem Good.isParentMap (hl : Good l n) :
    IsParentMap (buildGraph l n) (root0 hl) (bpar l n) (fun j => j.val) := by
  intro v hv
  have hv1 : 1 ≤ v.val := by
    rcases Nat.eq_zero_or_pos v.val with h | h
    · exact absurd (Fin.ext h) hv
    · exact h
  have hlt := hl.owner_lt hv1 (by omega)
  refine ⟨buildGraph_adj.mpr ⟨fun h => ?_, Or.inl ⟨hv1, (hl.bpar_val hv1).symm⟩⟩, ?_⟩
  · have := congrArg Fin.val h; rw [hl.bpar_val hv1] at this; omega
  · show (bpar l n v).val < v.val
    rw [hl.bpar_val hv1]; exact hlt

theorem Good.reach (hl : Good l n) :
    ∀ k, ∀ j : Fin n, j.val = k → (buildGraph l n).Reachable (root0 hl) j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro j hj
  by_cases hj0 : j = root0 hl
  · subst hj0; exact SimpleGraph.Reachable.refl _
  · obtain ⟨hadj, hlt⟩ := hl.isParentMap j hj0
    exact (ih _ (hj ▸ hlt) _ rfl).trans hadj.reachable

theorem Good.connected (hl : Good l n) : (buildGraph l n).Connected := by
  haveI : Nonempty (Fin n) := ⟨root0 hl⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ((hl.reach _ u rfl).symm).trans (hl.reach _ v rfl), inferInstance⟩

theorem Good.edges (hl : Good l n) :
    (univ.erase (root0 hl)).image (fun v => s(bpar l n v, v)) = (buildGraph l n).edgeFinset := by
  ext e
  constructor
  · intro he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (hl.isParentMap v (Finset.ne_of_mem_erase hv)).1
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, buildGraph_adj] at he
    rw [Finset.mem_image]
    rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨y, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, ?_⟩
      · rw [h] at h1; simp [root0] at h1
      · rw [show bpar l n y = x from Fin.ext (by rw [hl.bpar_val h1, h2])]
    · refine ⟨x, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, ?_⟩
      · rw [h] at h1; simp [root0] at h1
      · rw [show bpar l n x = y from Fin.ext (by rw [hl.bpar_val h1, h2]), Sym2.eq_swap]

theorem Good.isTree (hl : Good l n) : (buildGraph l n).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hl.connected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← hl.edges,
    Finset.card_image_of_injOn (edge_injOn hl.isParentMap), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have := hl.two; omega

theorem Good.card_owned (hl : Good l n) (i : Fin n) :
    ((univ.erase (root0 hl)).filter (fun j => bpar l n j = i)).card = slots l i.val := by
  have hi : i.val ≤ n - 1 := by omega
  have hmap : ((univ.erase (root0 hl)).filter (fun j => bpar l n j = i)).map Fin.valEmbedding =
      Finset.Ioc (if i.val = 0 then 0 else cum l (i.val - 1)) (cum l i.val) := by
    ext m
    rw [Finset.mem_map, Finset.mem_Ioc, ← hl.owner_eq_iff' hi]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, Finset.mem_erase] at hj
      have hj1 : 1 ≤ j.val := by
        rcases Nat.eq_zero_or_pos j.val with h | h
        · exact absurd (Fin.ext h) hj.1.1
        · exact h
      refine ⟨hj1, by simp; omega, ?_⟩
      show owner l j.val = i.val
      rw [← hl.bpar_val hj1, hj.2]
    · rintro ⟨hm1, hmn, hmo⟩
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_erase]
      refine ⟨⟨fun h => ?_, Finset.mem_univ _⟩, Fin.ext ?_⟩
      · have := congrArg Fin.val h; simp [root0] at this; omega
      · rw [hl.bpar_val (j := ⟨m, _⟩) hm1]; exact hmo
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ioc]
  split_ifs with h0
  · rw [h0, cum_zero]; simp [slots]
  · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    rw [hk, cum_succ]; simp

theorem Good.degree (hl : Good l n) (i : Fin n) : (buildGraph l n).degree i = bd l i.val := by
  have h1 := card_children hl.isTree hl.isParentMap i
  rw [hl.card_owned i] at h1
  have hb := hl.bd_pos i.isLt
  by_cases h0 : i = root0 hl
  · rw [if_pos h0] at h1
    have : i.val = 0 := by rw [h0]; rfl
    simp only [slots, this, if_true, Nat.sub_zero] at h1 ⊢
    omega
  · rw [if_neg h0] at h1
    have hpos : 1 ≤ (buildGraph l n).degree i := by
      have := (hl.isParentMap i h0).1
      exact Finset.card_pos.mpr ⟨bpar l n i, (SimpleGraph.mem_neighborFinset _ _ _).mpr this.symm⟩
    have : i.val ≠ 0 := fun h => h0 (Fin.ext h)
    simp only [slots, this, if_false] at h1
    omega

theorem Good.degreeMultiset (hl : Good l n) :
    (univ.val.map fun v => (buildGraph l n).degree v) = (l : Multiset ℕ) := by
  simp only [hl.degree, Fin.univ_val_map]
  congr 1
  apply List.ext_getElem
  · rw [List.length_ofFn, hl.length]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    exact getD_of_lt l h2

theorem Good.noInv (hl : Good l n) : NoInv (pairMS (buildGraph l n) (root0 hl) (bpar l n)) := by
  intro x hx y hy hxy
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
  have hv0 := Finset.ne_of_mem_erase (Finset.mem_val.mp hv)
  have hw0 := Finset.ne_of_mem_erase (Finset.mem_val.mp hw)
  have hv1 : 1 ≤ v.val := by
    rcases Nat.eq_zero_or_pos v.val with h | h
    · exact absurd (Fin.ext h) hv0
    · exact h
  have hw1 : 1 ≤ w.val := by
    rcases Nat.eq_zero_or_pos w.val with h | h
    · exact absurd (Fin.ext h) hw0
    · exact h
  simp only [hl.degree, hl.bpar_val hv1, hl.bpar_val hw1] at hxy ⊢
  have ho : owner l v.val < owner l w.val := by
    by_contra hc
    have := hl.bd_anti (show owner l w.val ≤ owner l v.val by omega)
    omega
  have hvw : v.val < w.val := by
    by_contra hc
    have := owner_mono (l := l) (show w.val ≤ v.val by omega) (n - 1)
      (by rw [hl.cum_last]; omega)
    omega
  exact hl.bd_anti hvw.le

end graph

end LeanProofs.GreedyTree
