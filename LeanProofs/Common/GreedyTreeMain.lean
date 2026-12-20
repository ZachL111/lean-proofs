import LeanProofs.Common.GreedyTree
import LeanProofs.Common.GreedyTreeBuild

/-!
# The greedy tree theorem

For an edge weight `f` that is strictly submodular on positive integers (`f(a,c) + f(a',c') < f(a,c') + f(a',c)`
for `a > a' ≥ 1`, `c > c' ≥ 1`, e.g. `f_xy < 0`), over trees with a given degree list the sorted pairing
`greedyTreeValue f D` is the least edge sum, every tree attains it exactly when it satisfies the ordering
condition `greedyOrdered` for a root of maximum degree, and the sorted realization attains it. For strictly
supermodular `f` (`f_xy > 0`) the same holds with the maximum (apply the theorem to `-f`).

This is Lemma 3 of graph-hunt-2/euler-leaves and the fixed-list step of Theorem 3 of graph-hunt-2/elliptic-trees.
-/

namespace LeanProofs

open GreedyTree Finset SimpleGraph

/-- Strict submodularity on positive integers. -/
def GreedyPosSubmod (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ a a' c c' : ℕ, 1 ≤ a' → 1 ≤ c' → a' < a → c' < c → f a c + f a' c' < f a c' + f a' c

namespace GreedyTree

theorem sort_of_pairwise (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) : (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hl
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·)))

theorem slotList_pairwise (a : ℕ) (rest : List ℕ) (h : (a :: rest).Pairwise (· ≥ ·)) :
    (List.replicate a a ++ rest.flatMap fun d => List.replicate (d - 1) d).Pairwise (· ≥ ·) := by
  rw [List.pairwise_cons] at h
  rw [List.pairwise_append, List.pairwise_flatMap]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ⟨fun d _ => List.pairwise_replicate.mpr (Or.inr le_rfl),
    ?_⟩, ?_⟩
  · refine h.2.imp ?_
    intro x y hxy u hu v hv
    rw [(List.mem_replicate.mp hu).2, (List.mem_replicate.mp hv).2]; exact hxy
  · intro x hx y hy
    rw [(List.mem_replicate.mp hx).2]
    obtain ⟨d, hd, hy⟩ := List.mem_flatMap.mp hy
    rw [(List.mem_replicate.mp hy).2]
    exact h.1 d hd

theorem greedyTreeValue_cons (f : ℕ → ℕ → ℝ) (D : Multiset ℕ) (a : ℕ) (rest : List ℕ)
    (h : D.sort (· ≥ ·) = a :: rest) :
    greedyTreeValue f D = sortedPairSum f
      (List.replicate a a ++ rest.flatMap fun d => List.replicate (d - 1) d : List ℕ) (rest : List ℕ) := by
  have hp : (a :: rest).Pairwise (· ≥ ·) := h ▸ Multiset.pairwise_sort _ _
  unfold sortedPairSum
  rw [sort_of_pairwise _ (slotList_pairwise a rest hp), sort_of_pairwise _ (List.pairwise_cons.mp hp).2]
  unfold greedyTreeValue
  rw [h]

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

theorem univ_val_eq (r : V) : (univ : Finset V).val = r ::ₘ (univ.erase r).val := by
  rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ r)]

/-- The core: for any parent map, the sorted pairing bounds the edge sum, with equality iff no strict
inversion of the (parent degree, child degree) pairs. -/
theorem core (f : ℕ → ℕ → ℝ) (hsym : ∀ x y, f x y = f y x) (hsub : GreedyPosSubmod f) (hT : T.IsTree)
    {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h) (hr : ∀ v, T.degree v ≤ T.degree r) :
    greedyTreeValue f (univ.val.map fun v => T.degree v) ≤ greedyEdgeSum f T ∧
      (greedyEdgeSum f T = greedyTreeValue f (univ.val.map fun v => T.degree v) ↔
        NoInv (pairMS T r p)) := by
  set rest := ((univ.erase r).val.map fun v => T.degree v).sort (· ≥ ·) with hrest
  have hsort : (univ.val.map fun v => T.degree v).sort (· ≥ ·) = T.degree r :: rest := by
    rw [univ_val_eq r, Multiset.map_cons, Multiset.sort_cons]
    intro b hb
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hb
    exact hr v
  rw [greedyTreeValue_cons f _ _ _ hsort]
  have hS : (pairMS T r p).map Prod.fst =
      ((List.replicate (T.degree r) (T.degree r) ++ rest.flatMap fun d => List.replicate (d - 1) d :
        List ℕ) : Multiset ℕ) := by
    rw [pairMS_fst hT hp, ← Multiset.coe_add, ← Multiset.coe_bind, Multiset.coe_replicate, hrest,
      Multiset.sort_eq]
    simp only [Multiset.coe_replicate]
  have hC : (pairMS T r p).map Prod.snd = ((rest : List ℕ) : Multiset ℕ) := by
    rw [pairMS_snd, hrest, Multiset.sort_eq]
  have hE : greedyEdgeSum f T = pairSum f (pairMS T r p) := edgeSum_eq_pairSum hT hp f hsym
  have hpos : ∀ q ∈ pairMS T r p, 1 ≤ q.1 ∧ 1 ≤ q.2 := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hq
    have hadj := (hp v (Finset.ne_of_mem_erase (Finset.mem_val.mp hv))).1
    exact ⟨Finset.card_pos.mpr ⟨v, (T.mem_neighborFinset _ _).mpr hadj⟩,
      Finset.card_pos.mpr ⟨p v, (T.mem_neighborFinset _ _).mpr hadj.symm⟩⟩
  have hsubm : Submod f
      ((List.replicate (T.degree r) (T.degree r) ++ rest.flatMap fun d => List.replicate (d - 1) d :
        List ℕ) : Multiset ℕ) ((rest : List ℕ) : Multiset ℕ) := by
    intro a ha a' ha' c hc c' hc' h1 h2
    rw [← hS] at ha'
    rw [← hC] at hc'
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp ha'
    obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.mp hc'
    exact hsub a q.1 c q'.2 (hpos q hq).1 (hpos q' hq').2 h1 h2
  rw [hE]
  exact rearrangement f _ _ _ hS hC hsubm

theorem noInv_iff_greedyOrdered (hT : T.IsTree) (r : V) :
    NoInv (pairMS T r (distPar T r)) ↔ greedyOrdered T r := by
  constructor
  · intro hni u w x y hux hwy hlt
    obtain ⟨hxr, rfl⟩ := (greedyParent_iff hT r u x).mp hux
    obtain ⟨hyr, rfl⟩ := (greedyParent_iff hT r w y).mp hwy
    exact hni _ (Multiset.mem_map.mpr ⟨x, Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨hxr, mem_univ _⟩), rfl⟩)
      _ (Multiset.mem_map.mpr ⟨y, Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨hyr, mem_univ _⟩), rfl⟩) hlt
  · intro hord q hq q' hq' hlt
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hq
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hq'
    exact hord _ _ x y ((greedyParent_iff hT r _ x).mpr ⟨Finset.ne_of_mem_erase (Finset.mem_val.mp hx), rfl⟩)
      ((greedyParent_iff hT r _ y).mpr ⟨Finset.ne_of_mem_erase (Finset.mem_val.mp hy), rfl⟩) hlt

end GreedyTree

open GreedyTree

/-- **The greedy theorem, lower bound and equality.** For a strictly submodular symmetric `f` and a tree `T`
rooted at a vertex `r` of maximum degree, the sorted pairing of the degree list is at most the edge sum, with
equality exactly when `T` satisfies the ordering condition at `r`. -/
theorem greedyTree_le_and_eq_iff {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (f : ℕ → ℕ → ℝ) (hsym : ∀ x y, f x y = f y x) (hsub : GreedyPosSubmod f)
    (hT : T.IsTree) (r : V) (hr : ∀ v, T.degree v ≤ T.degree r) :
    greedyTreeValue f (univ.val.map fun v => T.degree v) ≤ greedyEdgeSum f T ∧
      (greedyEdgeSum f T = greedyTreeValue f (univ.val.map fun v => T.degree v) ↔ greedyOrdered T r) := by
  rw [← noInv_iff_greedyOrdered hT r]
  exact core f hsym hsub hT (distPar_isParentMap hT.connected r) hr

/-- **The greedy theorem, realization.** Every multiset of `n ≥ 2` positive integers with sum `2(n-1)` is the
degree list of a tree on `Fin n` whose edge sum is the sorted pairing (for every symmetric strictly submodular
`f`; the tree does not depend on `f`). -/
theorem greedyTree_exists {n : ℕ} (D : Multiset ℕ) (hcard : Multiset.card D = n) (h2 : 2 ≤ n)
    (hpos : ∀ d ∈ D, 1 ≤ d) (hsum : D.sum = 2 * (n - 1)) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ ∀ [DecidableRel T.Adj],
      (univ.val.map fun v => T.degree v) = D ∧
      ∀ f : ℕ → ℕ → ℝ, (∀ x y, f x y = f y x) → GreedyPosSubmod f →
        greedyEdgeSum f T = greedyTreeValue f D := by
  set l := D.sort (· ≥ ·) with hl
  have hgood : Good l n := by
    refine ⟨Multiset.pairwise_sort _ _, by rw [hl, Multiset.length_sort, hcard], ?_, ?_, h2⟩
    · intro x hx; exact hpos x ((Multiset.mem_sort _).mp hx)
    · rw [← Multiset.sum_coe, hl, Multiset.sort_eq, hsum]
  refine ⟨buildGraph l n, hgood.isTree, fun {inst} => ?_⟩
  obtain rfl : inst = buildGraphDec l n := Subsingleton.elim _ _
  have hdeg : (univ.val.map fun v => (buildGraph l n).degree v) = D := by
    rw [hgood.degreeMultiset, hl, Multiset.sort_eq]
  refine ⟨hdeg, fun f hsym hsub => ?_⟩
  have hr : ∀ v, (buildGraph l n).degree v ≤ (buildGraph l n).degree (root0 hgood) := by
    intro v
    rw [hgood.degree, hgood.degree]
    exact hgood.bd_anti (i := 0) (i' := v.val) (Nat.zero_le _)
  have := (core f hsym hsub hgood.isTree hgood.isParentMap hr).2.mpr hgood.noInv
  rw [hdeg] at this
  exact this

theorem zipWith_neg_sum (f : ℕ → ℕ → ℝ) : ∀ a b : List ℕ,
    (List.zipWith (fun x y => -f x y) a b).sum = -(List.zipWith f a b).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.sum_cons, List.sum_cons, zipWith_neg_sum f xs ys]
    ring

theorem greedyTreeValue_neg (f : ℕ → ℕ → ℝ) (D : Multiset ℕ) :
    greedyTreeValue (fun x y => -f x y) D = -greedyTreeValue f D := by
  unfold greedyTreeValue
  split
  · simp
  · exact zipWith_neg_sum f _ _

theorem greedyEdgeSum_neg {V : Type*} [Fintype V] (f : ℕ → ℕ → ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    greedyEdgeSum (fun x y => -f x y) G = -greedyEdgeSum f G := by
  unfold greedyEdgeSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.ind with
  | _ x y => simp only [Sym2.lift_mk]; ring

/-- Strict supermodularity on positive integers (e.g. `f_xy > 0`). -/
def GreedyPosSupermod (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ a a' c c' : ℕ, 1 ≤ a' → 1 ≤ c' → a' < a → c' < c → f a c' + f a' c < f a c + f a' c'

theorem greedyPosSubmod_neg {f : ℕ → ℕ → ℝ} (hf : GreedyPosSupermod f) :
    GreedyPosSubmod (fun x y => -f x y) := by
  intro a a' c c' h1 h2 h3 h4
  have := hf a a' c c' h1 h2 h3 h4
  linarith

/-- **The greedy theorem for maxima.** For a strictly supermodular symmetric `f`, the sorted pairing is at least
the edge sum of every tree with that degree list, with equality exactly under the ordering condition at a root of
maximum degree. -/
theorem greedyTree_ge_and_eq_iff {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (f : ℕ → ℕ → ℝ) (hsym : ∀ x y, f x y = f y x) (hsup : GreedyPosSupermod f)
    (hT : T.IsTree) (r : V) (hr : ∀ v, T.degree v ≤ T.degree r) :
    greedyEdgeSum f T ≤ greedyTreeValue f (univ.val.map fun v => T.degree v) ∧
      (greedyEdgeSum f T = greedyTreeValue f (univ.val.map fun v => T.degree v) ↔ greedyOrdered T r) := by
  have h := greedyTree_le_and_eq_iff (fun x y => -f x y) (fun x y => by rw [hsym]) (greedyPosSubmod_neg hsup)
    hT r hr
  rw [greedyTreeValue_neg, greedyEdgeSum_neg] at h
  refine ⟨by linarith [h.1], fun h' => ?_, fun h' => ?_⟩
  · exact h.2.mp (by rw [h'])
  · have := h.2.mpr h'; linarith

/-- Realization for maxima: as `greedyTree_exists`, for strictly supermodular `f`. -/
theorem greedyTree_exists_sup {n : ℕ} (D : Multiset ℕ) (hcard : Multiset.card D = n) (h2 : 2 ≤ n)
    (hpos : ∀ d ∈ D, 1 ≤ d) (hsum : D.sum = 2 * (n - 1)) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ ∀ [DecidableRel T.Adj],
      (univ.val.map fun v => T.degree v) = D ∧
      ∀ f : ℕ → ℕ → ℝ, (∀ x y, f x y = f y x) → GreedyPosSupermod f →
        greedyEdgeSum f T = greedyTreeValue f D := by
  obtain ⟨T, hT, h⟩ := greedyTree_exists D hcard h2 hpos hsum
  refine ⟨T, hT, fun {inst} => ⟨(@h inst).1, fun f hsym hsup => ?_⟩⟩
  have := (@h inst).2 (fun x y => -f x y) (fun x y => by rw [hsym]) (greedyPosSubmod_neg hsup)
  rw [greedyTreeValue_neg, greedyEdgeSum_neg] at this
  linarith

end LeanProofs
