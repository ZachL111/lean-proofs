import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LeanProofs.GreedyTree

open SimpleGraph Finset

section multiset

variable {V : Type*} [DecidableEq V]

theorem map_comp_eq_bind (s t : Finset V) (q : V → V) (hq : ∀ x ∈ s, q x ∈ t) (g : V → ℕ) :
    s.val.map (fun x => g (q x)) =
      t.val.bind (fun u => Multiset.replicate (s.filter (fun x => q x = u)).card (g u)) := by
  ext d
  rw [Multiset.count_map, Multiset.count_bind]
  simp only [Multiset.count_replicate]
  have h1 : (Multiset.filter (fun x => d = g (q x)) s.val).card =
      (s.filter (fun x => g (q x) = d)).card := by
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr (fun x _ => eq_comm)
  rw [h1]
  change _ = ∑ u ∈ t, if g u = d then (s.filter (fun x => q x = u)).card else 0
  rw [← Finset.sum_filter]
  rw [Finset.card_eq_sum_card_fiberwise (f := q) (t := t.filter (fun u => g u = d))]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]; exact (Finset.mem_filter.mp hu).2
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hq x hx.1, hx.2⟩)

end multiset

variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

/-- A parent map for `T` rooted at `r`: every non-root vertex is adjacent to its parent, and a height
function strictly decreases from a vertex to its parent. -/
def IsParentMap (r : V) (p : V → V) (h : V → ℕ) : Prop :=
  ∀ v, v ≠ r → T.Adj (p v) v ∧ h (p v) < h v

variable {T}

theorem edge_injOn {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h) :
    Set.InjOn (fun v => s(p v, v)) (univ.erase r : Finset V) := by
  intro v hv w hw hvw
  simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
    true_and] at hv hw
  simp only [Sym2.eq_iff] at hvw
  rcases hvw with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exfalso
    have a := (hp v hv).2
    have b := (hp w hw).2
    rw [h1] at a; rw [← h2] at b; omega

theorem image_edges (hT : T.IsTree) {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h) :
    (univ.erase r).image (fun v => s(p v, v)) = T.edgeFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (hp v (Finset.ne_of_mem_erase hv)).1
  · rw [Finset.card_image_of_injOn (edge_injOn hp), Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]
    have := hT.card_edgeFinset
    omega

theorem sum_edges (hT : T.IsTree) {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h)
    {M : Type*} [AddCommMonoid M] (g : Sym2 V → M) :
    ∑ e ∈ T.edgeFinset, g e = ∑ v ∈ univ.erase r, g s(p v, v) := by
  rw [← image_edges hT hp, Finset.sum_image (edge_injOn hp)]

theorem adj_cases (hT : T.IsTree) {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h)
    {u x : V} (hux : T.Adj u x) : (x ≠ r ∧ p x = u) ∨ (u ≠ r ∧ p u = x) := by
  have he : s(u, x) ∈ T.edgeFinset := by rw [SimpleGraph.mem_edgeFinset]; exact hux
  rw [← image_edges hT hp] at he
  obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp he
  have hvr := Finset.ne_of_mem_erase hv
  simp only [Sym2.eq_iff] at hve
  rcases hve with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; subst h2; exact ⟨hvr, h1⟩
  · right; subst h2; exact ⟨hvr, h1⟩

theorem children_filter (hT : T.IsTree) {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h)
    (u : V) : (univ.erase r).filter (fun x => p x = u) =
      if u = r then T.neighborFinset u else (T.neighborFinset u).erase (p u) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hxr, hpx⟩
    have hadj : T.Adj u x := hpx ▸ (hp x hxr).1
    split_ifs with hu
    · exact (T.mem_neighborFinset u x).mpr hadj
    · refine Finset.mem_erase.mpr ⟨?_, (T.mem_neighborFinset u x).mpr hadj⟩
      rintro rfl
      have a := (hp u hu).2
      have b := (hp (p u) hxr).2
      rw [hpx] at b; omega
  · intro hx
    split_ifs at hx with hu
    · have hadj := (T.mem_neighborFinset u x).mp hx
      rcases adj_cases hT hp hadj with h1 | h1
      · exact h1
      · exact absurd hu h1.1
    · obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
      have hadj := (T.mem_neighborFinset u x).mp hx
      rcases adj_cases hT hp hadj with h1 | h1
      · exact h1
      · exact absurd h1.2.symm hne

theorem card_children (hT : T.IsTree) {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h)
    (u : V) : ((univ.erase r).filter (fun x => p x = u)).card =
      T.degree u - if u = r then 0 else 1 := by
  rw [children_filter hT hp u]
  split_ifs with hu
  · simp [SimpleGraph.card_neighborFinset_eq_degree]
  · rw [Finset.card_erase_of_mem, SimpleGraph.card_neighborFinset_eq_degree]
    exact (T.mem_neighborFinset u (p u)).mpr (hp u hu).1.symm

/-- The multiset of (parent degree, child degree) pairs. -/
noncomputable def pairMS (T : SimpleGraph V) [DecidableRel T.Adj] (r : V) (p : V → V) :
    Multiset (ℕ × ℕ) :=
  (univ.erase r).val.map fun v => (T.degree (p v), T.degree v)

theorem pairMS_snd (r : V) (p : V → V) :
    (pairMS T r p).map Prod.snd = (univ.erase r).val.map fun v => T.degree v := by
  simp [pairMS, Multiset.map_map]

theorem pairMS_fst (hT : T.IsTree) {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h) :
    (pairMS T r p).map Prod.fst = Multiset.replicate (T.degree r) (T.degree r) +
      ((univ.erase r).val.map fun v => T.degree v).bind
        (fun d => Multiset.replicate (d - 1) d) := by
  have h1 : (pairMS T r p).map Prod.fst = (univ.erase r).val.map fun v => T.degree (p v) := by
    simp [pairMS, Multiset.map_map]
  rw [h1, map_comp_eq_bind (univ.erase r) univ p (fun _ _ => Finset.mem_univ _) (fun v => T.degree v)]
  rw [Multiset.bind_map]
  have hu : (univ : Finset V).val = r ::ₘ (univ.erase r).val := by
    rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ r)]
  rw [hu, Multiset.cons_bind, card_children hT hp r, if_pos rfl, Nat.sub_zero]
  congr 1
  apply Multiset.bind_congr
  intro v hv
  rw [card_children hT hp v, if_neg (Finset.ne_of_mem_erase (Finset.mem_val.mp hv))]

/-- Edge sums of a symmetric degree function equal sums over (parent, child) pairs. -/
theorem edgeSum_eq_pairSum (hT : T.IsTree) {r : V} {p : V → V} {h : V → ℕ} (hp : IsParentMap T r p h)
    (f : ℕ → ℕ → ℝ) (hsym : ∀ x y, f x y = f y x) :
    ∑ e ∈ T.edgeFinset, Sym2.lift ⟨fun x y => f (T.degree x) (T.degree y) + f (T.degree y) (T.degree x),
      fun _ _ => add_comm _ _⟩ e / 2 =
      ((pairMS T r p).map fun q => f q.1 q.2).sum := by
  rw [sum_edges hT hp]
  simp only [Sym2.lift_mk, pairMS, Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro v _
  rw [hsym (T.degree v)]; ring

/-! ### The parent by distance -/

open Classical in
/-- The parent of `v` when `T` is rooted at `r`: a neighbour one step closer to `r` (`v` itself if none). -/
noncomputable def distPar (T : SimpleGraph V) (r v : V) : V :=
  if hv : ∃ u, T.Adj u v ∧ T.dist r u + 1 = T.dist r v then hv.choose else v

theorem distPar_spec (hc : T.Connected) {r v : V} (hv : v ≠ r) :
    T.Adj (distPar T r v) v ∧ T.dist r (distPar T r v) + 1 = T.dist r v := by
  have hex : ∃ u, T.Adj u v ∧ T.dist r u + 1 = T.dist r v := by
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist v r
    cases w with
    | nil => exact absurd rfl hv
    | cons hadj w' =>
      rename_i u
      refine ⟨u, hadj.symm, ?_⟩
      have h1 : T.dist u r ≤ w'.length := SimpleGraph.dist_le w'
      have h2 : T.dist r v ≤ T.dist r u + T.dist u v := hc.dist_triangle
      have h3 : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      rw [SimpleGraph.Walk.length_cons] at hw
      rw [SimpleGraph.dist_comm (u := r) (v := v), ← hw] at h2 ⊢
      rw [SimpleGraph.dist_comm (u := r)] at h2 ⊢
      omega
  unfold distPar
  rw [dif_pos hex]
  exact hex.choose_spec

theorem distPar_isParentMap (hc : T.Connected) (r : V) :
    IsParentMap T r (distPar T r) (fun v => T.dist r v) := fun v hv =>
  ⟨(distPar_spec hc hv).1, by show T.dist r (distPar T r v) < T.dist r v; have := (distPar_spec hc hv).2; omega⟩

theorem greedyParent_iff (hT : T.IsTree) (r u x : V) :
    (T.Adj u x ∧ T.dist r u + 1 = T.dist r x) ↔ (x ≠ r ∧ distPar T r x = u) := by
  constructor
  · rintro ⟨hadj, hd⟩
    rcases adj_cases hT (distPar_isParentMap hT.connected r) hadj with h1 | ⟨hur, h1⟩
    · exact h1
    · have := (distPar_spec hT.connected hur).2
      rw [h1] at this; omega
  · rintro ⟨hxr, rfl⟩
    exact distPar_spec hT.connected hxr

end LeanProofs.GreedyTree
