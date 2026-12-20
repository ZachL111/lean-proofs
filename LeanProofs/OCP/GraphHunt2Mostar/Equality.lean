import LeanProofs.OCP.GraphHunt2Mostar.Tree

/-! Copied from open-conjectures-public problems/graph-hunt-2/mostar/lean/Mostar/Equality.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-!
If every weight is positive and the bound is tight, the common center must
be a vertex. Distinct edges cannot share a tail because both would cross
the first level cut at that tail, forcing strict inequality.
-/

namespace LeanProofs.OCP.GraphHunt2Mostar
open SimpleGraph Finset

noncomputable section

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]

namespace Arcs

variable (A : Arcs G G.edgeSet)

theorem tail_cost (i : G.edgeSet) : 2 ≤ A.budget (A.tail i) := by
  have h : A.cost (A.tail i) i = 2 := by
    rw [cost, dist_self, dist_eq_one_iff_adj.mpr (A.adjacent i)]
  rw [← h]
  exact Finset.single_le_sum (f := A.cost (A.tail i)) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem descent (c : G.Connected) (r : V) (zr : A.budget r = 0) (i : G.edgeSet) :
    G.dist r (A.tail i) = G.dist r (A.head i) + 1 := by
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (f := A.cost r)
    (fun _ _ => Nat.zero_le _)).mp zr i (mem_univ i)
  unfold cost at zero
  have h := tri c r (A.head i) (A.tail i)
  rw [dist_eq_one_iff_adj.mpr (A.adjacent i).symm] at h
  omega

theorem first_cut (c : G.Connected) (r : V) (zr : A.budget r = 0) (i : G.edgeSet) :
    i ∈ A.cut (A.tail i) r 0 := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ i,?_⟩
  have h := A.descent c r zr i
  simp only [interval, level, dist_self, dist_comm (u:=A.tail i) (v:=r),
    dist_eq_one_iff_adj.mpr (A.adjacent i), mem_Ico]
  omega

theorem distinct_tails (c : G.Connected) (r : V)
    (eq : ∀ x, A.budget x = 2 * G.dist x r) : Function.Injective A.tail := by
  intro i k e
  by_contra ne
  let x := A.tail i
  have zr : A.budget r = 0 := by simp [eq]
  have one := A.tail_cost i
  rw [eq] at one
  have pos : 0 < 2 * G.dist x r := lt_of_lt_of_le (by decide : 0 < 2) one
  have hi : i ∈ A.cut x r 0 := A.first_cut c r zr i
  have hk : k ∈ A.cut x r 0 := by
    dsimp [x]
    rw [e]
    exact A.first_cut c r zr k
  let J := Finset.Ico 0 (2 * G.dist x r)
  have strict : ∑ _j ∈ J, (1:ℕ) < ∑ j ∈ J, #(A.cut x r j) := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact (A.cutFacts c x r j (mem_Ico.mp hj).2).1
    · exact ⟨0,mem_Ico.mpr ⟨le_rfl,pos⟩,Finset.one_lt_card.mpr ⟨i,hi,k,hk,ne⟩⟩
  have bound := strict.trans_le (A.sum_cuts c x r J)
  rw [← Finset.card_eq_sum_ones, Nat.card_Ico, Nat.sub_zero,eq x,zr,Nat.add_zero] at bound
  exact (Nat.lt_irrefl _) bound

theorem tree_of_exact [Fintype V] (c : G.Connected) (r : V)
    (eq : ∀ x, A.budget x = 2 * G.dist x r) : G.IsTree := by
  let f : Option G.edgeSet → V := fun i => Option.elim i r A.tail
  have ne (i : G.edgeSet) : A.tail i ≠ r := by
    intro he
    have h := A.tail_cost i
    simp [he,eq] at h
  have inj : Function.Injective f := by
    intro i j he
    cases i <;> cases j
    · rfl
    · exact (ne _ he.symm).elim
    · exact (ne _ he).elim
    · exact congrArg some (A.distinct_tails c r eq he)
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_option] at hc
  apply isTree_iff_connected_and_card.mpr
  refine ⟨c, le_antisymm ?_ c.card_vert_le_card_edgeSet_add_one⟩
  simpa only [Nat.card_eq_fintype_card] using hc

theorem tree_of_pair [Fintype V] (c : G.Connected) (u v : V) (h : u = v ∨ G.Adj u v)
    (eq : ∀ x, A.budget x = G.dist x u + G.dist x v) : G.IsTree := by
  rcases h with rfl | a
  · exact A.tree_of_exact c u (fun x => by rw [eq, Nat.two_mul])
  · obtain ⟨i,hi⟩ := A.covers u v a
    have t := A.tail_cost i
    rw [eq] at t
    rcases hi with ⟨h,_⟩ | ⟨h,_⟩
    · rw [h,dist_self,dist_eq_one_iff_adj.mpr a] at t
      omega
    · rw [h,dist_self,dist_eq_one_iff_adj.mpr a.symm] at t
      omega

end Arcs

variable [Fintype V]

theorem eq_iff (c : G.Connected) (w : V → ℝ) (hw : ∀ x, 0 < w x) :
    mostar G w = (Fintype.card G.edgeSet : ℝ) * (∑ x : V, w x) -
      2 * minimum c w ↔ G.IsTree := by
  constructor
  · intro eq
    obtain ⟨A,_,hA⟩ := optimum G w
    obtain ⟨u,v,adj,h⟩ := A.center c
    have nonneg := fun x => (hw x).le
    have tight : transmission G w u + transmission G w v = totalCost A w := by
      unfold deficit at hA
      linarith [minimum_le c w u, minimum_le c w v, paired A w u v nonneg h]
    apply A.tree_of_pair c u v adj
    have hle (x : V) (_ : x ∈ univ) :
        w x * (G.dist x u : ℝ) + w x * (G.dist x v : ℝ) ≤ w x * (A.budget x : ℝ) := by
      rw [← mul_add, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h x)) (nonneg x)
    rw [transmission, transmission, ← Finset.sum_add_distrib, totalCost] at tight
    intro x
    have ht := (Finset.sum_eq_sum_iff_of_le hle).mp tight x (mem_univ x)
    rw [← mul_add, ← Nat.cast_add] at ht
    exact Nat.cast_injective (R:=ℝ) (mul_left_cancel₀ (hw x).ne' ht.symm)
  · exact fun t => tree_eq t w (fun x => (hw x).le)

end
end LeanProofs.OCP.GraphHunt2Mostar
