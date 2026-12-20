import LeanProofs.OCP.GraphSearch.Example

/-! Copied from open-conjectures-public problems/graph-search/lean/Ratio.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! The exact worst multiplicative factor for Graffiti.pc 422b
and the first order permitting a failure. -/

namespace LeanProofs.OCP.GraphSearch
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [Nonempty V]

theorem i_pos (G : SimpleGraph V) : 1 ≤ i G := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨S,_,c,e⟩ := minimum G
  rw [← e]
  apply Finset.card_pos.mpr
  rcases c (mem_univ x) with h|⟨y,hy,_⟩
  · exact ⟨x,h⟩
  · exact ⟨y,hy⟩

theorem complete_one (G : SimpleGraph V) (e : G = ⊤) : 1 ≤ ratio G := by
  have eq (x : V) : deg G x = Fintype.card V - 1 := by
    have h : N G x = univ.erase x := by
      ext v
      rw [mem_N,e,top_adj]
      simp [ne_comm]
    rw [← card_N,h,card_erase_of_mem (mem_univ _),card_univ]
  obtain ⟨x,hx⟩ := max_vertex G
  have m : M G = univ := by
    ext v
    rw [mem_M,← mem_M.mp hx,eq,eq]
    simp
  have a : alpha G ≤ 1 := by
    apply Finset.sup_le
    intro S h
    have f : Free G S := (mem_filter.mp h).2.2
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    exact f hu hv (by rw [e,top_adj]; exact ne)
  have g := gamma_le (G:=G) (S:=∅) (empty_subset _) (by simp [Q,m,Covers])
  simp only [card_empty] at g
  have d : denom G ≤ i G := by
    unfold denom
    rw [Nat.eq_zero_of_le_zero g]
    simpa using a.trans (i_pos G)
  unfold ratio
  rw [le_div_iff₀ (by exact_mod_cast denom_pos G),one_mul]
  exact_mod_cast d

theorem attained (V : Type*) [Fintype V] [Nonempty V] :
    ∃ G : SimpleGraph V, G.Connected ∧ ratio G = cap (Fintype.card V) := by
  rcases le_or_gt (p (Fintype.card V)) 5 with small|large
  · refine ⟨⊤,connected_top,le_antisymm (upper _) ?_⟩
    apply le_trans _ (complete_one _ rfl)
    have b : (p (Fintype.card V):ℝ) ≤ 5 := by exact_mod_cast small
    exact max_le le_rfl (by linarith)
  obtain ⟨t⟩ := make_frame V large
  refine ⟨t.graph,t.connected,le_antisymm (upper _) ?_⟩
  have m : (5:ℝ) < p (Fintype.card V) := by exact_mod_cast large
  unfold cap ratio
  rw [max_eq_right (by linarith : (1:ℝ) ≤ (p (Fintype.card V):ℝ)/5),
    div_le_div_iff₀ (by norm_num) (by exact_mod_cast denom_pos t.graph)]
  exact_mod_cast Nat.mul_le_mul t.lower t.denominator

/-- The same bound holds without connectedness. The extremal graph
can always be chosen connected. -/
theorem sharpRatio (V : Type*) [Fintype V] [Nonempty V] :
    (∀ G : SimpleGraph V, ratio G ≤ max 1 ((p (Fintype.card V) : ℝ)/5)) ∧
    ∃ G : SimpleGraph V, G.Connected ∧ ratio G = max 1 ((p (Fintype.card V) : ℝ)/5) :=
  ⟨upper,attained V⟩

theorem firstFailure (V : Type*) [Fintype V] [Nonempty V] :
    (∃ G : SimpleGraph V, G.Connected ∧ alpha G + gamma G ^ 2 < i G) ↔
    14 ≤ Fintype.card V := by
  have test (G : SimpleGraph V) : 1 < ratio G ↔ alpha G + gamma G ^ 2 < i G := by
    unfold ratio
    rw [lt_div_iff₀ (by exact_mod_cast denom_pos G),one_mul]
    exact_mod_cast (Iff.rfl : denom G < i G ↔ _)
  have thresh : 1 < cap (Fintype.card V) ↔ 14 ≤ Fintype.card V := by
    unfold cap
    rw [lt_max_iff,lt_div_iff₀ (by norm_num),one_mul]
    simp only [lt_self_iff_false,false_or]
    have h : (5:ℝ) < p (Fintype.card V) ↔ 5 < p (Fintype.card V) := by norm_cast
    rw [h]
    unfold p
    omega
  constructor
  · rintro ⟨G,_,h⟩
    exact thresh.mp (((test G).mpr h).trans_le (upper G))
  · intro h
    obtain ⟨G,c,e⟩ := attained V
    exact ⟨G,c,(test G).mp (by rw [e]; exact thresh.mpr h)⟩

end
end LeanProofs.OCP.GraphSearch
