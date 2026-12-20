import LeanProofs.OCP.GraphHunt2TripletSombor.Triples

/-! Copied from open-conjectures-public problems/graph-hunt-2/triplet-sombor/lean/Triplet/Edges.lean at commit ba5d7c6
(namespace and imports changed only). -/
/-! Sum the sharp two-degree estimate over edges and retain all equality cases. -/
namespace LeanProofs.OCP.GraphHunt2TripletSombor
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
local notation "N" => Fintype.card V

def Full (G : SimpleGraph V) : Prop :=
  (∀ x, 0 < G.degree x) ∧ ∀ ⦃x y⦄, G.Adj x y → Balanced N (G.degree x) (G.degree y)

private theorem hand (G : SimpleGraph V) (f : V → ℝ) :
    (∑ x, ∑ y, if G.Adj x y then f x else 0) =
    ∑ x, (G.degree x:ℝ)*f x := by
  refine sum_congr rfl (fun x _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← G.card_neighborFinset_eq_degree,
    G.neighborFinset_eq_filter]

private theorem count (G : SimpleGraph V) (f : V → ℝ) :
    (∑ x, ∑ y, if G.Adj x y then f x+f y else 0) =
    2*∑ x, (G.degree x:ℝ)*f x := by
  have b : (∑ x, ∑ y, if G.Adj x y then f y else 0) =
      ∑ x, (G.degree x:ℝ)*f x := by
    rw [sum_comm,←hand]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show G.Adj y x ↔ G.Adj x y from G.adj_comm y x]
  have split (x y : V) : (if G.Adj x y then f x+f y else 0) =
      (if G.Adj x y then f x else 0)+(if G.Adj x y then f y else 0) := by
    by_cases a : G.Adj x y <;> simp [a]
  simp only [split, sum_add_distrib]
  rw [hand,b,two_mul]

def allowed (G : SimpleGraph V) :=
  ∑ x, (G.degree x:ℝ)*allowance N (G.degree x)

theorem NoTriangle.summed (h : NoTriangle G) (hn : 4 ≤ N) :
    budget G ≤ allowed G ∧
    (budget G = allowed G ↔
      ∀ ⦃x y⦄, G.Adj x y → Balanced N (G.degree x) (G.degree y)) := by
  let f (x y : V) := if G.Adj x y then W N (G.degree x) + W N (G.degree y) else 0
  let g (x y : V) := if G.Adj x y then allowance N (G.degree x) + allowance N (G.degree y) else 0
  have le (x y : V) : f x y ≤ g x y := by
    unfold f g
    by_cases a : G.Adj x y
    · rw [if_pos a,if_pos a]
      exact (edge_bound hn (neighbor_pos a) (neighbor_pos a.symm) (h.degrees a)).1
    · rw [if_neg a,if_neg a]
  have e (x y : V) : f x y = g x y ↔
      (G.Adj x y → Balanced N (G.degree x) (G.degree y)) := by
    unfold f g
    by_cases a : G.Adj x y
    · rw [if_pos a,if_pos a, (edge_bound hn (neighbor_pos a) (neighbor_pos a.symm) (h.degrees a)).2]
      simp [a]
    · simp [a]
  have ab : (∑ x, ∑ y, f x y) = 2 * budget G := count G (fun x => W N (G.degree x))
  have cd : (∑ x, ∑ y, g x y) = 2 * allowed G := count G (fun x => allowance N (G.degree x))
  have line (x : V) (_ : x ∈ univ) : ∑ y, f x y ≤ ∑ y, g x y :=
    sum_le_sum (fun y _ => le x y)
  constructor
  · have a := sum_le_sum line
    rw [ab,cd] at a
    linarith
  · rw [← mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),← ab,← cd,sum_eq_sum_iff_of_le line]
    constructor
    · intro b x y a
      apply (e x y).mp _ a
      exact (sum_eq_sum_iff_of_le (fun z _ => le x z)).mp (b x (mem_univ _)) y (mem_univ _)
    · exact fun full x _ => sum_congr rfl (fun y _ => (e x y).mpr (fun a => full a))

theorem cap (G : SimpleGraph V) (hn : 4 ≤ N) :
    allowed G ≤ optimum N ∧ (allowed G = optimum N ↔ ∀ x, 0 < G.degree x) := by
  have np : 0 < (N:ℝ) := by positivity
  have p := div_pos (opt_pos hn) np
  have count : ∑ _x : V, optimum N/N = optimum N := by
    rw [sum_const, card_univ,nsmul_eq_mul]
    field_simp
  have hits (x : V) (hx : 0 < G.degree x) :
      (G.degree x:ℝ)*allowance N (G.degree x) = optimum N/N := by
    unfold allowance
    field_simp
  have le (x : V) (_ : x ∈ univ) : (G.degree x:ℝ)*allowance N (G.degree x) ≤ optimum N/N := by
    rcases Nat.eq_zero_or_pos (G.degree x) with e|pos
    · rw [e,Nat.cast_zero,zero_mul]
      exact p.le
    · exact (hits x pos).le
  unfold allowed
  constructor
  · exact (sum_le_sum le).trans_eq count
  · constructor
    · intro eq x
      have t := (sum_eq_sum_iff_of_le le).mp (eq.trans count.symm) x (mem_univ _)
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at t
      exact p.ne t
    · intro h
      exact (sum_congr rfl fun x _ => hits x (h x)).trans count

theorem NoTriangle.sharp (h : NoTriangle G) (hn : 4 ≤ N) :
    2 * TSO G ≤ optimum N ∧ (2 * TSO G = optimum N ↔ Full G) := by
  obtain ⟨a,b⟩ := h.summed hn
  obtain ⟨c,d⟩ := cap G hn
  refine ⟨h.upper.trans (a.trans c), ?_, ?_⟩
  · intro e
    have f := h.upper
    exact ⟨d.mp (by linarith),b.mp (by linarith)⟩
  · intro s
    rw [h.saturated (fun _ _ e => (s.2 e).total), b.mpr s.2, d.mpr s.1]

end
end LeanProofs.OCP.GraphHunt2TripletSombor
