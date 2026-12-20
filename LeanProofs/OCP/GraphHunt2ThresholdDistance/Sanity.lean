import LeanProofs.OCP.GraphHunt2ThresholdDistance.Disproof

/-!
# Sanity lemmas and non-vacuity witnesses for the threshold-distance statements
-/

namespace LeanProofs.OCP.GraphHunt2ThresholdDistance

open SimpleGraph

/-! ### The threshold construction on small cases -/

example : creationDegrees [] = [0] := by decide
example : creationDegrees [false] = [0, 0] := by decide
example : creationDegrees [true] = [1, 1] := by decide
/-- Adding a dominating vertex to an edge gives a triangle; then an isolated vertex. -/
example : creationDegrees [true, true, false] = [2, 2, 2, 0] := by decide
/-- The star `K_{1,3}`: three isolated vertices, then a dominating one. -/
example : sortDesc (creationDegrees [false, false, true]) = [3, 1, 1, 1] := by decide
example : IsThresholdPartition 4 [3, 1, 1, 1] := ⟨[false, false, true], rfl, by decide⟩
example : sqDist [2, 2, 1] [1, 3, 1] = 2 := by decide

/-- A threshold partition is at distance zero from the threshold partitions. -/
theorem delta2_of_threshold {n : ℕ} {τ : List ℕ} (h : IsThresholdPartition n τ) : delta2 n τ = 0 := by
  have h0 : sqDist τ τ = 0 := by
    unfold sqDist
    induction τ with
    | nil => rfl
    | cons a l ih => simp
  exact Nat.eq_zero_of_le_zero (h0 ▸ Nat.sInf_le ⟨τ, h, rfl⟩)

/-- `deg` agrees with Mathlib's `SimpleGraph.degree`. -/
example (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] (v : Fin 3) : deg G v = G.degree v :=
  deg_eq_degree G v

/-- King's value `δ(P_6)² = 4(6-5)`, and the double star value, both `4` (paper, Section 1). -/
example : graphDelta2 (pathGraph 6) = 4 * (6 - 5) := delta2_path6
example : graphDelta2 doubleStar = 4 := delta2_doubleStar

/-! ### The parameters of Theorem 1 -/

/-- At `n = 6` only `m = 1` is admissible and `B_1 = 4 = 4(n-5)`. -/
example : Admissible 6 1 := by unfold Admissible; decide
example : ¬ Admissible 6 2 := by unfold Admissible; decide
example : Bm 6 1 = 4 := by decide
/-- The paper's `n = 34` example: `B_2 = 118 > 116 = B_1 = 4(34 - 5)`, and the list of `m = 2` is sixteen
threes and eighteen ones. -/
example : Bm 34 1 = 116 := by decide
example : Bm 34 2 = 118 := by decide
example : Admissible 34 2 := by unfold Admissible; decide
example : paramList 34 2 = List.replicate 16 3 ++ List.replicate 18 1 := by decide
/-- The division in `F_m` is exact for small `m`. -/
example : ∀ m : Fin 30, (4 * ((m : ℕ) : ℤ) ^ 3 + 15 * (m : ℕ) ^ 2 + 17 * (m : ℕ)) % 3 = 0 := by decide

/-! ### Non-vacuity witnesses -/

/-- An order `n ≥ 6` and a tree on `Fin n` (vertex types are written as `×'` binders so that the printed
statement shows them). -/
theorem nonvacuity_theorem_1 : ∃ n, 6 ≤ n ∧ Nonempty ((T : SimpleGraph (Fin n)) ×' T.IsTree) :=
  ⟨6, le_rfl, ⟨⟨doubleStar, doubleStar_isTree⟩⟩⟩

theorem nonvacuity_theorem_2 :
    ∃ n, 1 ≤ n ∧ Nonempty ((d : Fin n → ℕ) ×' (Antitone d ∧ ∀ i, d i ≤ n - 1)) :=
  ⟨1, le_rfl, ⟨⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩⟩⟩

theorem path6_isTree : (pathGraph 6).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected 5, ?_⟩
  have hsum := (pathGraph 6).sum_degrees_eq_twice_card_edges
  have h10 : ∑ v, (pathGraph 6).degree v = 10 := by decide
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- The hypotheses inside Corollary 4 can be met at `n = 6`: the path is a tree, and a tree not isomorphic to
the path exists. -/
theorem nonvacuity_corollary_4 :
    (pathGraph 6).IsTree ∧ ∃ T : SimpleGraph (Fin 6), T.IsTree ∧ IsEmpty (T ≃g pathGraph 6) :=
  ⟨path6_isTree, doubleStar, doubleStar_isTree, doubleStar_not_iso_path⟩

theorem nonvacuity_theorem_5 : ∃ n, 2 ≤ n ∧ Nonempty ((G : SimpleGraph (Fin n)) ×' G.Connected) :=
  ⟨6, by norm_num, ⟨⟨doubleStar, doubleStar_connected⟩⟩⟩

end LeanProofs.OCP.GraphHunt2ThresholdDistance
