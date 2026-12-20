import LeanProofs.OCP.GraphHunt2EulerLeaves.Statements
import LeanProofs.Common.GreedyTreeSanity
open SimpleGraph
open LeanProofs.OCP.GraphHunt2EulerDiameter.Paper (I fl)

/-!
# Sanity lemmas and non-vacuity witnesses for `GraphHunt2EulerLeaves.Statements`
-/

namespace LeanProofs.OCP.GraphHunt2EulerLeaves

theorem D4_degree_eq_card {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) [Fintype (G.neighborSet v)]
    (P : Fin n → Fin n → Prop) [DecidableRel P] (hP : ∀ v w, G.Adj v w ↔ P v w) :
    G.degree v = (Finset.univ.filter fun w => P v w).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  congr 1; ext w; simp [hP]

theorem D4_leafCount_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (P : Fin n → Fin n → Prop) [DecidableRel P] (hP : ∀ v w, G.Adj v w ↔ P v w) :
    leafCount G = (Finset.univ.filter fun v => (Finset.univ.filter fun w => P v w).card = 1).card := by
  classical
  unfold leafCount
  congr 1
  apply Finset.filter_congr
  intro v _
  rw [D4_degree_eq_card G v P hP]

/-- A minimizer exists as soon as an admissible graph exists (finitely many graphs on `Fin n`). -/
theorem exists_isMin_of_adm (n k : ℕ) (h : ∃ G : SimpleGraph (Fin n), Adm n k G) :
    ∃ G, IsMin n k G := by
  classical
  obtain ⟨G0, hG0⟩ := h
  obtain ⟨G, hG, hmin⟩ := (Finset.univ.filter (Adm n k)).exists_min_image (fun G => I (fl 1) G)
    ⟨G0, by simpa using hG0⟩
  exact ⟨G, (Finset.mem_filter.mp hG).2, fun H hH => hmin H (by simpa using hH)⟩

theorem leafCount_pathGraph_three : leafCount (pathGraph 3) = 2 := by
  rw [D4_leafCount_eq (pathGraph 3) (fun v w => v.val + 1 = w.val ∨ w.val + 1 = v.val)
    (fun v w => pathGraph_adj)]
  decide

theorem adm_pathGraph_three : Adm 3 2 (pathGraph 3) := ⟨pathGraph_connected 2, leafCount_pathGraph_three⟩


theorem fl_one_eq (x y : ℕ) : fl 1 x y = Real.sqrt ((x : ℝ) ^ 2 + x * y + (y : ℝ) ^ 2) := by
  simp [fl]

theorem balancedList_card (p M : ℕ) (hp : 0 < p) : Multiset.card (balancedList p M) = p := by
  have := Nat.mod_lt M hp
  simp [balancedList]; omega

theorem balancedList_sum (p M : ℕ) (hp : 0 < p) : (balancedList p M).sum = M := by
  have h1 := Nat.div_add_mod M p
  have h2 := Nat.mod_lt M hp
  simp only [balancedList, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
  zify [h2.le] at h1 ⊢
  linear_combination h1

theorem balancedList_balanced (p M : ℕ) : Balanced (balancedList p M) := by
  intro a ha b hb
  simp only [balancedList, Multiset.mem_add, Multiset.mem_replicate] at ha hb
  omega

theorem sortedSum_star (k : ℕ) (hk : 1 ≤ k) : sortedSum k {k} = k * fl 1 k 1 :=
  LeanProofs.greedyTreeValue_star (fl 1) k hk

theorem tCount_example : tCount 18 15 = 1 := by decide

theorem ruleList_269 : ruleList 269 251 =
    Multiset.replicate 1 17 + Multiset.replicate 13 16 + Multiset.replicate 4 15 := by
  have : ¬ q 269 251 ≤ 15 := by unfold q pp MM; norm_num
  rw [ruleList, if_neg this]; simp only [pp, MM]; decide

theorem answer_three_two : answer 3 2 = ((hh 2 : ℝ) : WithTop ℝ) := by
  have h0 : tab 2 0 true 2 0 0 = 0 := by rw [tab]; simp
  have hI : Finset.Icc 2 2 = {2} := rfl
  simp only [answer, pp, MM, hI, Finset.inf_singleton]
  norm_num [h0]

theorem leafCount_pathGraph_four : leafCount (pathGraph 4) = 2 := by
  rw [D4_leafCount_eq (pathGraph 4) (fun v w => v.val + 1 = w.val ∨ w.val + 1 = v.val)
    (fun v w => pathGraph_adj)]
  decide

theorem adm_pathGraph_four : Adm 4 2 (pathGraph 4) := ⟨pathGraph_connected 3, leafCount_pathGraph_four⟩

/-- Non-vacuity for Theorem 1, Lemma 2 and Theorem 7: `(n,k) = (3,2)` meets the standing assumption, `q ≤ 16`,
and a minimizer exists. -/
theorem nonvacuous_three_two : 3 ≤ 3 ∧ 2 ≤ 2 ∧ 2 ≤ 3 - 1 ∧ q 3 2 ≤ 16 ∧
    ∃ G : SimpleGraph (Fin 3), IsMin 3 2 G :=
  ⟨le_rfl, le_rfl, le_rfl, by unfold q pp MM; norm_num, exists_isMin_of_adm 3 2 ⟨_, adm_pathGraph_three⟩⟩

/-- Non-vacuity for Lemma 3: `n = 3`, `k = 2`, `D = {2}`. -/
theorem lemma_3_nonvacuous : 3 ≤ 3 ∧ 2 ≤ 2 ∧ 2 ≤ 3 - 1 ∧ Multiset.card ({2} : Multiset ℕ) = pp 3 2 ∧
    (∀ d ∈ ({2} : Multiset ℕ), 2 ≤ d) ∧ ({2} : Multiset ℕ).sum = MM 3 2 := by
  refine ⟨le_rfl, le_rfl, le_rfl, rfl, ?_, rfl⟩
  intro d hd; rw [Multiset.mem_singleton.mp hd]

/-- Non-vacuity for Proposition 5: `(n,k) = (4,2)` has `p = 2`, `q = 2 > p - 2 = 0`, and a minimizer exists. -/
theorem proposition_5_nonvacuous : 3 ≤ 4 ∧ 2 ≤ 2 ∧ 2 ≤ 4 - 1 ∧ 2 ≤ pp 4 2 ∧ (pp 4 2 : ℝ) - 2 < q 4 2 ∧
    ∃ G : SimpleGraph (Fin 4), IsMin 4 2 G :=
  ⟨by norm_num, le_rfl, by norm_num, le_rfl, by unfold q pp MM; norm_num,
    exists_isMin_of_adm 4 2 ⟨_, adm_pathGraph_four⟩⟩

end LeanProofs.OCP.GraphHunt2EulerLeaves
