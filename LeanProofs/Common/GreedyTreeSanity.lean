import LeanProofs.Common.GreedyTree
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Sanity lemmas for `LeanProofs.greedyTreeValue`. -/

namespace LeanProofs

theorem greedyTree_sort_replicate_one (k : ℕ) :
    (Multiset.replicate k 1 : Multiset ℕ).sort (· ≥ ·) = List.replicate k 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Multiset.replicate_succ, Multiset.sort_cons, ih, List.replicate_succ]
    intro b hb; rw [Multiset.eq_of_mem_replicate hb]

/-- The star `K_{1,k}` (degree list `k, 1, …, 1`): the greedy value is `k f(k,1)`. -/
theorem greedyTreeValue_star (f : ℕ → ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    greedyTreeValue f ({k} + Multiset.replicate k 1) = k * f k 1 := by
  have hs : ({k} + Multiset.replicate k 1 : Multiset ℕ).sort (· ≥ ·) = k :: List.replicate k 1 := by
    rw [Multiset.singleton_add, Multiset.sort_cons, greedyTree_sort_replicate_one]
    intro b hb; rw [Multiset.eq_of_mem_replicate hb]; exact hk
  unfold greedyTreeValue
  rw [hs]
  dsimp only
  have h1 : (List.replicate k 1).flatMap (fun d => List.replicate (d - 1) d) = [] := by
    simp
  rw [h1, List.append_nil, List.zipWith_replicate', List.sum_replicate, nsmul_eq_mul]

end LeanProofs
