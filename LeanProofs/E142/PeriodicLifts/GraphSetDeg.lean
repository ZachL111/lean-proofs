import LeanProofs.E142.PeriodicLifts.GraphSet

/-!
# periodic-lifts, Proposition 11: `T` contains no nonconstant sequence of degree `≤ e` (length `k > 2e`)

See `GraphSet.lean` for the construction and the route.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

theorem fwdDiff_iter_digits {n : ℕ} (V : ℕ → Fin n → ℕ) (q : ℕ) (r i : ℕ) :
    ∑ t, (fwdDiff 1)^[r] (fun j => (V j t : ℤ)) i * (q : ℤ) ^ (t : ℕ) =
      (fwdDiff 1)^[r] (fun j => ∑ t, (V j t : ℤ) * (q : ℤ) ^ (t : ℕ)) i := by
  simp only [fwdDiff_iter_apply_eq_sum, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A sum of squares of real polynomials that is constant has constant summands. -/
theorem const_of_sum_sq_const {n : ℕ} (P : Fin n → ℝ[X]) (s : ℝ) (h : ∀ z : ℝ, ∑ t, ((P t).eval z) ^ 2 = s)
    (t : Fin n) : (P t).degree ≤ 0 := by
  by_contra hdeg
  push Not at hdeg
  have hT := Polynomial.abs_tendsto_atTop (P t) hdeg
  obtain ⟨z, hz⟩ := (hT.eventually_gt_atTop (|s| + 1)).exists
  have h1 : ((P t).eval z) ^ 2 ≤ s := by
    rw [← h z]
    exact single_le_sum (f := fun t => ((P t).eval z) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)
  have h2 : (|s| + 1) ^ 2 < ((P t).eval z) ^ 2 := by
    rw [← sq_abs ((P t).eval z)]
    exact pow_lt_pow_left₀ hz (by positivity) two_ne_zero
  nlinarith [le_abs_self s, abs_nonneg s]

/-- No nonconstant length-`k` sequence of degree `≤ e` in `T`, for `2e < k` and `2^{e+1} ≤ C`. -/
theorem graphT_degFree {n m C s e k : ℕ} (hm : 0 < m) (hC : 2 ^ (e + 1) ≤ C) (hk : 2 * e < k) :
    DegFree k e (graphT n m C s : Set ℕ) := by
  intro x hx hdeg
  have hq : 0 < C * m := Nat.mul_pos (lt_of_lt_of_le (by positivity) hC) hm
  have hV : ∀ j, ∃ V : Fin n → ℕ, j < k → V ∈ Behrend.sphere n m s ∧ Behrend.map (C * m) V = x j := by
    intro j
    by_cases hj : j < k
    · obtain ⟨V, hV, hVx⟩ := mem_image.1 (hx j hj)
      exact ⟨V, fun _ => ⟨hV, hVx⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose V hV using hV
  have hbox : ∀ j < k, ∀ t, V j t < m := fun j hj t =>
    Behrend.mem_box.1 (Behrend.sphere_subset_box (hV j hj).1) t
  -- each digit sequence has degree `≤ e`
  have hdigit : ∀ t, DegLE k e (fun j => (V j t : ℤ)) := by
    intro t i hi
    refine graph_digits_zero hq (fun t => (fwdDiff 1)^[e + 1] (fun j => (V j t : ℤ)) i) (fun t => ?_) ?_ t
    · have hb := abs_fwdDiff_iter_le (fun j => (V j t : ℤ)) (e + 1) i ((m : ℤ) - 1) fun j hj => by
        have := hbox (i + j) (by omega) t
        constructor
        · positivity
        · have : ((V (i + j) t : ℕ) : ℤ) < m := by exact_mod_cast this
          linarith
      have hC' : ((2 ^ (e + 1) : ℕ) : ℤ) * m ≤ (C : ℤ) * m := by
        exact_mod_cast Nat.mul_le_mul_right m hC
      push_cast at hC' ⊢
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      have : (2 : ℤ) ^ (e + 1) * ((m : ℤ) - 1) < 2 ^ (e + 1) * m := by
        have : (0 : ℤ) < 2 ^ (e + 1) := by positivity
        nlinarith
      linarith
    · rw [fwdDiff_iter_digits V (C * m) (e + 1) i]
      have hx' := hdeg i hi
      rw [← hx']
      refine fwdDiff_iter_congr fun j hj => ?_
      rw [← map_cast, (hV (i + j) (by omega)).2]
  -- real polynomials for the digit sequences
  have hP : ∀ t, ∃ P : ℝ[X], P.natDegree ≤ e ∧ ∀ j < k, ((V j t : ℕ) : ℝ) = P.eval (j : ℝ) := by
    intro t
    have := (degLE_intCast_iff (a := fun j => (V j t : ℤ))).2 (hdigit t)
    obtain ⟨P, hPd, hPe⟩ := degLE_iff_exists_poly.1 this
    exact ⟨P, hPd, fun j hj => by have := hPe j hj; push_cast at this; exact this⟩
  choose P hPd hPe using hP
  -- the sum of squares is the constant `s`
  have hQ : ∑ t, P t ^ 2 - Polynomial.C (s : ℝ) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((range k).image (fun j : ℕ => (j : ℝ)))
      (fun z hz => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      have hj' := mem_range.1 hj
      have hs := (Finset.mem_filter.1 (hV j hj').1).2
      simp only [eval_sub, eval_finsetSum, eval_pow, eval_C, ← hPe _ j hj']
      have : (∑ t, ((V j t : ℕ) : ℝ) ^ 2) = (s : ℝ) := by exact_mod_cast hs
      rw [this, sub_self]
    · rw [card_image_of_injective _ Nat.cast_injective, card_range]
      calc (∑ t, P t ^ 2 - Polynomial.C (s : ℝ)).natDegree ≤ 2 * e := by
            refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
            refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
            exact natDegree_pow_le.trans (by have := hPd t; omega)
        _ < k := hk
  have hconst : ∀ z : ℝ, ∑ t, ((P t).eval z) ^ 2 = s := by
    intro z
    have := congrArg (eval z) hQ
    simp only [eval_sub, eval_finsetSum, eval_pow, eval_C, eval_zero, sub_eq_zero] at this
    exact this
  have hdeg0 := const_of_sum_sq_const P s hconst
  intro i hi
  have hVi : V i = V 0 := by
    funext t
    have e1 := hPe t i hi
    have e2 := hPe t 0 (by omega)
    rw [eq_C_of_degree_le_zero (hdeg0 t)] at e1 e2
    simp only [eval_C] at e1 e2
    exact_mod_cast e1.trans e2.symm
  rw [← (hV i hi).2, ← (hV 0 (by omega)).2, hVi]

end LeanProofs.E142.PeriodicLifts
