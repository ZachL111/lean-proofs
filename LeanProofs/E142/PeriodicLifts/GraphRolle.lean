import LeanProofs.E142.PeriodicLifts.GraphPoly
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# periodic-lifts, Proposition 11: `S` takes at least three values on `0, …, 2D-1` (`D ≥ 3`)

The paper (page 12): "The values `S(0), …, S(2D-1)` include at least three distinct numbers. Constancy is
impossible by the degree. If there were two values, each would occur exactly `D` times by the root bound. Rolle's
theorem … the order of the two values alternates from pair to pair. It follows that `S(i+2)+S(i)` equals the sum
of the two values at `2D-2 > D` positions, impossible for a polynomial of degree `D`."

Lean proves the same conclusion (`T(i+2) = -T(i)` for `T = S - (α+β)/2`) by a shorter count. With two values,
`T² - δ² = G` (`G = ∏_{i<2D}(z-i)`, `δ = (β-α)/2`, because `T² - δ² - G = (S² - G) - (α+β)S + αβ` has degree
`≤ D` and `2D` roots). On a gap `(i, i+1)` with `i` odd, `G > 0`, so `T² > δ²` there and `T` cannot change sign:
`T(i) = T(i+1)` (intermediate values). Rolle gives a root of `T'` in each of these `D-1` gaps; a gap `(i,i+1)`
with `i` even and `T(i) = T(i+1)` would give a `D`-th root of `T'` (degree `D-1`), so on even gaps `T` changes
sign. Hence `T(i+2) = -T(i)` for `i ≤ 2D-3`, and `T(z+2) + T(z)` (degree `D`, leading coefficient `2`) has
`2D-2 > D` roots. Referee: the paper's argument is also correct; this route replaces its "monotonicity intervals"
bookkeeping.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

theorem prod_range_two_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ range (2 * n), f j = ∏ t ∈ range n, (f (2 * t) * f (2 * t + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih, prod_range_succ,
      mul_assoc]

/-- `G > 0` on the gaps `(2s+1, 2s+2)`. -/
theorem graphG_pos {D s : ℕ} {x : ℝ} (hx1 : (2 * s + 1 : ℝ) < x) (hx2 : x < 2 * s + 2) :
    0 < (∏ j ∈ range (2 * D), (X - C (j : ℝ))).eval x := by
  rw [eval_prod, prod_range_two_mul]
  refine prod_pos fun t _ => ?_
  simp only [eval_sub, eval_X, eval_C]
  push_cast
  rcases le_or_gt t s with h | h
  · have : (t : ℝ) ≤ s := by exact_mod_cast h
    have h1 : 0 < x - 2 * t := by linarith
    have h2 : 0 < x - (2 * t + 1) := by linarith
    positivity
  · have : (s : ℝ) + 1 ≤ t := by exact_mod_cast h
    have h1 : x - 2 * t < 0 := by linarith
    have h2 : x - (2 * t + 1) < 0 := by linarith
    exact mul_pos_of_neg_of_neg h1 h2

theorem rolle_poly (P : ℝ[X]) {a b : ℝ} (hab : a < b) (h : P.eval a = P.eval b) :
    ∃ r ∈ Set.Ioo a b, P.derivative.eval r = 0 := by
  obtain ⟨r, hr, hd⟩ := exists_deriv_eq_zero hab (P.continuous.continuousOn) h
  exact ⟨r, hr, by rw [← Polynomial.deriv]; exact hd⟩

/-- The two-value case is impossible. -/
theorem not_two_values {D : ℕ} (hD : 3 ≤ D) (T : ℝ[X]) (hdeg : T.natDegree = D) (hmon : T.leadingCoeff = 1)
    (δ : ℝ) (hδ : δ ≠ 0) (hG : T ^ 2 - C (δ ^ 2) = ∏ j ∈ range (2 * D), (X - C (j : ℝ)))
    (hval : ∀ i < 2 * D, T.eval (i : ℝ) = δ ∨ T.eval (i : ℝ) = -δ) : False := by
  have hsq : ∀ i < 2 * D, T.eval (i : ℝ) ^ 2 = δ ^ 2 := fun i hi => by
    rcases hval i hi with h | h <;> rw [h]; ring
  have hne0 : ∀ i < 2 * D, T.eval (i : ℝ) ≠ 0 := fun i hi h => by
    have h2 := hsq i hi; rw [h] at h2
    have h3 : δ ^ 2 = 0 := by rw [← h2]; ring
    exact hδ (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have hGx : ∀ x : ℝ, T.eval x ^ 2 - δ ^ 2 = (∏ j ∈ range (2 * D), (X - C (j : ℝ))).eval x := by
    intro x; rw [← hG]; simp
  have heq_or : ∀ i j, i < 2 * D → j < 2 * D → T.eval (i : ℝ) = T.eval (j : ℝ) ∨
      T.eval (i : ℝ) = -T.eval (j : ℝ) := by
    intro i j hi hj
    rcases hval i hi with h1 | h1 <;> rcases hval j hj with h2 | h2 <;> rw [h1, h2] <;> simp
  -- odd gaps: no sign change
  have hodd : ∀ s, s + 2 ≤ D → T.eval ((2 * s + 1 : ℕ) : ℝ) = T.eval ((2 * s + 2 : ℕ) : ℝ) := by
    intro s hs
    rcases heq_or (2 * s + 1) (2 * s + 2) (by omega) (by omega) with h | h
    · exact h
    exfalso
    have ha := hne0 (2 * s + 1) (by omega)
    have hb := hne0 (2 * s + 2) (by omega)
    have hab : ((2 * s + 1 : ℕ) : ℝ) ≤ ((2 * s + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun x => T.eval x) (Set.Icc ((2 * s + 1 : ℕ) : ℝ) ((2 * s + 2 : ℕ) : ℝ)) :=
      T.continuous.continuousOn
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Set.Icc ((2 * s + 1 : ℕ) : ℝ) ((2 * s + 2 : ℕ) : ℝ), T.eval x = 0 := by
      rcases lt_or_gt_of_ne hb with hb' | hb'
      · exact intermediate_value_Icc' hab hcont ⟨hb'.le, by rw [h]; linarith⟩
      · exact intermediate_value_Icc hab hcont ⟨by rw [h]; linarith, hb'.le⟩
    have hx1 : x ≠ ((2 * s + 1 : ℕ) : ℝ) := fun e => ha (e ▸ hx0)
    have hx2 : x ≠ ((2 * s + 2 : ℕ) : ℝ) := fun e => hb (e ▸ hx0)
    have hpos := graphG_pos (D := D) (s := s) (x := x)
      (by have := lt_of_le_of_ne hx.1 (Ne.symm hx1); push_cast at this; exact this)
      (by have := lt_of_le_of_ne hx.2 hx2; push_cast at this; exact this)
    rw [← hGx x, hx0] at hpos
    have : 0 < δ ^ 2 := by positivity
    linarith
  -- Rolle roots in the odd gaps
  have hr : ∀ t : ℕ, ∃ r : ℝ, t + 2 ≤ D → r ∈ Set.Ioo (2 * t + 1 : ℝ) (2 * t + 2) ∧ T.derivative.eval r = 0 := by
    intro t
    by_cases ht : t + 2 ≤ D
    · obtain ⟨r, hr1, hr2⟩ := rolle_poly T (a := ((2 * t + 1 : ℕ) : ℝ)) (b := ((2 * t + 2 : ℕ) : ℝ))
        (by push_cast; linarith) (hodd t ht)
      refine ⟨r, fun _ => ⟨?_, hr2⟩⟩
      push_cast at hr1; exact hr1
    · exact ⟨0, fun h => absurd h ht⟩
  choose r hr using hr
  have hT'ne : T.derivative ≠ 0 := by
    intro h0
    have := eq_C_of_derivative_eq_zero h0
    rw [this, natDegree_C] at hdeg; omega
  have hT'deg : T.derivative.natDegree = D - 1 := by rw [natDegree_derivative, hdeg]
  -- even gaps: sign change
  have heven : ∀ s, s + 1 ≤ D → T.eval ((2 * s + 1 : ℕ) : ℝ) = -T.eval ((2 * s : ℕ) : ℝ) := by
    intro s hs
    rcases heq_or (2 * s + 1) (2 * s) (by omega) (by omega) with h | h
    swap; · exact h
    exfalso
    obtain ⟨r0, hr0, hr0'⟩ := rolle_poly T (a := ((2 * s : ℕ) : ℝ)) (b := ((2 * s + 1 : ℕ) : ℝ))
      (by push_cast; linarith) h.symm
    push_cast at hr0
    let f : Fin D → ℝ := fun t => if (t : ℕ) + 1 < D then r t else r0
    have hf : Function.Injective f := by
      intro t t' htt
      simp only [f] at htt
      by_contra hne
      have hne' : (t : ℕ) ≠ t' := fun e => hne (Fin.ext e)
      split_ifs at htt with h1 h2 h2
      · have a1 := (hr t (by omega)).1; have a2 := (hr t' (by omega)).1
        rw [htt] at a1
        rcases lt_or_gt_of_ne hne' with hl | hl
        · have : ((t : ℕ) : ℝ) + 1 ≤ (t' : ℕ) := by exact_mod_cast hl
          linarith [a1.2, a2.1]
        · have : ((t' : ℕ) : ℝ) + 1 ≤ (t : ℕ) := by exact_mod_cast hl
          linarith [a1.1, a2.2]
      · have a1 := (hr t (by omega)).1
        rw [htt] at a1
        rcases lt_trichotomy (t : ℕ) s with hl | hl | hl
        · have hl' : ((t : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast hl
          linarith [a1.2, hr0.1]
        · have hl' : ((t : ℕ) : ℝ) = s := by exact_mod_cast hl
          linarith [a1.1, hr0.2]
        · have hl' : ((t : ℕ) : ℝ) ≥ s + 1 := by exact_mod_cast hl
          linarith [a1.1, hr0.2]
      · have a2 := (hr t' (by omega)).1
        rw [← htt] at a2
        rcases lt_trichotomy (t' : ℕ) s with hl | hl | hl
        · have hl' : ((t' : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast hl
          linarith [a2.2, hr0.1]
        · have hl' : ((t' : ℕ) : ℝ) = s := by exact_mod_cast hl
          linarith [a2.1, hr0.2]
        · have hl' : ((t' : ℕ) : ℝ) ≥ s + 1 := by exact_mod_cast hl
          linarith [a2.1, hr0.2]
      · omega
    have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero T.derivative hf (fun t => by
      simp only [f]; split_ifs with h1
      · exact (hr t (by omega)).2
      · exact hr0') (by rw [Fintype.card_fin, hT'deg]; omega)
    exact hT'ne this
  -- `T(i+2) = -T(i)`
  have hstep : ∀ i, i + 3 ≤ 2 * D → T.eval ((i + 2 : ℕ) : ℝ) + T.eval (i : ℝ) = 0 := by
    intro i hi
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' i
    · have h1 := hodd s (by omega)
      have h2 := heven s (by omega)
      rw [show 2 * s + 2 = 2 * s + 2 from rfl, ← h1, h2]; ring
    · have h1 := hodd s (by omega)
      have h2 := heven (s + 1) (by omega)
      rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by ring, h2, show 2 * (s + 1) = 2 * s + 2 by ring, ← h1]
      ring
  -- the polynomial `T(z+2) + T(z)`
  set Q := T.comp (X + C 2) + T with hQ
  have hcomp_deg : (T.comp (X + C 2)).natDegree = D := by
    rw [natDegree_comp, natDegree_X_add_C, hdeg, mul_one]
  have hcomp_lc : (T.comp (X + C 2)).leadingCoeff = 1 := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; norm_num), hmon, leadingCoeff_X_add_C, one_pow, one_mul]
  have hQ0 : Q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q (f := fun i : Fin (2 * D - 2) => ((i : ℕ) : ℝ))
      (fun i j h => Fin.ext (by simp only at h; exact_mod_cast h)) (fun i => ?_) ?_
    · have := hstep i (by omega)
      simp only [hQ, eval_add, eval_comp, eval_X, eval_C]
      push_cast at this ⊢; linarith
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt ((natDegree_add_le _ _).trans (by rw [hcomp_deg, hdeg, max_self])) (by omega)
  have hcoef : Q.coeff D = 2 := by
    rw [hQ, coeff_add]
    have e1 : (T.comp (X + C 2)).coeff D = 1 := by rw [← hcomp_deg]; exact hcomp_lc
    have e2 : T.coeff D = 1 := by rw [← hdeg]; exact hmon
    rw [e1, e2]; norm_num
  rw [hQ0, coeff_zero] at hcoef
  norm_num at hcoef

/-- **Three values.** A monic real `S` of degree `D ≥ 3` with `deg(S² - G) ≤ D` takes three distinct values on
`0, …, 2D-1`, in some order. -/
theorem three_values {D : ℕ} (hD : 3 ≤ D) (S : ℝ[X]) (hdeg : S.natDegree = D) (hmon : S.leadingCoeff = 1)
    (hsq : (S ^ 2 - ∏ j ∈ range (2 * D), (X - C (j : ℝ))).natDegree ≤ D) :
    ∃ u v w : ℕ, u < 2 * D ∧ v < 2 * D ∧ w < 2 * D ∧
      S.eval (u : ℝ) < S.eval (v : ℝ) ∧ S.eval (v : ℝ) < S.eval (w : ℝ) := by
  by_contra hno
  push Not at hno
  set α := S.eval ((0 : ℕ) : ℝ) with hα
  -- three distinct values would give an ordered triple
  have hthree : ∀ i j l, i < 2 * D → j < 2 * D → l < 2 * D → S.eval (i : ℝ) ≠ S.eval (j : ℝ) →
      S.eval (j : ℝ) ≠ S.eval (l : ℝ) → S.eval (i : ℝ) ≠ S.eval (l : ℝ) → False := by
    intro i j l hi hj hl h1 h2 h3
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
      rcases lt_or_gt_of_ne h3 with c | c
    all_goals first
      | linarith
      | (have := hno i j l hi hj hl (by linarith); linarith)
      | (have := hno i l j hi hl hj (by linarith); linarith)
      | (have := hno j i l hj hi hl (by linarith); linarith)
      | (have := hno j l i hj hl hi (by linarith); linarith)
      | (have := hno l i j hl hi hj (by linarith); linarith)
      | (have := hno l j i hl hj hi (by linarith); linarith)
  by_cases hconst : ∀ i < 2 * D, S.eval (i : ℝ) = α
  · have h0 : S - C α = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (2 * D) => ((i : ℕ) : ℝ))
        (fun i j h => Fin.ext (by simp only at h; exact_mod_cast h)) (fun i => by
          show (S - C α).eval ((i : ℕ) : ℝ) = 0
          rw [eval_sub, eval_C, hconst i i.2, sub_self]) ?_
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le hdeg.le (by simp))) (by omega)
    have : S = C α := sub_eq_zero.1 h0
    rw [this, natDegree_C] at hdeg; omega
  push Not at hconst
  obtain ⟨j1, hj1, hβ⟩ := hconst
  set β := S.eval (j1 : ℝ) with hβdef
  have htwo : ∀ i < 2 * D, S.eval (i : ℝ) = α ∨ S.eval (i : ℝ) = β := by
    intro i hi
    by_contra h
    push Not at h
    exact hthree 0 j1 i (by omega) hj1 hi (Ne.symm hβ) (Ne.symm h.2) (Ne.symm h.1)
  set m := (α + β) / 2
  set δ := (β - α) / 2 with hδdef
  have hδ : δ ≠ 0 := by intro h; apply hβ; rw [hδdef] at h; linarith
  set T := S - C m with hT
  have hTdeg : T.natDegree = D := by rw [hT, natDegree_sub_C, hdeg]
  have hTmon : T.leadingCoeff = 1 := by
    rw [leadingCoeff, hTdeg, hT, coeff_sub, coeff_C, if_neg (by omega), sub_zero, ← hdeg]; exact hmon
  refine not_two_values hD T hTdeg hTmon δ hδ ?_ (fun i hi => ?_)
  · rw [← sub_eq_zero]
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (2 * D) => ((i : ℕ) : ℝ))
      (fun i j h => Fin.ext (by simp only at h; exact_mod_cast h)) (fun i => ?_) ?_
    · have hG0 : (∏ j ∈ range (2 * D), (X - C (j : ℝ))).eval ((i : ℕ) : ℝ) = 0 := by
        rw [eval_prod]; exact prod_eq_zero (mem_range.2 i.2) (by simp)
      simp only [eval_sub, eval_pow, eval_C, hG0, hT]
      rcases htwo i i.2 with h | h <;> rw [h] <;> ring
    · rw [Fintype.card_fin]
      have : T ^ 2 - C (δ ^ 2) - ∏ j ∈ range (2 * D), (X - C (j : ℝ)) =
          (S ^ 2 - ∏ j ∈ range (2 * D), (X - C (j : ℝ))) - C (2 * m) * S + C (m ^ 2 - δ ^ 2) := by
        rw [hT]; simp only [C_mul, C_sub, C_pow, map_ofNat]; ring
      rw [this]
      refine lt_of_le_of_lt ?_ (by omega : D < 2 * D)
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le hsq ?_)) (by rw [natDegree_C]; omega))
      exact (natDegree_C_mul_le _ _).trans hdeg.le
  · simp only [hT, eval_sub, eval_C]
    rcases htwo i hi with h | h <;> rw [h]
    · right; ring
    · left; ring

end LeanProofs.E142.PeriodicLifts
