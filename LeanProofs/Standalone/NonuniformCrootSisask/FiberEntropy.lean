import LeanProofs.Standalone.NonuniformCrootSisask.StatementsMain
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/-!
# Entropy tools for Lemma 4.1 of nonuniform-croot-sisask

* the log-sum bound `∑_{i ∈ S} -a_i log a_i ≤ α log |S| - α log α` for `a ≥ 0`, `α = ∑ a` (Jensen for the concave
  `negMulLog`);
* the entropy of the product law: `∑_X -f log f = k ∑_x -Q log Q`, `f = Q^{⊗k}`;
* `D(Q) log 2 = log N - H(Q)` (`H` in nats).
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset Real

/-- Log-sum: `∑_{i ∈ S} negMulLog (a i) ≤ α log |S| + negMulLog α` with `α = ∑_{i ∈ S} a i`. -/
lemma sum_negMulLog_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) :
    ∑ i ∈ S, negMulLog (a i) ≤ (∑ i ∈ S, a i) * Real.log S.card + negMulLog (∑ i ∈ S, a i) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simp
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  set α := ∑ i ∈ S, a i
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ => (1 : ℝ) / S.card) (p := a)
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun i hi => ha i hi)
  simp only [smul_eq_mul] at hJ
  rw [← mul_sum, ← mul_sum] at hJ
  -- `(1/n) ∑ negMulLog a ≤ negMulLog (α/n)`
  have e : negMulLog (1 / S.card * α) = 1 / S.card * (α * Real.log S.card + negMulLog α) := by
    rcases (show 0 ≤ α from sum_nonneg ha).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · unfold negMulLog
      rw [Real.log_mul (by positivity) hpos.ne', one_div, Real.log_inv]
      ring
  rw [e] at hJ
  exact le_of_mul_le_mul_left hJ (by positivity)

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Marginalization: `∑_X (∏_i Q(X_i)) g(X_j) = ∑_x Q(x) g(x)` for a probability distribution `Q`. -/
lemma sum_prodW_mul_comp {Q : G → ℝ} (hQ : IsProbDist Q) {k : ℕ} (j : Fin k) (g : G → ℝ) :
    ∑ X : Fin k → G, prodW Q X * g (X j) = ∑ x, Q x * g x := by
  classical
  set F : Fin k → G → ℝ := fun i y => if i = j then Q y * g y else Q y
  have h1 : ∀ X : Fin k → G, prodW Q X * g (X j) = ∏ i, F i (X i) := by
    intro X
    unfold prodW
    have : ∀ i, F i (X i) = Q (X i) * (if i = j then g (X i) else 1) := fun i => by
      simp only [F]; split_ifs <;> ring
    simp_rw [this, prod_mul_distrib, prod_ite_eq' univ j (fun i => g (X i)), if_pos (mem_univ j)]
  simp_rw [h1]
  rw [← Fintype.prod_sum]
  rw [← Finset.prod_erase_mul _ _ (mem_univ j)]
  have h2 : ∀ i ∈ univ.erase j, ∑ y, F i y = 1 := fun i hi => by
    simp only [F, if_neg (ne_of_mem_erase hi)]; exact hQ.2
  rw [prod_eq_one h2, one_mul]
  simp [F]

lemma negMulLog_prodW {Q : G → ℝ} (hQ : IsProbDist Q) {k : ℕ} (X : Fin k → G) :
    negMulLog (prodW Q X) = -(prodW Q X * ∑ j, Real.log (Q (X j))) := by
  unfold negMulLog prodW
  by_cases h : ∃ j, Q (X j) = 0
  · obtain ⟨j, hj⟩ := h
    have : ∏ i, Q (X i) = 0 := prod_eq_zero (mem_univ j) hj
    rw [this]; simp
  · push Not at h
    rw [Real.log_prod (fun j _ => h j)]
    ring

/-- `H(Q^{⊗k}) = k H(Q)` (nats). -/
lemma sum_negMulLog_prodW {Q : G → ℝ} (hQ : IsProbDist Q) (k : ℕ) :
    ∑ X : Fin k → G, negMulLog (prodW Q X) = k * ∑ x, negMulLog (Q x) := by
  have hlog : ∀ j : Fin k, ∑ X : Fin k → G, prodW Q X * Real.log (Q (X j)) = ∑ x, Q x * Real.log (Q x) :=
    fun j => sum_prodW_mul_comp hQ j (fun y => Real.log (Q y))
  calc ∑ X : Fin k → G, negMulLog (prodW Q X)
      = ∑ X : Fin k → G, -(∑ j, prodW Q X * Real.log (Q (X j))) := by
        simp_rw [negMulLog_prodW hQ, mul_sum]
    _ = -(∑ j, ∑ X : Fin k → G, prodW Q X * Real.log (Q (X j))) := by
        rw [sum_neg_distrib, Finset.sum_comm]
    _ = -(∑ _j : Fin k, ∑ x, Q x * Real.log (Q x)) := by simp_rw [hlog]
    _ = k * ∑ x, negMulLog (Q x) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_neg, ← sum_neg_distrib]
        congr 1
        exact sum_congr rfl fun x _ => by unfold negMulLog; ring

/-- `D(Q) log 2 = log N - H(Q)`. -/
lemma deficiency_mul_log_two {Q : G → ℝ} (hQ : IsProbDist Q) :
    deficiency Q * Real.log 2 = Real.log (Fintype.card G) - ∑ x, negMulLog (Q x) := by
  classical
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hl2 : Real.log 2 ≠ 0 := by positivity
  unfold deficiency
  rw [sum_mul]
  have h1 : ∀ x ∈ univ.filter (fun x => Q x ≠ 0),
      Q x * Real.logb 2 ((Fintype.card G : ℝ) * Q x) * Real.log 2 =
        Q x * Real.log (Fintype.card G) - negMulLog (Q x) := by
    intro x hx
    have hq : Q x ≠ 0 := (mem_filter.1 hx).2
    rw [Real.logb, Real.log_mul hN.ne' hq]
    unfold negMulLog
    field_simp
    ring
  rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul]
  have h2 : ∑ x ∈ univ.filter (fun x => Q x ≠ 0), Q x = 1 := by
    rw [← hQ.2, Finset.sum_filter_ne_zero]
  have h3 : ∑ x ∈ univ.filter (fun x => Q x ≠ 0), negMulLog (Q x) = ∑ x, negMulLog (Q x) := by
    rw [Finset.sum_filter_of_ne]
    intro x _ hx h0
    exact hx (by rw [h0]; simp)
  rw [h2, h3, one_mul]

end LeanProofs.Standalone.NonuniformCrootSisask
