import LeanProofs.Common.LiftsPoly
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial

/-!
# periodic-lifts, Proposition 11: sequences of bounded degree over a ring (Newton form)

* `fwdDiff_iter_zero_of_degLE'`, `newton_of_degLE`: a length-`k` sequence of degree `≤ D` in any additive group
  is `f j = ∑_{r ≤ D} C(j, r) Δ^r f(0)` for `j < k` (Gregory-Newton, Mathlib's `shift_eq_sum_fwdDiff_iter`).
* `exists_poly_zmod`: over `ZMod p` with `D < p` it is the sequence of values of a polynomial of degree `≤ D`
  (`∑_r Δ^r f(0) (r!)⁻¹ descPochhammer r`).
* `fwdDiff_iter_eval_nat`, `degLE_eval`: values of a polynomial of degree `≤ e` at `0, 1, 2, …` have vanishing
  `(e+1)`-st differences, over any commutative ring.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

theorem fwdDiff_iter_zero_of_degLE' {G : Type*} [AddCommGroup G] {k D : ℕ} {f : ℕ → G}
    (hf : DegLE k D f) {r : ℕ} (hr : D < r) (hrk : r < k) : (fwdDiff 1)^[r] f 0 = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hr
  rw [show D + l + 1 = l + (D + 1) by ring, Function.iterate_add_apply, fwdDiff_iter_apply_eq_sum]
  refine sum_eq_zero fun j hj => ?_
  have hj' : j ≤ l := by simpa [Nat.lt_succ_iff] using hj
  rw [hf (0 + j) (by omega), smul_zero]

theorem newton_of_degLE {G : Type*} [AddCommGroup G] {k D : ℕ} {f : ℕ → G} (hf : DegLE k D f) {j : ℕ}
    (hj : j < k) : f j = ∑ r ∈ range (D + 1), j.choose r • (fwdDiff 1)^[r] f 0 := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) f j 0
  simp only [smul_eq_mul, mul_one, zero_add] at h
  rw [h]
  have e1 : ∑ r ∈ range (j + 1), j.choose r • (fwdDiff 1)^[r] f 0 =
      ∑ r ∈ range (max (j + 1) (D + 1)), j.choose r • (fwdDiff 1)^[r] f 0 := by
    refine sum_subset (range_subset_range.2 (le_max_left _ _)) fun r hr hr' => ?_
    simp only [mem_range, not_lt] at hr hr'
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  have e2 : ∑ r ∈ range (D + 1), j.choose r • (fwdDiff 1)^[r] f 0 =
      ∑ r ∈ range (max (j + 1) (D + 1)), j.choose r • (fwdDiff 1)^[r] f 0 := by
    refine sum_subset (range_subset_range.2 (le_max_right _ _)) fun r hr hr' => ?_
    simp only [mem_range, not_lt] at hr hr'
    rw [fwdDiff_iter_zero_of_degLE' hf (by omega) (by omega), smul_zero]
  rw [e1, e2]

theorem exists_poly_zmod {p : ℕ} [Fact p.Prime] {k D : ℕ} (hDp : D < p) {f : ℕ → ZMod p}
    (hf : DegLE k D f) : ∃ P : (ZMod p)[X], P.natDegree ≤ D ∧ ∀ j < k, P.eval (j : ZMod p) = f j := by
  refine ⟨∑ r ∈ range (D + 1), C ((fwdDiff 1)^[r] f 0 * ((r.factorial : ℕ) : ZMod p)⁻¹) *
    descPochhammer (ZMod p) r, ?_, fun j hj => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    rw [descPochhammer_natDegree]; simpa [Nat.lt_succ_iff] using hr
  · rw [newton_of_degLE hf hj, eval_finsetSum]
    refine sum_congr rfl fun r hr => ?_
    have hr' : r < p := by simp only [mem_range] at hr; omega
    have hfac : ((r.factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => (Nat.Prime.dvd_factorial (Fact.out)).1 h |> fun h' => by omega
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      nsmul_eq_mul]
    push_cast
    field_simp

theorem fwdDiff_iter_eval_nat {R : Type*} [CommRing R] (P : R[X]) (n i : ℕ) :
    (fwdDiff 1)^[n] (fun j : ℕ => P.eval (j : R)) i = ((fwdDiff (1 : R))^[n] P.eval) (i : R) := by
  rw [fwdDiff_iter_apply_eq_sum, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j _ => ?_
  congr 2
  simp

theorem degLE_eval {R : Type*} [CommRing R] {P : R[X]} {e : ℕ} (hP : P.natDegree ≤ e) (k : ℕ) :
    DegLE k e (fun j : ℕ => P.eval (j : R)) := by
  intro i _
  rw [fwdDiff_iter_eval_nat, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]
  rfl

end LeanProofs.E142.PeriodicLifts
