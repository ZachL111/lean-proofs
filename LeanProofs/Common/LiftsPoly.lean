import LeanProofs.Common.Lifts
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots

/-!
# Degree of a finite sequence: basic calculus and agreement with polynomials

* `fwdDiff_iter_congr`: `Δ^n x (i)` only depends on `x i, …, x (i+n)`.
* `degLE_iff_exists_poly`: over `ℝ`, a length-`k` sequence has degree at most `D` iff it agrees on
  `0, …, k-1` with a real polynomial of degree at most `D` (periodic-lifts line 152: "Over the reals this is
  equivalent to agreement with a polynomial, by interpolation at the first D+1 positions and the difference
  recurrence").
* closure of `DegLE` under sums, scalar multiples, casts.
-/

namespace LeanProofs

open Finset Polynomial

theorem fwdDiff_iter_apply_eq_sum {G : Type*} [AddCommGroup G] (x : ℕ → G) (n i : ℕ) :
    (fwdDiff 1)^[n] x i = ∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * n.choose j) • x (i + j) := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp

theorem fwdDiff_iter_congr {G : Type*} [AddCommGroup G] {x y : ℕ → G} {n i : ℕ}
    (h : ∀ j ≤ n, x (i + j) = y (i + j)) : (fwdDiff 1)^[n] x i = (fwdDiff 1)^[n] y i := by
  rw [fwdDiff_iter_apply_eq_sum, fwdDiff_iter_apply_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (by simpa [Nat.lt_succ_iff] using hj)]

theorem fwdDiff_iter_map {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (φ : G →+ G') (x : ℕ → G)
    (n i : ℕ) : (fwdDiff 1)^[n] (fun j => φ (x j)) i = φ ((fwdDiff 1)^[n] x i) := by
  rw [fwdDiff_iter_apply_eq_sum, fwdDiff_iter_apply_eq_sum, map_sum]
  simp [map_zsmul]

theorem fwdDiff_iter_intCast (a : ℕ → ℤ) (n i : ℕ) :
    (fwdDiff 1)^[n] (fun j => (a j : ℝ)) i = (((fwdDiff 1)^[n] a i : ℤ) : ℝ) :=
  fwdDiff_iter_map (Int.castAddHom ℝ) a n i

theorem degLE_intCast_iff {k D : ℕ} {a : ℕ → ℤ} :
    DegLE k D (fun j => (a j : ℝ)) ↔ DegLE k D a := by
  unfold DegLE
  simp only [fwdDiff_iter_intCast, Int.cast_eq_zero]

theorem DegLE.add {G : Type*} [AddCommGroup G] {k D : ℕ} {x y : ℕ → G} (hx : DegLE k D x)
    (hy : DegLE k D y) : DegLE k D (x + y) := by
  intro i hi
  rw [fwdDiff_iter_add, Pi.add_apply, hx i hi, hy i hi, add_zero]

theorem DegLE.sub {G : Type*} [AddCommGroup G] {k D : ℕ} {x y : ℕ → G} (hx : DegLE k D x)
    (hy : DegLE k D y) : DegLE k D (x - y) := by
  intro i hi
  rw [fwdDiff_iter_apply_eq_sum]
  have hx' := hx i hi; have hy' := hy i hi
  rw [fwdDiff_iter_apply_eq_sum] at hx' hy'
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, hx', hy', sub_zero]

theorem DegLE.const_mul {k D : ℕ} {x : ℕ → ℝ} (hx : DegLE k D x) (c : ℝ) :
    DegLE k D (fun j => c * x j) := by
  intro i hi
  have h := fwdDiff_iter_map (AddMonoidHom.mulLeft c) x (D + 1) i
  simp only [AddMonoidHom.coe_mulLeft] at h
  rw [h, hx i hi, mul_zero]

theorem DegLE.smul {R G : Type*} [Monoid R] [AddCommGroup G] [DistribMulAction R G] {k D : ℕ}
    {x : ℕ → G} (hx : DegLE k D x) (c : R) : DegLE k D (c • x) := by
  intro i hi
  rw [fwdDiff_iter_const_smul, Pi.smul_apply, hx i hi, smul_zero]

theorem fwdDiff_iter_const {G : Type*} [AddCommGroup G] (n : ℕ) (c : G) :
    (fwdDiff 1)^[n + 1] (fun _ : ℕ => c) = fun _ => 0 := by
  rw [Function.iterate_succ_apply, fwdDiff_const]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, fwdDiff_const, ih]

theorem degLE_const {G : Type*} [AddCommGroup G] (k D : ℕ) (c : G) : DegLE k D (fun _ => c) := by
  intro i _
  rw [fwdDiff_iter_const]

/-- The `(D+1)`-st differences of a polynomial of degree `≤ D`, sampled at the naturals, vanish. -/
theorem fwdDiff_iter_poly_eval {P : ℝ[X]} {n : ℕ} (hP : P.natDegree < n) (i : ℕ) :
    (fwdDiff 1)^[n] (fun j : ℕ => P.eval (j : ℝ)) i = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) (i : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  rw [fwdDiff_iter_apply_eq_sum]
  simpa [Nat.cast_add] using h

/-- Agreement with a real polynomial of degree `≤ D` on `0, …, k-1` gives degree `≤ D`. -/
theorem degLE_of_poly {k D : ℕ} {x : ℕ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ D)
    (hx : ∀ i < k, x i = P.eval (i : ℝ)) : DegLE k D x := by
  intro i hi
  rw [fwdDiff_iter_congr (y := fun j : ℕ => P.eval (j : ℝ)) (fun j hj => hx _ (by omega))]
  exact fwdDiff_iter_poly_eval (by omega) i

/-- Newton's polynomial `∑_{j ≤ D} c_j binom(X, j)`. -/
noncomputable def newtonPoly (D : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (D + 1), Polynomial.C (c j / (j.factorial : ℝ)) * descPochhammer ℝ j

theorem newtonPoly_natDegree (D : ℕ) (c : ℕ → ℝ) : (newtonPoly D c).natDegree ≤ D := by
  unfold newtonPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  simpa [Nat.lt_succ_iff] using hj

theorem newtonPoly_eval (D : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    (newtonPoly D c).eval (m : ℝ) = ∑ j ∈ range (D + 1), (m.choose j : ℝ) * c j := by
  unfold newtonPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  push_cast
  field_simp

/-- High differences at `0` vanish for a sequence of degree `≤ D`. -/
theorem fwdDiff_iter_zero_of_degLE {k D : ℕ} {x : ℕ → ℝ} (hx : DegLE k D x) {j : ℕ}
    (hj1 : D + 1 ≤ j) (hj2 : j < k) : (fwdDiff 1)^[j] x 0 = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj1
  rw [add_comm, Function.iterate_add_apply, fwdDiff_iter_apply_eq_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm' : m ≤ l := by simpa [Nat.lt_succ_iff] using hm
  rw [zero_add, hx m (by omega), smul_zero]

/-- Newton's formula for a sequence of degree `≤ D`, at positions `< k`. -/
theorem eq_newton_of_degLE {k D : ℕ} {x : ℕ → ℝ} (hx : DegLE k D x) {m : ℕ} (hm : m < k) :
    x m = ∑ j ∈ range (D + 1), (m.choose j : ℝ) * (fwdDiff 1)^[j] x 0 := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) x m 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
  rw [h]
  have key : ∀ N, m + 1 ≤ N → D + 1 ≤ N →
      ∑ j ∈ range N, (m.choose j : ℝ) * (fwdDiff 1)^[j] x 0 =
      ∑ j ∈ range (D + 1), (m.choose j : ℝ) * (fwdDiff 1)^[j] x 0 := by
    intro N h1 h2
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 h2) fun j hj hj' => ?_
    have hjN := Finset.mem_range.1 hj
    have hjD : D + 1 ≤ j := by simpa using hj'
    rcases Nat.lt_or_ge m j with hmj | hmj
    · rw [Nat.choose_eq_zero_of_lt hmj]; simp
    · rw [fwdDiff_iter_zero_of_degLE hx hjD (by omega), mul_zero]
  have key2 : ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (fwdDiff 1)^[j] x 0 =
      ∑ j ∈ range (m + D + 2), (m.choose j : ℝ) * (fwdDiff 1)^[j] x 0 := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hj' => ?_
    have : m < j := by simpa using hj'
    rw [Nat.choose_eq_zero_of_lt this]; simp
  rw [key2, key _ (by omega) (by omega)]

/-- **Degree and polynomials.** Over `ℝ`, a length-`k` sequence has degree at most `D` iff it agrees on
`0, …, k-1` with a real polynomial of degree at most `D`. -/
theorem degLE_iff_exists_poly {k D : ℕ} {x : ℕ → ℝ} :
    DegLE k D x ↔ ∃ P : ℝ[X], P.natDegree ≤ D ∧ ∀ i < k, x i = P.eval (i : ℝ) := by
  constructor
  · intro hx
    refine ⟨newtonPoly D (fun j => (fwdDiff 1)^[j] x 0), newtonPoly_natDegree _ _, fun i hi => ?_⟩
    rw [newtonPoly_eval, eq_newton_of_degLE hx hi]
  · rintro ⟨P, hP, hx⟩
    exact degLE_of_poly hP hx

end LeanProofs
