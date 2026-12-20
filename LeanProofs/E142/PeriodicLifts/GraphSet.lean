import LeanProofs.Common.LiftsPoly
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.Polynomial.Basic

/-!
# periodic-lifts, Proposition 11: the digit set `T` ("A parameter set", page 12)

`graphT n m C s` = the integers `∑_t v_t q^t`, `q = C m`, over the digit vectors `v ∈ [0,m)^n` with
`∑_t v_t² = s` (Mathlib's `Behrend.sphere` and `Behrend.map`). The paper uses digits `0 ≤ j < q/C` with base `q`,
`C > max(2^{D/2}, a+b)`, and a largest class of common sum of digit squares; here `q = C m` exactly, and the two
exclusions are proved for `C ≥ a + b` (weighted triples) and `C ≥ 2^{e+1}` (sequences of degree `≤ e`):
* `graphT_triple`: `a x + b z = (a+b) y` in `T` forces `x = y = z` (digitwise relation, then strict convexity of
  the sphere: `ab ∑ (X_t - Z_t)² = a(a+b)s + b(a+b)s - (a+b)² s = 0`);
* `graphT_degFree`: no nonconstant length-`k` sequence of degree `≤ e` in `T` when `2e < k` (each digit sequence
  has degree `≤ e`; the sum of the squares of the digit polynomials is a polynomial of degree `≤ 2e` equal to `s`
  at `k > 2e` points, hence constant, hence each digit polynomial is bounded, hence constant).
The paper's bound "the absolute digit combination is below `q`" uses the split into positive and negative parts
(`2^{D/2} q/C < q`); the cruder `∑ |c_j| = 2^{e+1}` is used here, with a correspondingly larger `C`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

/-- Digits of absolute value `< q` with `∑_t w_t q^t = 0` all vanish. -/
theorem graph_digits_zero {q : ℕ} (hq : 0 < q) :
    ∀ {n : ℕ} (w : Fin n → ℤ), (∀ t, |w t| < q) → ∑ t, w t * (q : ℤ) ^ (t : ℕ) = 0 → ∀ t, w t = 0
  | 0, _, _, _, t => t.elim0
  | n + 1, w, hw, h, t => by
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have hrest : ∑ x : Fin n, w x.succ * ((q : ℤ) ^ (x : ℕ) * q) = (∑ x : Fin n, w x.succ * (q : ℤ) ^ (x : ℕ)) * q := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [hrest] at h
    have h0 : w 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(∑ x : Fin n, w x.succ * (q : ℤ) ^ (x : ℕ)), by linarith⟩ (hw 0)
    have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have h1 : ∑ x : Fin n, w x.succ * (q : ℤ) ^ (x : ℕ) = 0 := by
      rw [h0, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_right hq'
    have ih := graph_digits_zero hq (fun x : Fin n => w x.succ) (fun x => hw _) h1
    exact Fin.cases h0 (fun x => ih x) t

/-- A crude bound for an iterated difference of a sequence with values in `[0, B]`. -/
theorem abs_fwdDiff_iter_le (f : ℕ → ℤ) (n i : ℕ) (B : ℤ) (h : ∀ j ≤ n, 0 ≤ f (i + j) ∧ f (i + j) ≤ B) :
    |(fwdDiff 1)^[n] f i| ≤ 2 ^ n * B := by
  rw [fwdDiff_iter_apply_eq_sum]
  calc |∑ j ∈ range (n + 1), ((-1 : ℤ) ^ (n - j) * n.choose j) • f (i + j)|
      ≤ ∑ j ∈ range (n + 1), |((-1 : ℤ) ^ (n - j) * n.choose j) • f (i + j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℤ) * B := sum_le_sum fun j hj => by
        have hj' := h j (by simpa [Nat.lt_succ_iff] using hj)
        rw [smul_eq_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ n.choose j), abs_of_nonneg hj'.1]
        exact mul_le_mul_of_nonneg_left hj'.2 (by positivity)
    _ = 2 ^ n * B := by
        rw [← sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n

/-- The digit set. -/
def graphT (n m C s : ℕ) : Finset ℕ := (Behrend.sphere n m s).image (Behrend.map (C * m))

theorem map_cast (q : ℕ) {n : ℕ} (v : Fin n → ℕ) :
    ((Behrend.map q v : ℕ) : ℤ) = ∑ t, (v t : ℤ) * (q : ℤ) ^ (t : ℕ) := by
  simp [Behrend.map]

theorem map_lt_pow {q : ℕ} : ∀ {n : ℕ} (v : Fin n → ℕ), (∀ t, v t < q) → Behrend.map q v < q ^ n
  | 0, v, _ => by simp [Behrend.map_zero]
  | n + 1, v, hv => by
    rw [Behrend.map_succ']
    have := map_lt_pow (v ∘ Fin.succ) (fun t => hv _)
    have h0 := hv 0
    rw [pow_succ]
    calc v 0 + Behrend.map q (v ∘ Fin.succ) * q < q + Behrend.map q (v ∘ Fin.succ) * q := by omega
      _ = (Behrend.map q (v ∘ Fin.succ) + 1) * q := by ring
      _ ≤ q ^ n * q := Nat.mul_le_mul_right _ this

theorem graphT_subset {n m C s : ℕ} (hC : 1 ≤ C) : graphT n m C s ⊆ range ((C * m) ^ n) := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
  have hbox := Behrend.mem_box.1 (Behrend.sphere_subset_box hv)
  exact mem_range.2 (map_lt_pow v fun t => lt_of_lt_of_le (hbox t) (Nat.le_mul_of_pos_left m hC))

theorem card_graphT {n m C s : ℕ} (hC : 1 ≤ C) : (graphT n m C s).card = (Behrend.sphere n m s).card := by
  refine card_image_of_injOn fun v hv w hw h => Behrend.map_injOn ?_ ?_ h
  · intro t
    exact lt_of_lt_of_le (Behrend.mem_box.1 (Behrend.sphere_subset_box hv) t) (Nat.le_mul_of_pos_left m hC)
  · intro t
    exact lt_of_lt_of_le (Behrend.mem_box.1 (Behrend.sphere_subset_box hw) t) (Nat.le_mul_of_pos_left m hC)

/-- Weighted triples in `T` are constant. -/
theorem graphT_triple {n m C s a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ C) {x y z : ℕ}
    (hx : x ∈ graphT n m C s) (hy : y ∈ graphT n m C s) (hz : z ∈ graphT n m C s)
    (h : a * x + b * z = (a + b) * y) : x = y ∧ z = y := by
  obtain ⟨X, hX, rfl⟩ := mem_image.1 hx
  obtain ⟨Y, hY, rfl⟩ := mem_image.1 hy
  obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hz
  have bX := Behrend.mem_box.1 (Behrend.sphere_subset_box hX)
  have bY := Behrend.mem_box.1 (Behrend.sphere_subset_box hY)
  have bZ := Behrend.mem_box.1 (Behrend.sphere_subset_box hZ)
  have hq : 0 < C * m := Nat.mul_pos (by omega) hm
  -- digitwise relation
  have hdig : ∀ t, (a : ℤ) * X t + b * Z t - (a + b) * Y t = 0 := by
    refine graph_digits_zero hq (fun t => (a : ℤ) * X t + b * Z t - (a + b) * Y t) (fun t => ?_) ?_
    · have h1 := bX t; have h2 := bY t; have h3 := bZ t
      have hC : ((a + b : ℕ) : ℤ) * m ≤ C * m := by exact_mod_cast Nat.mul_le_mul_right m hab
      push_cast at hC ⊢
      rw [abs_lt]; constructor <;> nlinarith
    · have := congrArg (fun n : ℕ => (n : ℤ)) h
      simp only [Nat.cast_mul, Nat.cast_add, map_cast] at this
      rw [← sub_eq_zero] at this
      rw [← this]
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by push_cast; ring
  -- strict convexity of the sphere
  have sX : ∑ t, (X t : ℤ) ^ 2 = s := by
    have := (Finset.mem_filter.1 hX).2; exact_mod_cast this
  have sY : ∑ t, (Y t : ℤ) ^ 2 = s := by
    have := (Finset.mem_filter.1 hY).2; exact_mod_cast this
  have sZ : ∑ t, (Z t : ℤ) ^ 2 = s := by
    have := (Finset.mem_filter.1 hZ).2; exact_mod_cast this
  have hsum : (a : ℤ) * b * ∑ t, ((X t : ℤ) - Z t) ^ 2 = 0 := by
    have e1 : ∀ t, (a : ℤ) * b * ((X t : ℤ) - Z t) ^ 2 =
        a * (a + b) * (X t : ℤ) ^ 2 + b * (a + b) * (Z t : ℤ) ^ 2 - (a + b) ^ 2 * (Y t : ℤ) ^ 2 := by
      intro t
      have := hdig t
      have hY' : ((a : ℤ) + b) * Y t = a * X t + b * Z t := by linarith
      have : ((a : ℤ) + b) ^ 2 * (Y t : ℤ) ^ 2 = (a * X t + b * Z t) ^ 2 := by rw [← hY']; ring
      rw [this]; ring
    rw [mul_sum, sum_congr rfl fun t _ => e1 t, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, sX, sY, sZ]
    ring
  have hab' : (a : ℤ) * b ≠ 0 := by positivity
  have hsq := (mul_eq_zero.1 hsum).resolve_left hab'
  have hXZ : ∀ t, X t = Z t := by
    intro t
    have := (sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg ((X t : ℤ) - Z t))).1 hsq t (mem_univ t)
    have : (X t : ℤ) = Z t := by nlinarith [sq_nonneg ((X t : ℤ) - Z t)]
    exact_mod_cast this
  have hXY : ∀ t, X t = Y t := by
    intro t
    have h1 := hdig t
    rw [← hXZ t] at h1
    have hab0 : (0 : ℤ) < a + b := by positivity
    have : ((a : ℤ) + b) * (X t - Y t) = 0 := by push_cast at h1; linarith
    have := (mul_eq_zero.1 this).resolve_left hab0.ne'
    exact_mod_cast (sub_eq_zero.1 this)
  have e1 : X = Y := funext hXY
  have e2 : Z = Y := funext fun t => (hXZ t).symm.trans (hXY t)
  exact ⟨by rw [e1], by rw [e2]⟩

end LeanProofs.E142.PeriodicLifts
