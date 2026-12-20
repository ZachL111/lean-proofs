import LeanProofs.Common.ClockRenewal
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Div

/-!
# Hitting-time polynomials of a substochastic matrix and the first-state decomposition

Used for Theorem 1 of `graph-hunt-2/one-tick` in place of the paper's loop erasure. For a nonnegative
matrix `Q` on `Fin d`, an exit vector `t` and a set `S` of allowed states, `hitCoef Q S t v L` is
`(Q_S^L t_S)_v`, the probability of leaving through `t` at step `L + 1` from `v` while staying in `S`
(`Q_S`, `t_S`: zero outside `S`). Proved here, for `v ∈ S` and `S' = S \ {v}`, modulo `X^{K+1}`:

* `eqTo_RP_geom`: `R_v = Σ_m (Q_S^m)_{vv} X^m ≡ Σ_{k ≤ K} F_v^k`, with the first-return polynomial
  `F_v = Q_vv X + Σ_{w ∈ S'} Q_vw X hitPoly(S', Q(·,v), w)` (`firstRet`);
* `eqTo_hitPoly_decomp`: `hitPoly(S, t, v) ≡ R_v · (t_v X + Σ_{w ∈ S'} Q_vw X hitPoly(S', t, w))`.

They come from two ring identities (last exit from `v`, first return to `v`).
-/

namespace LeanProofs

open Polynomial Finset Matrix

/-! ### Two ring identities -/

section RingId

variable {R : Type*} [Ring R]

/-- Last exit decomposition: `e x^k = Σ_{m ≤ k} e x^m e (x(1-e))^{k-m}` for an idempotent `e`. -/
theorem lastExit_identity (x e : R) (he : e * e = e) (k : ℕ) :
    e * x ^ k = ∑ m ∈ range (k + 1), e * x ^ m * e * (x * (1 - e)) ^ (k - m) := by
  induction k with
  | zero => simp [he]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have h1 : ∑ m ∈ range (k + 1), e * x ^ m * e * (x * (1 - e)) ^ (k + 1 - m) =
        (∑ m ∈ range (k + 1), e * x ^ m * e * (x * (1 - e)) ^ (k - m)) * (x * (1 - e)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have : k + 1 - m = (k - m) + 1 := by have := Finset.mem_range.1 hm; omega
      rw [this, pow_succ]; noncomm_ring
    have h2 : e * x ^ (k + 1) * e =
        (∑ m ∈ range (k + 1), e * x ^ m * e * (x * (1 - e)) ^ (k - m)) * (x * e) := by
      rw [← ih, pow_succ]; noncomm_ring
    rw [h1, h2, ← ih, pow_succ]
    noncomm_ring

/-- First return decomposition: `x^m = (x(1-e))^m + Σ_{i<m} (x(1-e))^i x e x^{m-1-i}`. -/
theorem firstReturn_identity (x e : R) (m : ℕ) :
    x ^ m = (x * (1 - e)) ^ m + ∑ i ∈ range m, (x * (1 - e)) ^ i * x * e * x ^ (m - 1 - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one]
    have h1 : ∑ i ∈ range m, (x * (1 - e)) ^ i * x * e * x ^ (m + 1 - 1 - i) =
        (∑ i ∈ range m, (x * (1 - e)) ^ i * x * e * x ^ (m - 1 - i)) * x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : m + 1 - 1 - i = (m - 1 - i) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this, pow_succ]; noncomm_ring
    rw [h1, pow_succ, ih, pow_succ]
    noncomm_ring

end RingId

/-! ### Truncated equality of polynomials -/

/-- `p ≡ q mod X^{K+1}`: the coefficients up to `K` agree. -/
def EqTo (K : ℕ) (p q : Polynomial ℝ) : Prop := ∀ m ≤ K, p.coeff m = q.coeff m

namespace EqTo

variable {K : ℕ} {p q r p' q' : Polynomial ℝ}

lemma refl' (p : Polynomial ℝ) : EqTo K p p := fun _ _ => rfl
lemma symm' (h : EqTo K p q) : EqTo K q p := fun m hm => (h m hm).symm
lemma trans' (h : EqTo K p q) (h' : EqTo K q r) : EqTo K p r := fun m hm => (h m hm).trans (h' m hm)
lemma add' (h : EqTo K p q) (h' : EqTo K p' q') : EqTo K (p + p') (q + q') := fun m hm => by
  rw [coeff_add, coeff_add, h m hm, h' m hm]
lemma mul' (h : EqTo K p q) (h' : EqTo K p' q') : EqTo K (p * p') (q * q') := fun m hm => by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_antidiagonal.1 hx
  rw [h x.1 (by omega), h' x.2 (by omega)]
lemma sum' {ι : Type*} (s : Finset ι) {f g : ι → Polynomial ℝ} (h : ∀ i ∈ s, EqTo K (f i) (g i)) :
    EqTo K (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun m hm => by
  rw [finsetSum_coeff, finsetSum_coeff]; exact Finset.sum_congr rfl fun i hi => h i hi m hm

end EqTo

/-- A polynomial `≡` a polynomial with nonnegative coefficients has its first coefficients summing to at
most the value of the latter at `1`. -/
lemma sum_coeff_le_of_eqTo {K : ℕ} {p q : Polynomial ℝ} (h : EqTo K p q) (hq : NonnegCoeffs q) :
    ∑ m ∈ range (K + 1), p.coeff m ≤ q.eval 1 := by
  rw [Finset.sum_congr rfl fun m hm => h m (by have := Finset.mem_range.1 hm; omega)]
  exact sum_coeff_le_eval_one hq _

/-- If `P ≡ 1 + F P` and `F(0) = 0` then `P ≡ Σ_{k ≤ K} F^k`. -/
lemma eqTo_geom {K : ℕ} {P F : Polynomial ℝ} (hF0 : F.coeff 0 = 0) (h : EqTo K P (1 + F * P)) :
    EqTo K P (∑ k ∈ range (K + 1), F ^ k) := by
  have step : ∀ N, EqTo K P (∑ k ∈ range N, F ^ k + F ^ N * P) := by
    intro N
    induction N with
    | zero => simpa using EqTo.refl' P
    | succ N ih =>
      refine ih.trans' ?_
      have := (EqTo.refl' (F ^ N)).mul' h
      rw [Finset.sum_range_succ, add_assoc]
      refine (EqTo.refl' _).add' (this.trans' ?_)
      rw [mul_add, mul_one, pow_succ, mul_assoc]
      exact EqTo.refl' _
  refine (step (K + 1)).trans' ?_
  have hz : EqTo K (F ^ (K + 1) * P) 0 := by
    intro m hm
    have hdvd : X ^ (K + 1) ∣ F ^ (K + 1) * P :=
      dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.2 hF0) _) _
    obtain ⟨g, hg⟩ := hdvd
    rw [hg, coeff_X_pow_mul', if_neg (by omega), coeff_zero]
  simpa using (EqTo.refl' (∑ k ∈ range (K + 1), F ^ k)).add' hz

/-! ### Restricted matrices and hitting polynomials -/

variable {d : ℕ}

/-- `Q_S`: `Q` with the rows and columns outside `S` set to zero. -/
def rMat (S : Finset (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then Q i j else 0

/-- `t_S`: `t` set to zero outside `S`. -/
def rVec (S : Finset (Fin d)) (t : Fin d → ℝ) : Fin d → ℝ := fun i => if i ∈ S then t i else 0

/-- `(Q_S^L t_S)_v`. -/
def hitCoef (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (t : Fin d → ℝ) (v : Fin d) (L : ℕ) : ℝ :=
  ((rMat S Q) ^ L *ᵥ rVec S t) v

/-- The hitting polynomial `Σ_{L<K} (Q_S^L t_S)_v X^{L+1}`. -/
noncomputable def hitPoly (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (t : Fin d → ℝ) (v : Fin d)
    (K : ℕ) : Polynomial ℝ :=
  ∑ L ∈ range K, C (hitCoef Q S t v L) * X ^ (L + 1)

variable (Q : Matrix (Fin d) (Fin d) ℝ)

lemma hitPoly_coeff (S : Finset (Fin d)) (t : Fin d → ℝ) (v : Fin d) (K m : ℕ) :
    (hitPoly Q S t v K).coeff m = if 1 ≤ m ∧ m ≤ K then hitCoef Q S t v (m - 1) else 0 := by
  simp only [hitPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (m - 1)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hm; exfalso; exact hm (Finset.mem_range.2 (by omega))
  · refine Finset.sum_eq_zero fun L hL => ?_
    have := Finset.mem_range.1 hL
    rw [if_neg (by omega)]

lemma hitPoly_coeff_succ (S : Finset (Fin d)) (t : Fin d → ℝ) (v : Fin d) (K j : ℕ) (hj : j < K) :
    (hitPoly Q S t v K).coeff (j + 1) = hitCoef Q S t v j := by
  rw [hitPoly_coeff, if_pos (by omega)]; rfl

lemma hitPoly_coeff_zero (S : Finset (Fin d)) (t : Fin d → ℝ) (v : Fin d) (K : ℕ) :
    (hitPoly Q S t v K).coeff 0 = 0 := by
  rw [hitPoly_coeff, if_neg (by omega)]

lemma hitPoly_eval_one (S : Finset (Fin d)) (t : Fin d → ℝ) (v : Fin d) (K : ℕ) :
    (hitPoly Q S t v K).eval 1 = ∑ L ∈ range K, hitCoef Q S t v L := by
  simp [hitPoly, eval_finsetSum]

lemma hitPoly_eval_one_eq_sum_coeff (S : Finset (Fin d)) (t : Fin d → ℝ) (v : Fin d) (K : ℕ) :
    (hitPoly Q S t v K).eval 1 = ∑ m ∈ range (K + 1), (hitPoly Q S t v K).coeff m := by
  rw [hitPoly_eval_one, Finset.sum_range_succ', hitPoly_coeff_zero, add_zero]
  exact Finset.sum_congr rfl fun j hj => (hitPoly_coeff_succ Q S t v K j (Finset.mem_range.1 hj)).symm

lemma hitCoef_add (S : Finset (Fin d)) (t t' : Fin d → ℝ) (v : Fin d) (L : ℕ) :
    hitCoef Q S (t + t') v L = hitCoef Q S t v L + hitCoef Q S t' v L := by
  have : rVec S (t + t') = rVec S t + rVec S t' := by
    funext i; simp only [rVec, Pi.add_apply]; split_ifs <;> simp
  simp [hitCoef, this, Matrix.mulVec_add]

lemma hitPoly_add (S : Finset (Fin d)) (t t' : Fin d → ℝ) (v : Fin d) (K : ℕ) :
    hitPoly Q S (t + t') v K = hitPoly Q S t v K + hitPoly Q S t' v K := by
  simp only [hitPoly, hitCoef_add, C_add, add_mul, Finset.sum_add_distrib]

variable {Q}

lemma rMat_nonneg (hQ : ∀ i j, 0 ≤ Q i j) (S : Finset (Fin d)) : ∀ i j, 0 ≤ rMat S Q i j := by
  intro i j; simp only [rMat, Matrix.of_apply]; split_ifs <;> simp [hQ]

lemma pow_nonneg' {M : Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) :
    ∀ i j, 0 ≤ (M ^ n) i j := by
  induction n with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hM k j)

lemma mulVec_nonneg' {M : Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, 0 ≤ M i j) {x : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ (M *ᵥ x) i := by
  intro i; simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hx j)

lemma rVec_nonneg {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i) (S : Finset (Fin d)) : ∀ i, 0 ≤ rVec S t i := by
  intro i; simp only [rVec]; split_ifs <;> simp [ht]

lemma hitCoef_nonneg (hQ : ∀ i j, 0 ≤ Q i j) {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (S : Finset (Fin d)) (v : Fin d) (L : ℕ) : 0 ≤ hitCoef Q S t v L :=
  mulVec_nonneg' (pow_nonneg' (rMat_nonneg hQ S) L) (rVec_nonneg ht S) v

lemma hitPoly_nonneg (hQ : ∀ i j, 0 ≤ Q i j) {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (S : Finset (Fin d)) (v : Fin d) (K : ℕ) : NonnegCoeffs (hitPoly Q S t v K) := by
  intro m; rw [hitPoly_coeff]; split_ifs
  · exact hitCoef_nonneg hQ ht S v _
  · exact le_rfl

/-! ### The decomposition at a state `v` -/

section Decomp

variable (Q) {S : Finset (Fin d)} {v : Fin d}

/-- The projection `E = e_v e_vᵀ`. -/
noncomputable abbrev projV (v : Fin d) : Matrix (Fin d) (Fin d) ℝ := Matrix.single v v 1

lemma projV_mul_projV (v : Fin d) : projV v * projV v = projV v := by
  simp [projV, Matrix.single_mul_single_same]

lemma mul_projV_apply (v : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (M * projV v) i j = if j = v then M i v else 0 := by
  by_cases h : j = v
  · subst h; simp [projV]
  · rw [if_neg h]; exact Matrix.mul_single_apply_of_ne _ _ _ _ _ h _

lemma projV_mul_apply (v : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (projV v * M) i j = if i = v then M v j else 0 := by
  by_cases h : i = v
  · subst h; simp [projV]
  · rw [if_neg h]; exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _

lemma compl_mul_apply (v : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (M * (1 - projV v)) i j = if j = v then 0 else M i j := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_projV_apply]
  split_ifs with h
  · subst h; ring
  · ring

lemma single_mul_mulVec_apply (v : Fin d) (c : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) :
    ((Matrix.single v v c * B) *ᵥ y) v = c * (B *ᵥ y) v := by
  rw [← Matrix.mulVec_mulVec, Matrix.single_mulVec]; simp

lemma mulVec_apply' (M : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) (i : Fin d) :
    (M *ᵥ y) i = ∑ j, M i j * y j := rfl

lemma pow_succ_mulVec_apply (M : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (y : Fin d → ℝ) (i : Fin d) :
    (M ^ (n + 1) *ᵥ y) i = ∑ j, M i j * (M ^ n *ᵥ y) j := by
  rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl

lemma rMat_apply_of_mem {S : Finset (Fin d)} {i j : Fin d} (hi : i ∈ S) (hj : j ∈ S) :
    rMat S Q i j = Q i j := by simp [rMat, hi, hj]

/-- Rows of `Q_S (1 - E)` away from `v` are rows of `Q_{S'}`. -/
lemma rMat_mul_compl_apply (hv : v ∈ S) {w : Fin d} (hw : w ≠ v) (j : Fin d) :
    (rMat S Q * (1 - projV v)) w j = rMat (S.erase v) Q w j := by
  rw [compl_mul_apply]
  simp only [rMat, Matrix.of_apply, Finset.mem_erase]
  by_cases hj : j = v
  · subst hj; simp
  · simp [hj, hw]

lemma pow_rMat_compl_mulVec (hv : v ∈ S) (n : ℕ) (y : Fin d → ℝ) {w : Fin d} (hw : w ≠ v) :
    ((rMat S Q * (1 - projV v)) ^ n *ᵥ y) w = ((rMat (S.erase v) Q) ^ n *ᵥ y) w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ_mulVec_apply, pow_succ_mulVec_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rMat_mul_compl_apply Q hv hw]
    by_cases hj : j = v
    · subst hj; simp [rMat]
    · rw [ih hj]

lemma pow_rMat_mulVec_congr (S' : Finset (Fin d)) (n : ℕ) {y z : Fin d → ℝ} (h : ∀ w ∈ S', y w = z w)
    {w : Fin d} (hw : w ∈ S') : ((rMat S' Q) ^ n *ᵥ y) w = ((rMat S' Q) ^ n *ᵥ z) w := by
  induction n generalizing w with
  | zero => simpa using h w hw
  | succ n ih =>
    rw [pow_succ_mulVec_apply, pow_succ_mulVec_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S'
    · rw [ih hj]
    · simp [rMat, hj]

/-- The step sequence: `((Q_S (1-E))^{j+1} t_S)_v = Σ_{w ∈ S'} Q_vw hitCoef(S', t, w, j)`. -/
lemma rowV_pow_compl (hv : v ∈ S) (t : Fin d → ℝ) (j : ℕ) :
    ((rMat S Q * (1 - projV v)) ^ (j + 1) *ᵥ rVec S t) v =
      ∑ w ∈ S.erase v, Q v w * hitCoef Q (S.erase v) t w j := by
  rw [pow_succ_mulVec_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (S.erase v))]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hwv : w ≠ v := Finset.ne_of_mem_erase hw
    have hwS : w ∈ S := Finset.mem_of_mem_erase hw
    rw [compl_mul_apply, if_neg hwv, rMat_apply_of_mem Q hv hwS]
    rw [pow_rMat_compl_mulVec Q hv j _ hwv, hitCoef]
    congr 1
    exact pow_rMat_mulVec_congr Q (S.erase v) j (fun u hu => by
      simp [rVec, Finset.mem_of_mem_erase hu, hu]) hw
  · intro w _ hw
    rw [compl_mul_apply]
    by_cases hwv : w = v
    · subst hwv; simp
    · have : w ∉ S := fun h => hw (Finset.mem_erase.2 ⟨hwv, h⟩)
      simp [rMat, this, hwv]

/-- (D1) `hitCoef(S,t,v,k) = Σ_{m ≤ k} (Q_S^m)_vv hh(k-m)`. -/
lemma hitCoef_lastExit (hv : v ∈ S) (t : Fin d → ℝ) (k : ℕ) :
    hitCoef Q S t v k = ∑ m ∈ range (k + 1), ((rMat S Q) ^ m) v v *
      (if k - m = 0 then t v else ∑ w ∈ S.erase v, Q v w * hitCoef Q (S.erase v) t w (k - m - 1)) := by
  have hid := lastExit_identity (rMat S Q) (projV v) (projV_mul_projV v) k
  have hrow : hitCoef Q S t v k = ((projV v * (rMat S Q) ^ k) *ᵥ rVec S t) v := by
    rw [single_mul_mulVec_apply, one_mul]; rfl
  rw [hrow, hid, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hE : projV v * (rMat S Q) ^ m * projV v = Matrix.single v v (((rMat S Q) ^ m) v v) := by
    rw [Matrix.single_mul_mul_single]; simp
  rw [hE, single_mul_mulVec_apply]
  congr 1
  split_ifs with h0
  · rw [h0, pow_zero, Matrix.one_mulVec]; simp [rVec, hv]
  · obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
    rw [hj, rowV_pow_compl Q hv t j]
    simp

/-- The column `Q(·, v)` as an exit vector. -/
def colV (Q : Matrix (Fin d) (Fin d) ℝ) (v : Fin d) : Fin d → ℝ := fun w => Q w v

/-- (D2) `(Q_S^m)_vv = [m = 0] + Σ_{i<m} ff(i) (Q_S^{m-1-i})_vv`. -/
lemma pow_vv_firstReturn (hv : v ∈ S) (m : ℕ) :
    ((rMat S Q) ^ m) v v = (if m = 0 then 1 else 0) + ∑ i ∈ range m,
      (if i = 0 then Q v v else ∑ w ∈ S.erase v, Q v w * hitCoef Q (S.erase v) (colV Q v) w (i - 1)) *
        ((rMat S Q) ^ (m - 1 - i)) v v := by
  have hid := firstReturn_identity (rMat S Q) (projV v) m
  have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M v v) hid
  simp only [Matrix.add_apply, Matrix.sum_apply] at h1
  rw [h1]
  congr 1
  · split_ifs with h0
    · subst h0; simp
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [compl_mul_apply, if_pos rfl, mul_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ((rMat S Q * (1 - projV v)) ^ i * rMat S Q * projV v * (rMat S Q) ^ (m - 1 - i)) v v =
        ((rMat S Q * (1 - projV v)) ^ i * rMat S Q) v v * ((rMat S Q) ^ (m - 1 - i)) v v := by
      rw [Matrix.mul_apply, Finset.sum_eq_single v]
      · rw [mul_projV_apply, if_pos rfl]
      · intro b _ hb; rw [mul_projV_apply, if_neg hb, zero_mul]
      · simp
    rw [hsplit]
    congr 1
    have hcol : ((rMat S Q * (1 - projV v)) ^ i * rMat S Q) v v =
        ((rMat S Q * (1 - projV v)) ^ i *ᵥ rVec S (colV Q v)) v := by
      rw [Matrix.mul_apply, mulVec_apply']
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      by_cases hw : w ∈ S <;> simp [rMat, rVec, colV, hv, hw]
    rw [hcol]
    split_ifs with h0
    · subst h0; simp [rVec, colV, hv]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [rowV_pow_compl Q hv (colV Q v) j]
      simp

end Decomp

end LeanProofs
