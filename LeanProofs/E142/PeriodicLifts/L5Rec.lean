import LeanProofs.E142.PeriodicLifts.Periodic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# periodic-lifts, Lemma 5: the recurrence

The paper: "the expression extends to all nonnegative indices and satisfies the recurrence with polynomial
`(z-1)^{2D+1} ∏_{ξ ∈ 𝒰_r} (z-ξ)^{D+1}`". Over `ℝ` that polynomial is
`Φ = (X-1)^{2D+1} G`, `G = ∏_{q=2}^{r} Φ_q^{D+1}` (cyclotomic polynomials), of degree `K(D,r)`.

Here polynomials act on real sequences through the shift (`op f`). Proved:
* `op_geom_pow_kill`: `(1 + E + ⋯ + E^{p-1})^{n+1}` kills `P · v` for `P` of degree `≤ n` and `v` mean-zero
  `p`-periodic (the cross terms `P_j u_j`); the paper's Fourier expansion is replaced by this induction;
* `geom_pow_dvd_G`: `(1 + X + ⋯ + X^{p-1})^{D+1}` divides `G` for `p ≤ r`;
* `isCoprime_G`: `(X-1)^{2D+1}` and `G` are coprime (Bezout gives the projection on the polynomial part);
* `natDegree_Phi`: `deg Φ = K(D,r)`; `Phi_monic`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

/-- The shift on real sequences. -/
def shiftOp : Module.End ℝ (ℕ → ℝ) where
  toFun s := fun i => s (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftOp_pow_apply (m : ℕ) (s : ℕ → ℝ) (i : ℕ) : (shiftOp ^ m) s i = s (i + m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    show (shiftOp ^ m) s (i + 1) = _
    rw [ih]; ring_nf

/-- A real polynomial acting on sequences through the shift. -/
noncomputable def op (f : ℝ[X]) : Module.End ℝ (ℕ → ℝ) := aeval shiftOp f

theorem op_apply (f : ℝ[X]) (s : ℕ → ℝ) (i : ℕ) :
    op f s i = ∑ m ∈ range (f.natDegree + 1), f.coeff m * s (i + m) := by
  rw [op, aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  simp [shiftOp_pow_apply]

theorem op_mul (f g : ℝ[X]) (s : ℕ → ℝ) : op (f * g) s = op f (op g s) := by
  simp [op, map_mul, Module.End.mul_apply]

theorem op_comm (f g : ℝ[X]) (s : ℕ → ℝ) : op f (op g s) = op g (op f s) := by
  rw [← op_mul, mul_comm, op_mul]

theorem op_X_sub_one (s : ℕ → ℝ) : op (X - 1) s = fwdDiff 1 s := by
  funext i
  simp [op, shiftOp, fwdDiff]

theorem op_pow_X_sub_one (n : ℕ) (s : ℕ → ℝ) : op ((X - 1) ^ n) s = (fwdDiff 1)^[n] s := by
  induction n generalizing s with
  | zero => simp [op]
  | succ n ih => rw [pow_succ, op_mul, op_X_sub_one, ih, Function.iterate_succ_apply]

theorem op_geom_apply (p : ℕ) (s : ℕ → ℝ) (i : ℕ) :
    op (∑ l ∈ range p, X ^ l) s i = ∑ l ∈ range p, s (i + l) := by
  simp [op, map_sum, Finset.sum_apply, shiftOp_pow_apply]

theorem op_one (s : ℕ → ℝ) : op 1 s = s := by simp [op]

theorem op_const_of_dvd {f : ℝ[X]} (h : (X - 1 : ℝ[X]) ∣ f) (c : ℝ) : op f (fun _ => c) = 0 := by
  obtain ⟨g, rfl⟩ := h
  rw [mul_comm, op_mul, op_X_sub_one]
  have : fwdDiff 1 (fun _ : ℕ => c) = 0 := by funext i; simp [fwdDiff]
  rw [this, map_zero]

/-! ### Polynomial sequences -/

theorem fwdDiff_iter_zero_fun (t : ℕ) : (fwdDiff 1)^[t] (0 : ℕ → ℝ) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, show fwdDiff 1 (0 : ℕ → ℝ) = 0 by funext; simp [fwdDiff], ih]

/-- `P` is a polynomial sequence of degree `≤ n` on all of `ℕ`. -/
def PolySeq (n : ℕ) (P : ℕ → ℝ) : Prop := ∀ i, (fwdDiff 1)^[n + 1] P i = 0

theorem PolySeq.newton {n : ℕ} {P : ℕ → ℝ} (hP : PolySeq n P) (i l : ℕ) :
    P (i + l) = ∑ m ∈ range (n + 1), (l.choose m : ℝ) * (fwdDiff 1)^[m] P i := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) P l i
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul] at h
  rw [h]
  have hz : ∀ m, n + 1 ≤ m → (fwdDiff 1)^[m] P i = 0 := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, Function.iterate_add_apply]
    have : (fwdDiff 1)^[n + 1] P = 0 := funext hP
    rw [this, fwdDiff_iter_zero_fun]; rfl
  have e1 : ∑ m ∈ range (l + 1), (l.choose m : ℝ) * (fwdDiff 1)^[m] P i =
      ∑ m ∈ range (l + n + 2), (l.choose m : ℝ) * (fwdDiff 1)^[m] P i := by
    refine Finset.sum_subset (range_subset_range.2 (by omega)) fun m hm hm' => ?_
    have : l < m := by simpa using hm'
    rw [Nat.choose_eq_zero_of_lt this]; simp
  have e2 : ∑ m ∈ range (n + 1), (l.choose m : ℝ) * (fwdDiff 1)^[m] P i =
      ∑ m ∈ range (l + n + 2), (l.choose m : ℝ) * (fwdDiff 1)^[m] P i := by
    refine Finset.sum_subset (range_subset_range.2 (by omega)) fun m hm hm' => ?_
    have : n + 1 ≤ m := by simpa using hm'
    rw [hz m this, mul_zero]
  rw [e1, e2]

theorem PolySeq.fwdDiff_iter {n : ℕ} {P : ℕ → ℝ} (hP : PolySeq (n + 1) P) {m : ℕ} (hm : 1 ≤ m) :
    PolySeq n ((fwdDiff 1)^[m] P) := by
  intro i
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [← Function.iterate_add_apply]
  have h : ∀ j, (fwdDiff 1)^[n + 2] P j = 0 := hP
  have : (fwdDiff 1)^[n + 1 + (1 + t)] P = (fwdDiff 1)^[t] ((fwdDiff 1)^[n + 2] P) := by
    rw [← Function.iterate_add_apply]; congr 1; ring
  rw [this, show (fwdDiff 1)^[n + 2] P = 0 from funext h, fwdDiff_iter_zero_fun]; rfl

/-! ### The geometric operator kills polynomial times periodic -/

theorem op_geom_kill_periodic {p : ℕ} {v : ℕ → ℝ} (hper : Periodic p v) (h0 : ∑ i ∈ range p, v i = 0) :
    op (∑ l ∈ range p, X ^ l) v = 0 := by
  funext i
  rw [op_geom_apply, hper.sum_shift, h0]; rfl

theorem op_geom_pow_kill {p : ℕ} :
    ∀ (n : ℕ) (P v : ℕ → ℝ), Periodic p v → ∑ i ∈ range p, v i = 0 → PolySeq n P →
      op ((∑ l ∈ range p, X ^ l) ^ (n + 1)) (fun i => P i * v i) = 0
  | 0, P, v, hper, h0, hP => by
    have hc : ∀ i, P i = P 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have := hP i
        simp only [zero_add, Function.iterate_one, fwdDiff, nsmul_eq_mul, Nat.cast_one, one_mul] at this
        linarith
    have : (fun i => P i * v i) = P 0 • v := by funext i; simp [hc i]
    rw [pow_one, this, map_smul, op_geom_kill_periodic hper h0, smul_zero]
  | n + 1, P, v, hper, h0, hP => by
    rw [pow_succ, op_mul]
    -- one application of the geometric operator lowers the degree
    set w : ℕ → ℕ → ℝ := fun m i => ∑ l ∈ range p, (l.choose m : ℝ) * v (i + l) with hw
    have hstep : op (∑ l ∈ range p, X ^ l) (fun i => P i * v i) =
        ∑ m ∈ range (n + 1), fun i => (fwdDiff 1)^[m + 1] P i * w (m + 1) i := by
      funext i
      rw [op_geom_apply, Finset.sum_apply]
      have e : ∀ l, P (i + l) * v (i + l) =
          ∑ m ∈ range (n + 2), (fwdDiff 1)^[m] P i * ((l.choose m : ℝ) * v (i + l)) := by
        intro l
        rw [hP.newton i l, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      simp only [e]
      rw [Finset.sum_comm, Finset.sum_range_succ']
      simp only [← Finset.mul_sum, hw]
      have h0' : ∑ l ∈ range p, ((l.choose 0 : ℕ) : ℝ) * v (i + l) = 0 := by
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]; rw [hper.sum_shift, h0]
      rw [h0', mul_zero, add_zero]
    rw [hstep, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    refine op_geom_pow_kill n _ (w (m + 1)) ?_ ?_ (hP.fwdDiff_iter (by omega))
    · intro i
      simp only [hw]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show i + p + l = i + l + p by ring, hper]
    · simp only [hw]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum]
      have : ∑ i ∈ range p, v (i + l) = 0 := by
        rw [← h0, ← hper.sum_shift l]
        exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
      rw [this, mul_zero]

/-! ### The polynomials `G` and `Φ` -/

/-- `G = ∏_{q=2}^{r} Φ_q^{D+1}`. -/
noncomputable def Gpoly (D r : ℕ) : ℝ[X] := ∏ q ∈ Icc 2 r, cyclotomic q ℝ ^ (D + 1)

/-- `Φ = (X-1)^{2D+1} G`. -/
noncomputable def Phi (D r : ℕ) : ℝ[X] := (X - 1) ^ (2 * D + 1) * Gpoly D r

theorem geom_pow_dvd_G {D r p : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) :
    (∑ l ∈ range p, (X : ℝ[X]) ^ l) ^ (D + 1) ∣ Gpoly D r := by
  rw [← prod_cyclotomic_eq_geom_sum (by omega) ℝ, ← Finset.prod_pow, Gpoly]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun q hq => ?_
  rw [mem_erase, Nat.mem_divisors] at hq
  have hqp := Nat.le_of_dvd (by omega) hq.2.1
  have hq0 : q ≠ 0 := fun h => by rw [h] at hq; simp at hq
  rw [mem_Icc]; omega

theorem geom_dvd_G {D r p : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) :
    (∑ l ∈ range p, (X : ℝ[X]) ^ l) ∣ Gpoly D r :=
  (dvd_pow_self _ (by omega)).trans (geom_pow_dvd_G hp hpr)

theorem isCoprime_G (D r : ℕ) : IsCoprime ((X - 1 : ℝ[X]) ^ (2 * D + 1)) (Gpoly D r) := by
  refine IsCoprime.pow_left (IsCoprime.prod_right fun q hq => IsCoprime.pow_right ?_)
  have hq : 1 ≠ q := by rw [mem_Icc] at hq; omega
  have h := (cyclotomic.isCoprime_rat hq).map (Polynomial.mapRingHom (algebraMap ℚ ℝ))
  simpa [map_cyclotomic] using h

theorem Gpoly_monic (D r : ℕ) : (Gpoly D r).Monic :=
  monic_prod_of_monic _ _ fun q _ => (cyclotomic.monic q ℝ).pow _

theorem XsubOne_pow_monic (n : ℕ) : ((X - 1 : ℝ[X]) ^ n).Monic := by
  simpa using (monic_X_sub_C (1 : ℝ)).pow n

theorem Phi_monic (D r : ℕ) : (Phi D r).Monic := (XsubOne_pow_monic _).mul (Gpoly_monic D r)

theorem natDegree_G (D r : ℕ) : (Gpoly D r).natDegree = ∑ q ∈ Icc 2 r, (D + 1) * q.totient := by
  rw [Gpoly, natDegree_prod_of_monic _ _ fun q _ => (cyclotomic.monic q ℝ).pow _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(cyclotomic.monic q ℝ).natDegree_pow, natDegree_cyclotomic, mul_comm]

theorem natDegree_Phi {D r : ℕ} (hr : 1 ≤ r) : (Phi D r).natDegree = KDr D r := by
  have h1 : ((X - 1 : ℝ[X]) ^ (2 * D + 1)).natDegree = 2 * D + 1 := by
    rw [natDegree_pow, show (X - 1 : ℝ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
  rw [Phi, (XsubOne_pow_monic _).natDegree_mul (Gpoly_monic D r), natDegree_G, h1, KDr, Ar, ← Finset.mul_sum]
  have : Icc 1 r = insert 1 (Icc 2 r) := by
    ext q; simp only [mem_Icc, mem_insert]; omega
  rw [this, sum_insert (by simp)]
  simp

end LeanProofs.E142.PeriodicLifts
