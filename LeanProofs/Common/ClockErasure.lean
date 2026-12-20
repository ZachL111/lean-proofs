import LeanProofs.Common.ClockErasureAlg
import LeanProofs.Common.ClockLemma2


namespace LeanProofs

open Polynomial Finset Matrix

/-- One site of a compound law: an unnormalized length law `F` and the geometric ratio `q`. -/
structure Site where
  F : Polynomial ℝ
  q : ℝ

/-- The hypotheses of Lemma 2 for a site. -/
def Site.Ok (σ : Site) : Prop :=
  NonnegCoeffs σ.F ∧ σ.F.coeff 0 = 0 ∧ σ.F.eval 1 ≤ σ.q ∧ σ.q < 1

/-- `Σ_{k ≤ K} F^k`. -/
noncomputable def geomSum (K : ℕ) (F : Polynomial ℝ) : Polynomial ℝ := ∑ k ∈ range (K + 1), F ^ k

/-- The compound law `X^{|l|} ∏_{σ ∈ l} (1 - q_σ) Σ_{k ≤ K} F_σ^k`. -/
noncomputable def compound (K : ℕ) : List Site → Polynomial ℝ
  | [] => 1
  | σ :: l => X * (C (1 - σ.q) * geomSum K σ.F) * compound K l

lemma compound_eq (K : ℕ) (l : List Site) :
    compound K l = X ^ l.length * (l.map fun σ => C (1 - σ.q) * geomSum K σ.F).prod := by
  induction l with
  | nil => simp [compound]
  | cons σ l ih => rw [compound, ih, List.length_cons, List.map_cons, List.prod_cons, pow_succ]; ring

/-- Lemma 2 for a compound law given as a list of sites. -/
lemma compound_coeff_le_list (K : ℕ) (l : List Site) (hl : l ≠ []) (hok : ∀ σ ∈ l, σ.Ok) (L : ℕ)
    (hL : l.length < L) (hLK : L ≤ K + l.length) : (compound K l).coeff L ≤ clockBd l.length := by
  rw [compound_eq, coeff_X_pow_mul', if_pos hL.le]
  have hs : 1 ≤ l.length := List.length_pos_iff.2 hl
  have h := compound_coeff_le hs (fun i => (l[i.1]).F) (fun i => (l[i.1]).q)
    (fun i => (hok _ (List.getElem_mem _)).1) (fun i => (hok _ (List.getElem_mem _)).2.1)
    (fun i => (hok _ (List.getElem_mem _)).2.2.1) (fun i => (hok _ (List.getElem_mem _)).2.2.2)
    (L - l.length) K (by omega) (by omega)
  rw [Fin.prod_univ_fun_getElem l (fun σ => C (1 - σ.q) * ∑ k ∈ range (K + 1), σ.F ^ k)] at h
  simpa [geomSum] using h

/-- `φ` agrees up to `X^K` with a mixture of compound laws with at most `n` sites and total weight
at most `β`. -/
inductive IsMix (K n : ℕ) : Polynomial ℝ → ℝ → Prop
  | zero : IsMix K n 0 0
  | add {φ ψ : Polynomial ℝ} {β γ : ℝ} : IsMix K n φ β → IsMix K n ψ γ → IsMix K n (φ + ψ) (β + γ)
  | atom (c : ℝ) (l : List Site) : 0 ≤ c → l ≠ [] → l.length ≤ n → (∀ σ ∈ l, σ.Ok) →
      IsMix K n (C c * compound K l) c
  | mono {φ : Polynomial ℝ} {β β' : ℝ} : IsMix K n φ β → β ≤ β' → IsMix K n φ β'
  | congr {φ ψ : Polynomial ℝ} {β : ℝ} : IsMix K n φ β → EqTo K φ ψ → IsMix K n ψ β

namespace IsMix

variable {K n : ℕ}

lemma nonneg {φ : Polynomial ℝ} {β : ℝ} (h : IsMix K n φ β) : 0 ≤ β := by
  induction h with
  | zero => exact le_rfl
  | add _ _ ih1 ih2 => exact add_nonneg ih1 ih2
  | atom c l hc _ _ _ => exact hc
  | mono _ hle ih => exact ih.trans hle
  | congr _ _ ih => exact ih

lemma coeff_le {φ : Polynomial ℝ} {β : ℝ} (h : IsMix K n φ β) :
    ∀ L, n < L → L ≤ K → φ.coeff L ≤ clockBd n * β := by
  induction h with
  | zero => intro L _ _; simp
  | add _ _ ih1 ih2 =>
    intro L h1 h2; rw [coeff_add, mul_add]; exact add_le_add (ih1 L h1 h2) (ih2 L h1 h2)
  | atom c l hc hl hn hok =>
    intro L h1 h2
    rw [coeff_C_mul, mul_comm (clockBd n)]
    refine mul_le_mul_of_nonneg_left ?_ hc
    exact (compound_coeff_le_list K l hl hok L (by omega) (by omega)).trans (clockBd_mono hn)
  | mono h' hle ih =>
    intro L h1 h2
    exact (ih L h1 h2).trans (mul_le_mul_of_nonneg_left hle (clockBd_nonneg n))
  | congr _ heq ih =>
    intro L h1 h2; rw [← heq L h2]; exact ih L h1 h2

lemma lift {φ : Polynomial ℝ} {β : ℝ} (h : IsMix K n φ β) {n' : ℕ} (hn : n ≤ n') : IsMix K n' φ β := by
  induction h with
  | zero => exact zero
  | add _ _ ih1 ih2 => exact add ih1 ih2
  | atom c l hc hl hl' hok => exact atom c l hc hl (hl'.trans hn) hok
  | mono _ hle ih => exact mono ih hle
  | congr _ heq ih => exact congr ih heq

lemma smul {φ : Polynomial ℝ} {β : ℝ} (h : IsMix K n φ β) {a : ℝ} (ha : 0 ≤ a) :
    IsMix K n (C a * φ) (a * β) := by
  induction h with
  | zero => simpa using zero
  | add _ _ ih1 ih2 => rw [mul_add, mul_add]; exact add ih1 ih2
  | atom c l hc hl hl' hok =>
    rw [← mul_assoc, ← C_mul]; exact atom (a * c) l (mul_nonneg ha hc) hl hl' hok
  | mono _ hle ih => exact mono ih (mul_le_mul_of_nonneg_left hle ha)
  | congr _ heq ih => exact congr ih ((EqTo.refl' _).mul' heq)

lemma prepend {φ : Polynomial ℝ} {β : ℝ} (h : IsMix K n φ β) (σ : Site) (hσ : σ.Ok) :
    IsMix K (n + 1) (X * geomSum K σ.F * φ) (β / (1 - σ.q)) := by
  have hq : 0 < 1 - σ.q := sub_pos.2 hσ.2.2.2
  induction h with
  | zero => simpa using zero
  | add _ _ ih1 ih2 => rw [mul_add, add_div]; exact add ih1 ih2
  | atom c l hc hl hl' hok =>
    have heq : X * geomSum K σ.F * (C c * compound K l) = C (c / (1 - σ.q)) * compound K (σ :: l) := by
      rw [compound]
      have : C (c / (1 - σ.q)) * C (1 - σ.q) = C c := by rw [← C_mul, div_mul_cancel₀ _ hq.ne']
      calc X * geomSum K σ.F * (C c * compound K l)
          = (C (c / (1 - σ.q)) * C (1 - σ.q)) * X * geomSum K σ.F * compound K l := by rw [this]; ring
        _ = _ := by ring
    rw [heq]
    exact atom _ (σ :: l) (div_nonneg hc hq.le) (List.cons_ne_nil _ _) (by simpa using hl')
      (by intro τ hτ; rcases List.mem_cons.1 hτ with rfl | hτ; exacts [hσ, hok τ hτ])
  | mono _ hle ih => exact mono ih (div_le_div_of_nonneg_right hle hq.le)
  | congr _ heq ih => exact congr ih ((EqTo.refl' _).mul' heq)

lemma sum {ι : Type*} (s : Finset ι) {φ : ι → Polynomial ℝ} {β : ι → ℝ}
    (h : ∀ i ∈ s, IsMix K n (φ i) (β i)) : IsMix K n (∑ i ∈ s, φ i) (∑ i ∈ s, β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end IsMix

variable {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

/-- The truncated hitting mass of a compatible exit vector is at most one. -/
lemma hitMass_le_one (hQ : ∀ i j, 0 ≤ Q i j) (S : Finset (Fin d)) {τ : Fin d → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hc : ∀ i ∈ S, ∑ j ∈ S, Q i j + τ i ≤ 1) (v : Fin d) (K : ℕ) :
    (hitPoly Q S τ v K).eval 1 ≤ 1 := by
  set M := rMat S Q
  set u : Fin d → ℝ := rVec S (fun _ => 1)
  have hM : ∀ i j, 0 ≤ M i j := rMat_nonneg hQ S
  have hle : ∀ i, rVec S τ i ≤ (u - M *ᵥ u) i := by
    intro i
    simp only [u, rVec, Pi.sub_apply, M, Matrix.mulVec, dotProduct, rMat, Matrix.of_apply]
    by_cases hi : i ∈ S
    · simp only [hi, if_true, true_and]
      have : ∑ x, (if x ∈ S then Q i x else 0) * (if x ∈ S then (1 : ℝ) else 0) = ∑ j ∈ S, Q i j := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [Finset.sum_eq_zero (s := filter (fun x => x ∉ S) univ) (fun x hx => by
          simp [(Finset.mem_filter.1 hx).2])]
        simp only [add_zero]
        exact Finset.sum_congr rfl fun j hj => by simp [hj]
      rw [this]; linarith [hc i hi]
    · simp [hi]
  have htel : ∀ N, ∑ L ∈ range N, (M ^ L *ᵥ (u - M *ᵥ u)) = u - M ^ N *ᵥ u := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ]
      abel
  rw [hitPoly_eval_one]
  calc ∑ L ∈ range K, hitCoef Q S τ v L ≤ ∑ L ∈ range K, (M ^ L *ᵥ (u - M *ᵥ u)) v := by
        refine Finset.sum_le_sum fun L _ => ?_
        simp only [hitCoef, Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hle j) (pow_nonneg' hM L v j)
    _ = (u - M ^ K *ᵥ u) v := by rw [← htel K, Finset.sum_apply]
    _ ≤ 1 := by
        simp only [Pi.sub_apply]
        have h1 : u v ≤ 1 := by simp only [u, rVec]; split_ifs <;> norm_num
        have h2 : 0 ≤ (M ^ K *ᵥ u) v :=
          mulVec_nonneg' (pow_nonneg' hM K) (rVec_nonneg (fun _ => zero_le_one) S) v
        linarith

end LeanProofs

namespace LeanProofs

open Polynomial Finset Matrix

variable {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

/-- The polynomial `R_v = Σ_{m ≤ K} (Q_S^m)_vv X^m`. -/
noncomputable def retPoly (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (v : Fin d) (K : ℕ) :
    Polynomial ℝ := ∑ m ∈ range (K + 1), C (((rMat S Q) ^ m) v v) * X ^ m

/-- The first-return polynomial `F_v = Q_vv X + Σ_{w ∈ S'} Q_vw X hitPoly(S', Q(·,v), w)`. -/
noncomputable def firstRet (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (v : Fin d) (K : ℕ) :
    Polynomial ℝ :=
  C (Q v v) * X + ∑ w ∈ S.erase v, C (Q v w) * X * hitPoly Q (S.erase v) (colV Q v) w K

/-- The step polynomial `t_v X + Σ_{w ∈ S'} Q_vw X hitPoly(S', t, w)`. -/
noncomputable def stepPoly (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) (t : Fin d → ℝ) (v : Fin d)
    (K : ℕ) : Polynomial ℝ :=
  C (t v) * X + ∑ w ∈ S.erase v, C (Q v w) * X * hitPoly Q (S.erase v) t w K

lemma retPoly_coeff (S : Finset (Fin d)) (v : Fin d) (K m : ℕ) (hm : m ≤ K) :
    (retPoly Q S v K).coeff m = ((rMat S Q) ^ m) v v := by
  simp only [retPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- Coefficients of `C a * X + Σ_w C (b w) * X * hitPoly(S', τ, w)`. -/
lemma stepLike_coeff (S' : Finset (Fin d)) (τ : Fin d → ℝ) (a : ℝ) (b : Fin d → ℝ) (K j : ℕ) (hj : j ≤ K) :
    (C a * X + ∑ w ∈ S', C (b w) * X * hitPoly Q S' τ w K).coeff (j + 1) =
      if j = 0 then a else ∑ w ∈ S', b w * hitCoef Q S' τ w (j - 1) := by
  rw [coeff_add, finsetSum_coeff, coeff_C_mul_X]
  simp only [mul_assoc, coeff_C_mul, coeff_X_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [hitPoly_coeff_zero]
  · rw [if_neg (by omega), if_neg (by omega), zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hitPoly_coeff, if_pos (by omega)]

lemma stepLike_coeff_zero (S' : Finset (Fin d)) (τ : Fin d → ℝ) (a : ℝ) (b : Fin d → ℝ) (K : ℕ) :
    (C a * X + ∑ w ∈ S', C (b w) * X * hitPoly Q S' τ w K).coeff 0 = 0 := by
  rw [coeff_add, finsetSum_coeff]
  simp [mul_assoc, coeff_C_mul]

/-- (E1) `R_v ≡ 1 + F_v R_v`. -/
lemma eqTo_retPoly {S : Finset (Fin d)} {v : Fin d} (hv : v ∈ S) (K : ℕ) :
    EqTo K (retPoly Q S v K) (1 + firstRet Q S v K * retPoly Q S v K) := by
  intro m hm
  rw [retPoly_coeff S v K m hm, coeff_add, coeff_one, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (firstRet Q S v K).coeff i *
      (retPoly Q S v K).coeff j), Finset.sum_range_succ', pow_vv_firstReturn Q hv m]
  simp only [firstRet]
  rw [stepLike_coeff_zero, zero_mul, add_zero]
  have hs : ∑ i ∈ range m, (if i = 0 then Q v v else ∑ w ∈ S.erase v, Q v w *
      hitCoef Q (S.erase v) (colV Q v) w (i - 1)) * ((rMat S Q) ^ (m - 1 - i)) v v =
      ∑ k ∈ range m, (C (Q v v) * X + ∑ w ∈ S.erase v, C (Q v w) * X *
        hitPoly Q (S.erase v) (colV Q v) w K).coeff (k + 1) * (retPoly Q S v K).coeff (m - (k + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [stepLike_coeff _ _ _ _ K i (by omega), retPoly_coeff S v K _ (by omega),
      show m - (i + 1) = m - 1 - i by omega]
  rw [hs]

/-- (E2) `hitPoly(S, t, v) ≡ R_v · stepPoly(t)`. -/
lemma eqTo_hitPoly_decomp {S : Finset (Fin d)} {v : Fin d} (hv : v ∈ S) (t : Fin d → ℝ) (K : ℕ) :
    EqTo K (hitPoly Q S t v K) (retPoly Q S v K * stepPoly Q S t v K) := by
  intro m hm
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (retPoly Q S v K).coeff i *
      (stepPoly Q S t v K).coeff j)]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [hitPoly_coeff_zero, stepPoly]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hitPoly_coeff_succ Q S t v K k (by omega), hitCoef_lastExit Q hv t k, Nat.succ_eq_add_one,
    Finset.sum_range_succ _ (k + 1)]
  simp only [stepPoly]
  rw [Nat.sub_self, stepLike_coeff_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [retPoly_coeff S v K i (by omega), show k + 1 - i = (k - i) + 1 by omega,
    stepLike_coeff _ _ _ _ K (k - i) (by omega)]

lemma firstRet_nonneg (hQ : ∀ i j, 0 ≤ Q i j) (S : Finset (Fin d)) (v : Fin d) (K : ℕ) :
    NonnegCoeffs (firstRet Q S v K) :=
  ((NonnegCoeffs.C' (hQ v v)).mul NonnegCoeffs.X').add (NonnegCoeffs.sum _ fun w _ =>
    ((NonnegCoeffs.C' (hQ v w)).mul NonnegCoeffs.X').mul (hitPoly_nonneg hQ (fun i => hQ i v) _ w K))

lemma stepPoly_nonneg (hQ : ∀ i j, 0 ≤ Q i j) (S : Finset (Fin d)) {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (v : Fin d) (K : ℕ) : NonnegCoeffs (stepPoly Q S t v K) :=
  ((NonnegCoeffs.C' (ht v)).mul NonnegCoeffs.X').add (NonnegCoeffs.sum _ fun w _ =>
    ((NonnegCoeffs.C' (hQ v w)).mul NonnegCoeffs.X').mul (hitPoly_nonneg hQ ht _ w K))

lemma eval_one_stepLike (S' : Finset (Fin d)) (τ : Fin d → ℝ) (a : ℝ) (b : Fin d → ℝ) (K : ℕ) :
    (C a * X + ∑ w ∈ S', C (b w) * X * hitPoly Q S' τ w K).eval 1 =
      a + ∑ w ∈ S', b w * (hitPoly Q S' τ w K).eval 1 := by
  simp [eval_finsetSum]

/-- The truncated hitting mass is at most `(Σ_k q^k) · stepPoly(1)`. -/
lemma hitMass_le_geom (hQ : ∀ i j, 0 ≤ Q i j) {S : Finset (Fin d)} {v : Fin d} (hv : v ∈ S)
    {τ : Fin d → ℝ} (hτ : ∀ i, 0 ≤ τ i) (K : ℕ) :
    (hitPoly Q S τ v K).eval 1 ≤
      (geomSum K (firstRet Q S v K)).eval 1 * (stepPoly Q S τ v K).eval 1 := by
  have hF0 : (firstRet Q S v K).coeff 0 = 0 := by simp only [firstRet]; exact stepLike_coeff_zero _ _ _ _ K
  have hgeo : EqTo K (retPoly Q S v K) (geomSum K (firstRet Q S v K)) :=
    eqTo_geom hF0 (eqTo_retPoly hv K)
  have h := (eqTo_hitPoly_decomp (Q := Q) hv τ K).trans' (hgeo.mul' (EqTo.refl' (stepPoly Q S τ v K)))
  have hnn : NonnegCoeffs (geomSum K (firstRet Q S v K) * stepPoly Q S τ v K) :=
    (NonnegCoeffs.sum _ fun k _ => (firstRet_nonneg hQ S v K).pow k).mul (stepPoly_nonneg hQ S hτ v K)
  rw [hitPoly_eval_one_eq_sum_coeff, ← eval_mul]
  exact sum_coeff_le_of_eqTo h hnn

end LeanProofs

namespace LeanProofs

open Polynomial Finset Matrix

variable {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}

lemma sum_erase_add_self' (S : Finset (Fin d)) {v : Fin d} (hv : v ∈ S) (f : Fin d → ℝ) :
    ∑ j ∈ S, f j = f v + ∑ j ∈ S.erase v, f j := (Finset.add_sum_erase S f hv).symm

/-- **The induction on the set of allowed states.** For every compatible exit vector `t` and `v ∈ S`, the
hitting polynomial is a mixture of compound laws with at most `|S|` sites, with weight `β` such that the
truncated hitting mass is at most `β` and `β` plus the hitting mass of any further compatible exit vector is
at most one. -/
theorem hit_inv (hQ : ∀ i j, 0 ≤ Q i j) (K : ℕ) (S : Finset (Fin d)) :
    ∀ t : Fin d → ℝ, (∀ i, 0 ≤ t i) → (∀ i ∈ S, ∑ j ∈ S, Q i j + t i ≤ 1) →
    ∀ v ∈ S, ∃ β, IsMix K S.card (hitPoly Q S t v K) β ∧ (hitPoly Q S t v K).eval 1 ≤ β ∧
      ∀ t' : Fin d → ℝ, (∀ i, 0 ≤ t' i) → (∀ i ∈ S, ∑ j ∈ S, Q i j + t i + t' i ≤ 1) →
        β + (hitPoly Q S t' v K).eval 1 ≤ 1 := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro t ht hc v hv
  set S' := S.erase v with hS'
  have hsub : S' ⊂ S := Finset.erase_ssubset hv
  have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one hv
  have hcol : ∀ i, 0 ≤ colV Q v i := fun i => hQ i v
  -- row sums over `S` split at `v`
  have hsplit : ∀ i, ∑ j ∈ S, Q i j = Q i v + ∑ j ∈ S', Q i j := fun i => sum_erase_add_self' S hv _
  have hcS' : ∀ i ∈ S', ∑ j ∈ S', Q i j + t i ≤ 1 := by
    intro i hi
    have := hc i (Finset.mem_of_mem_erase hi); rw [hsplit i] at this; linarith [hQ i v]
  have IH := ih S' hsub
  have hw : ∀ w ∈ S', ∃ β, IsMix K S'.card (hitPoly Q S' t w K) β ∧ (hitPoly Q S' t w K).eval 1 ≤ β ∧
      ∀ t' : Fin d → ℝ, (∀ i, 0 ≤ t' i) → (∀ i ∈ S', ∑ j ∈ S', Q i j + t i + t' i ≤ 1) →
        β + (hitPoly Q S' t' w K).eval 1 ≤ 1 := fun w hw => IH t ht hcS' w hw
  choose! β hβmix hβmass hβbud using hw
  -- the first-return polynomial and its mass
  set F := firstRet Q S v K with hFdef
  set M : Fin d → ℝ := fun w => (hitPoly Q S' (colV Q v) w K).eval 1 with hMdef
  set q := F.eval 1 with hqdef
  have hq : q = Q v v + ∑ w ∈ S', Q v w * M w := by
    simp only [hqdef, hFdef, firstRet]; rw [eval_one_stepLike]
  have hFnn : NonnegCoeffs F := firstRet_nonneg hQ S v K
  have hF0 : F.coeff 0 = 0 := by simp only [hFdef, firstRet]; exact stepLike_coeff_zero _ _ _ _ K
  have hM0 : ∀ w, 0 ≤ M w := fun w => eval_one_nonneg (hitPoly_nonneg hQ hcol _ w K)
  have hβM : ∀ w ∈ S', β w + M w ≤ 1 := by
    intro w hwS
    refine hβbud w hwS (colV Q v) hcol fun i hi => ?_
    have := hc i (Finset.mem_of_mem_erase hi); rw [hsplit i] at this; simp only [colV]; linarith
  have hrow : Q v v + ∑ w ∈ S', Q v w + t v ≤ 1 := by
    have := hc v hv; rw [hsplit v] at this; exact this
  have hβ0 : ∀ w ∈ S', 0 ≤ β w := fun w hwS => (hβmix w hwS).nonneg
  have hgeo : EqTo K (retPoly Q S v K) (geomSum K F) := eqTo_geom hF0 (eqTo_retPoly hv K)
  have hdec : ∀ τ : Fin d → ℝ, EqTo K (hitPoly Q S τ v K) (geomSum K F * stepPoly Q S τ v K) :=
    fun τ => (eqTo_hitPoly_decomp (Q := Q) hv τ K).trans' (hgeo.mul' (EqTo.refl' _))
  have hstep1 : ∀ τ : Fin d → ℝ, (stepPoly Q S τ v K).eval 1 =
      τ v + ∑ w ∈ S', Q v w * (hitPoly Q S' τ w K).eval 1 := fun τ => by
    simp only [stepPoly]; rw [eval_one_stepLike]
  by_cases hq1 : q < 1
  · -- the main case
    have h1q : 0 < 1 - q := sub_pos.2 hq1
    have hgeom1 : (geomSum K F).eval 1 ≤ 1 / (1 - q) := by
      simp only [geomSum, eval_finsetSum, eval_pow]
      rw [← hqdef]
      have hq0 : 0 ≤ q := eval_one_nonneg hFnn
      rw [geom_sum_eq hq1.ne]
      have hre : (q ^ (K + 1) - 1) / (q - 1) = (1 - q ^ (K + 1)) / (1 - q) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      rw [hre]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (K + 1)]) h1q.le
    have hmass : ∀ τ : Fin d → ℝ, (∀ i, 0 ≤ τ i) → (hitPoly Q S τ v K).eval 1 ≤
        (τ v + ∑ w ∈ S', Q v w * (hitPoly Q S' τ w K).eval 1) / (1 - q) := by
      intro τ hτ
      have h := hitMass_le_geom hQ hv hτ K
      rw [hstep1] at h
      have hnn : 0 ≤ τ v + ∑ w ∈ S', Q v w * (hitPoly Q S' τ w K).eval 1 :=
        add_nonneg (hτ v) (Finset.sum_nonneg fun w _ =>
          mul_nonneg (hQ v w) (eval_one_nonneg (hitPoly_nonneg hQ hτ _ w K)))
      calc _ ≤ _ := h
        _ ≤ 1 / (1 - q) * (τ v + ∑ w ∈ S', Q v w * (hitPoly Q S' τ w K).eval 1) :=
            mul_le_mul_of_nonneg_right hgeom1 hnn
        _ = _ := by ring
    set σ : Site := ⟨F, q⟩ with hσ
    have hσok : σ.Ok := ⟨hFnn, hF0, le_rfl, hq1⟩
    refine ⟨(t v + ∑ w ∈ S', Q v w * β w) / (1 - q), ?_, ?_, ?_⟩
    · -- the mixture
      have hatom : IsMix K S.card (C (t v / (1 - q)) * compound K [σ]) (t v / (1 - q)) :=
        IsMix.atom _ [σ] (div_nonneg (ht v) h1q.le) (List.cons_ne_nil _ _)
          (by simp; exact ⟨v, hv⟩) (by simpa using hσok)
      have hterms : IsMix K S.card (∑ w ∈ S', C (Q v w) * (X * geomSum K F * hitPoly Q S' t w K))
          (∑ w ∈ S', Q v w * (β w / (1 - q))) := by
        refine IsMix.sum _ fun w hwS => ?_
        have := ((hβmix w hwS).prepend σ hσok).smul (hQ v w)
        rw [hcard] at this
        exact this
      have htot := hatom.add hterms
      have heq : EqTo K (C (t v / (1 - q)) * compound K [σ] +
          ∑ w ∈ S', C (Q v w) * (X * geomSum K F * hitPoly Q S' t w K)) (hitPoly Q S t v K) := by
        refine EqTo.symm' ((hdec t).trans' ?_)
        have : geomSum K F * stepPoly Q S t v K = C (t v / (1 - q)) * compound K [σ] +
            ∑ w ∈ S', C (Q v w) * (X * geomSum K F * hitPoly Q S' t w K) := by
          simp only [stepPoly, compound, mul_one, hσ]
          rw [mul_add, Finset.mul_sum]
          congr 1
          · have : C (t v / (1 - q)) * C (1 - q) = C (t v) := by
              rw [← C_mul, div_mul_cancel₀ _ h1q.ne']
            calc geomSum K F * (C (t v) * X) = (C (t v / (1 - q)) * C (1 - q)) * X * geomSum K F := by
                  rw [this]; ring
              _ = _ := by ring
          · exact Finset.sum_congr rfl fun w _ => by ring
        rw [this]; exact EqTo.refl' _
      refine (htot.congr heq).mono (le_of_eq ?_)
      rw [add_div, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun w _ => by ring
    · -- mass ≤ β
      refine (hmass t ht).trans (div_le_div_of_nonneg_right ?_ h1q.le)
      exact add_le_add_right (Finset.sum_le_sum fun w hwS =>
        mul_le_mul_of_nonneg_left (hβmass w hwS) (hQ v w)) _
    · -- the budget
      intro t' ht' hc'
      have hmt' := hmass t' ht'
      have hrow' : Q v v + ∑ w ∈ S', Q v w + t v + t' v ≤ 1 := by
        have := hc' v hv; rw [hsplit v] at this; linarith
      have hbud' : ∀ w ∈ S', β w + (hitPoly Q S' t' w K).eval 1 + M w ≤ 1 := by
        intro w hwS
        have h := hβbud w hwS (t' + colV Q v) (fun i => add_nonneg (ht' i) (hcol i)) (fun i hi => by
          have := hc' i (Finset.mem_of_mem_erase hi); rw [hsplit i] at this
          simp only [Pi.add_apply, colV]; linarith)
        rw [hitPoly_add, eval_add] at h
        linarith
      have key : t v + ∑ w ∈ S', Q v w * β w + (t' v + ∑ w ∈ S', Q v w * (hitPoly Q S' t' w K).eval 1)
          ≤ 1 - q := by
        have : ∑ w ∈ S', Q v w * β w + ∑ w ∈ S', Q v w * (hitPoly Q S' t' w K).eval 1 ≤
            ∑ w ∈ S', Q v w * (1 - M w) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun w hwS => by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [hbud' w hwS]) (hQ v w)
        have h2 : ∑ w ∈ S', Q v w * (1 - M w) = ∑ w ∈ S', Q v w - ∑ w ∈ S', Q v w * M w := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
        rw [hq]; linarith
      calc (t v + ∑ w ∈ S', Q v w * β w) / (1 - q) + (hitPoly Q S t' v K).eval 1
          ≤ (t v + ∑ w ∈ S', Q v w * β w) / (1 - q) +
              (t' v + ∑ w ∈ S', Q v w * (hitPoly Q S' t' w K).eval 1) / (1 - q) := by linarith
        _ = (t v + ∑ w ∈ S', Q v w * β w + (t' v + ∑ w ∈ S', Q v w * (hitPoly Q S' t' w K).eval 1)) /
              (1 - q) := by ring
        _ ≤ (1 - q) / (1 - q) := div_le_div_of_nonneg_right key h1q.le
        _ = 1 := div_self h1q.ne'
  · -- `q ≥ 1`: nothing can leave through `t` from `v` before time `K`
    push Not at hq1
    have hsum0 : t v + ∑ w ∈ S', Q v w * β w ≤ 0 := by
      have h1 : ∑ w ∈ S', Q v w * M w ≤ ∑ w ∈ S', Q v w * (1 - β w) :=
        Finset.sum_le_sum fun w hwS => mul_le_mul_of_nonneg_left (by linarith [hβM w hwS]) (hQ v w)
      have h2 : ∑ w ∈ S', Q v w * (1 - β w) = ∑ w ∈ S', Q v w - ∑ w ∈ S', Q v w * β w := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
      rw [hq] at hq1; linarith
    have htv : t v = 0 := le_antisymm (by
      have := Finset.sum_nonneg fun w hwS => mul_nonneg (hQ v w) (hβ0 w hwS); linarith) (ht v)
    have hQβ : ∀ w ∈ S', Q v w * β w = 0 := by
      have hs : ∑ w ∈ S', Q v w * β w = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun w hwS =>
        mul_nonneg (hQ v w) (hβ0 w hwS))
      exact (Finset.sum_eq_zero_iff_of_nonneg fun w hwS => mul_nonneg (hQ v w) (hβ0 w hwS)).1 hs
    have hstep0 : stepPoly Q S t v K = 0 := by
      refine eq_zero_of_eval_one_le (stepPoly_nonneg hQ S ht v K) ?_
      rw [hstep1, htv, zero_add]
      refine (Finset.sum_le_sum fun w hwS => mul_le_mul_of_nonneg_left (hβmass w hwS) (hQ v w)).trans ?_
      rw [Finset.sum_eq_zero hQβ]
    have hzero : EqTo K (hitPoly Q S t v K) 0 := by
      have := hdec t; rw [hstep0, mul_zero] at this; exact this
    refine ⟨0, IsMix.zero.congr hzero.symm', ?_, ?_⟩
    · rw [hitPoly_eval_one_eq_sum_coeff]
      exact le_of_eq (Finset.sum_eq_zero fun m hm => by
        rw [hzero m (by have := Finset.mem_range.1 hm; omega), coeff_zero])
    · intro t' ht' hc'
      rw [zero_add]
      exact hitMass_le_one hQ S ht' (fun i hi => by have := hc' i hi; linarith [ht i]) v K

/-- **The first-tick bound for substochastic matrices.** If `Q ≥ 0`, `t ≥ 0` and
`Σ_j Q_ij + t_i ≤ 1` for all `i`, then `(Q^{L-1} t)_v ≤ B_d` for every `v` and every `L > d`. -/
theorem substochastic_firstTick_le (hQ : ∀ i j, 0 ≤ Q i j) {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hc : ∀ i, ∑ j, Q i j + t i ≤ 1) (v : Fin d) {L : ℕ} (hL : d < L) :
    (Q ^ (L - 1) *ᵥ t) v ≤ clockBd d := by
  obtain ⟨β, hmix, -, hbud⟩ := hit_inv hQ L Finset.univ t ht (fun i _ => hc i) v (Finset.mem_univ v)
  have hβ1 : β ≤ 1 := by
    have := hbud 0 (fun _ => le_rfl) (fun i _ => by simpa using hc i)
    have hr0 : rVec Finset.univ (0 : Fin d → ℝ) = 0 := by funext i; simp [rVec]
    have h0 : (hitPoly Q Finset.univ 0 v L).eval 1 = 0 := by
      simp [hitPoly_eval_one, hitCoef, hr0]
    linarith
  have hcoef := hmix.coeff_le L (by simpa using hL) le_rfl
  rw [Finset.card_univ, Fintype.card_fin] at hcoef
  have hrM : rMat Finset.univ Q = Q := by ext i j; simp [rMat]
  have hrV : rVec Finset.univ t = t := by funext i; simp [rVec]
  have hcL : (hitPoly Q Finset.univ t v L).coeff L = hitCoef Q Finset.univ t v (L - 1) := by
    have := hitPoly_coeff_succ Q Finset.univ t v L (L - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)] at this
  have hc' : hitCoef Q Finset.univ t v (L - 1) = (Q ^ (L - 1) *ᵥ t) v := by simp [hitCoef, hrM, hrV]
  rw [hcL, hc'] at hcoef
  calc (Q ^ (L - 1) *ᵥ t) v ≤ clockBd d * β := hcoef
    _ ≤ clockBd d * 1 := mul_le_mul_of_nonneg_left hβ1 (clockBd_nonneg d)
    _ = clockBd d := mul_one _

end LeanProofs
