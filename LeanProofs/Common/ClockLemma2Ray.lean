import LeanProofs.Common.ClockLemma2
import LeanProofs.Common.ClockNBStrict

/-!
# The radial inequality of Lemma 2 of `graph-hunt-2/one-tick`, with its equality case

In the proof of `compound_coeff_le` the comparison along the direction of a positive vector `v` is the
algebraic inequality `l2ray F q r K v ≤ B_s (s-1)!/(Σ_j v_j)^s` (`l2ray_le`). Here:

* `pointwise_bound_eq`: equality in `pointwise_bound` forces `C > 0`, `H = C X^r` and `X/(X+C) = s/(s+1)`;
* `l2ray_le`, `l2ray_eq_imp`: the radial inequality, and equality along `v` forces `F_j = q_j X^r` for every
  `j` and `Σ_j v_j (b_j - 1) = (Σ_j v_j)/s`, `b_j = 1/(1-q_j)`;
* `l2ray_smul`, `continuousOn_l2ray`: homogeneity of degree `-s` and continuity on the open orthant.
-/

open MeasureTheory Set Real Polynomial Finset
open scoped ENNReal

namespace LeanProofs

/-- **Equality in the pointwise inequality.** -/
theorem pointwise_bound_eq (s r K : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) (X Cc : ℝ) (hX : 0 < X) (hC : 0 ≤ Cc)
    (H : Polynomial ℝ) (hH : NonnegCoeffs H) (hH0 : H.coeff 0 = 0) (hH1 : H.eval 1 ≤ Cc)
    (heq : ∑ k ∈ range (K + 1), (H ^ k).coeff r *
        (((s - 1 + k).factorial : ℝ) / ((k.factorial : ℝ) * (X + Cc) ^ (s + k))) =
      clockBd s * (((s - 1).factorial : ℝ) / X ^ s)) :
    0 < Cc ∧ H = C Cc * Polynomial.X ^ r ∧ X / (X + Cc) = s / (s + 1) := by
  have hA : 0 < ((s - 1).factorial : ℝ) / X ^ s := by positivity
  have hB := clockBd_pos hs
  rcases hC.lt_or_eq with hCpos | hC0
  · set Ψ : Polynomial ℝ := Cc⁻¹ • H with hΨdef
    have hΨ : NonnegCoeffs Ψ := hH.smul (by positivity)
    have hΨ0 : Ψ.coeff 0 = 0 := by simp [hΨdef, hH0]
    have hΨ1 : Ψ.eval 1 ≤ 1 := by
      rw [hΨdef, eval_smul, smul_eq_mul]
      rw [inv_mul_le_iff₀ hCpos, mul_one]; exact hH1
    have hHΨ : H = Cc • Ψ := by rw [hΨdef, smul_smul, mul_inv_cancel₀ hCpos.ne', one_smul]
    have hHk : ∀ k, (H ^ k).coeff r = Cc ^ k * (Ψ ^ k).coeff r := by
      intro k
      rw [hHΨ, smul_pow, coeff_smul, smul_eq_mul]
    set p : ℝ := X / (X + Cc) with hp
    have hXC : 0 < X + Cc := by linarith
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by rw [hp, div_le_one hXC]; linarith
    set A : ℝ := ((s - 1).factorial : ℝ) / X ^ s with hAdef
    set a : ℕ → ℝ := fun k => (Ψ ^ k).coeff r with hadef
    set nb : ℕ → ℝ := fun k => ((s + k - 1).choose k : ℝ) * (p ^ s * (1 - p) ^ k) with hnbdef
    have hterm : ∀ k, (H ^ k).coeff r *
        (((s - 1 + k).factorial : ℝ) / ((k.factorial : ℝ) * (X + Cc) ^ (s + k))) = a k * nb k * A := by
      intro k
      simp only [hadef, hnbdef, hAdef]
      rw [hHk k, ← choose_mul_factorials s k hs]
      have h1p : 1 - p = Cc / (X + Cc) := by rw [hp]; field_simp; ring
      rw [h1p, hp, div_pow, div_pow, pow_add]
      field_simp
    rw [Finset.sum_congr rfl fun k _ => hterm k] at heq
    have ha0 : a 0 = 0 := by simp only [hadef, pow_zero, coeff_one]; rw [if_neg (by omega)]
    have ha : ∀ k, 0 ≤ a k := fun k => (hΨ.pow k) r
    have hsum1 : ∑ k ∈ range (K + 1), a k ≤ 1 := by
      simp only [hadef]; rw [← finsetSum_coeff]; exact renewal_coeff_le_one hΨ hΨ0 hΨ1 (K + 1) r
    have hnb : ∀ k, 1 ≤ k → nb k ≤ clockBd s := fun k hk => negBinom_le_clockBd s k hs hk p hp0 hp1
    have h2 : ∑ k ∈ range (K + 1), a k * nb k = clockBd s := by
      have : (∑ k ∈ range (K + 1), a k * nb k) * A = clockBd s * A := by
        rw [Finset.sum_mul]; exact heq
      exact mul_right_cancel₀ hA.ne' this
    have hpart1 : 0 ≤ ∑ k ∈ range (K + 1), a k * (clockBd s - nb k) := by
      refine Finset.sum_nonneg fun k _ => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [ha0, zero_mul]
      · exact mul_nonneg (ha k) (by linarith [hnb k hk])
    have hsplit : ∑ k ∈ range (K + 1), a k * (clockBd s - nb k) =
        clockBd s * ∑ k ∈ range (K + 1), a k - ∑ k ∈ range (K + 1), a k * nb k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hsumeq : ∑ k ∈ range (K + 1), a k = 1 := by
      rw [hsplit, h2] at hpart1
      have : clockBd s ≤ clockBd s * ∑ k ∈ range (K + 1), a k := by linarith
      have h' : 1 ≤ ∑ k ∈ range (K + 1), a k := by
        by_contra hlt; push Not at hlt; nlinarith
      linarith
    have hzero1 : ∑ k ∈ range (K + 1), a k * (clockBd s - nb k) = 0 := by
      rw [hsplit, h2, hsumeq]; ring
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [ha0, zero_mul]
      · exact mul_nonneg (ha k) (by linarith [hnb k hk]))).1 hzero1
    have hak : ∀ k ∈ range (K + 1), 2 ≤ k → a k = 0 := by
      intro k hk h2k
      have hlt := negBinom_lt_clockBd s k hs h2k p hp0 hp1
      rcases mul_eq_zero.1 (hterm0 k hk) with h | h
      · exact h
      · exfalso; simp only [hnbdef] at h; linarith
    have hK : 1 ≤ K := by
      by_contra hK0
      have : K = 0 := by omega
      subst this
      simp [ha0] at hsumeq
    have h1mem : 1 ∈ range (K + 1) := Finset.mem_range.2 (by omega)
    have ha1 : a 1 = 1 := by
      rw [Finset.sum_eq_single 1 (fun k hk hk1 => by
        rcases Nat.lt_or_ge k 2 with h | h
        · have : k = 0 := by omega
          subst this; exact ha0
        · exact hak k hk h) (fun h => absurd h1mem h)] at hsumeq
      exact hsumeq
    have hnb1 : nb 1 = clockBd s := by
      have := hterm0 1 h1mem
      rw [ha1, one_mul] at this; linarith
    have hpval : p = s / (s + 1) := negBinom_one_eq s hs p hp0 hp1 hnb1
    have hΨr : Ψ.coeff r = 1 := by simpa [hadef] using ha1
    have hΨX : Ψ = Polynomial.X ^ r := by
      ext m
      rw [coeff_X_pow]
      split_ifs with hm
      · subst hm; exact hΨr
      · have hle : Ψ.coeff m + Ψ.coeff r ≤ Ψ.eval 1 := by
          have := sum_coeff_le_eval_one hΨ (max m r + 1)
          refine le_trans ?_ this
          have hsub : ({m, r} : Finset ℕ) ⊆ range (max m r + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hΨ i)
          rwa [Finset.sum_pair hm] at this
        linarith [hΨ m]
    refine ⟨hCpos, ?_, hpval⟩
    rw [hHΨ, hΨX, smul_eq_C_mul]
  · subst hC0
    have hH' : H = 0 := eq_zero_of_eval_one_le hH hH1
    subst hH'
    exfalso
    have hz : ∑ k ∈ range (K + 1), ((0 : Polynomial ℝ) ^ k).coeff r *
        (((s - 1 + k).factorial : ℝ) / ((k.factorial : ℝ) * (X + 0) ^ (s + k))) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [coeff_one]; omega
      · simp [zero_pow hk.ne']
    rw [hz] at heq
    have : 0 < clockBd s * (((s - 1).factorial : ℝ) / X ^ s) := mul_pos hB hA
    linarith

section Ray

variable {s : ℕ}

/-- `b_j = 1/(1 - q_j)`. -/
noncomputable def l2b (q : Fin s → ℝ) (j : Fin s) : ℝ := 1 / (1 - q j)

/-- `G_j = b_j F_j`. -/
noncomputable def l2G (F : Fin s → Polynomial ℝ) (q : Fin s → ℝ) (j : Fin s) : Polynomial ℝ :=
  C (l2b q j) * F j

/-- `c_n = [z^r] ∏_j G_j^{n_j}`. -/
noncomputable def l2c (F : Fin s → Polynomial ℝ) (q : Fin s → ℝ) (r : ℕ) (n : Fin s → ℕ) : ℝ :=
  (∏ j, l2G F q j ^ n j).coeff r

/-- The box `{0, …, K}^s`. -/
def l2box (s K : ℕ) : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ : Fin s => range (K + 1))

/-- The radial integral of the integrand of Lemma 2 along a positive direction `v`. -/
noncomputable def l2ray (F : Fin s → Polynomial ℝ) (q : Fin s → ℝ) (r K : ℕ) (v : Fin s → ℝ) : ℝ :=
  ∑ n ∈ l2box s K, (l2c F q r n * ∏ j, v j ^ n j / ((n j).factorial : ℝ)) *
    (((s - 1 + ∑ j, n j).factorial : ℝ) / (∑ j, l2b q j * v j) ^ (s - 1 + ∑ j, n j + 1))

/-- The hypotheses of Lemma 2. -/
structure L2Hyp (s : ℕ) (F : Fin s → Polynomial ℝ) (q : Fin s → ℝ) : Prop where
  nonneg : ∀ j, NonnegCoeffs (F j)
  zero : ∀ j, (F j).coeff 0 = 0
  le_q : ∀ j, (F j).eval 1 ≤ q j
  lt_one : ∀ j, q j < 1

variable {F : Fin s → Polynomial ℝ} {q : Fin s → ℝ}

lemma L2Hyp.q_nonneg (h : L2Hyp s F q) (j : Fin s) : 0 ≤ q j :=
  (eval_one_nonneg (h.nonneg j)).trans (h.le_q j)

lemma L2Hyp.b_pos (h : L2Hyp s F q) (j : Fin s) : 0 < l2b q j := by
  unfold l2b; have := h.lt_one j; have : 0 < 1 - q j := by linarith
  positivity

lemma L2Hyp.b_one_sub (h : L2Hyp s F q) (j : Fin s) : l2b q j * (1 - q j) = 1 := by
  unfold l2b; field_simp [(sub_pos.2 (h.lt_one j)).ne']

lemma L2Hyp.b_ge (h : L2Hyp s F q) (j : Fin s) : 1 ≤ l2b q j := by
  unfold l2b; rw [le_div_iff₀ (sub_pos.2 (h.lt_one j))]; linarith [h.q_nonneg j]

lemma L2Hyp.G_nonneg (h : L2Hyp s F q) (j : Fin s) : NonnegCoeffs (l2G F q j) :=
  (NonnegCoeffs.C' (h.b_pos j).le).mul (h.nonneg j)

lemma L2Hyp.G_zero (h : L2Hyp s F q) (j : Fin s) : (l2G F q j).coeff 0 = 0 := by
  simp [l2G, h.zero j]

lemma L2Hyp.c_nonneg (h : L2Hyp s F q) (r : ℕ) (n : Fin s → ℕ) : 0 ≤ l2c F q r n :=
  (NonnegCoeffs.prod _ fun j _ => (h.G_nonneg j).pow (n j)) r

/-- `l2ray` as a sum over the total count `k`. -/
lemma l2ray_eq_sum (h : L2Hyp s F q) (r K : ℕ) (hrK : r ≤ K) (v : Fin s → ℝ) (hs : 1 ≤ s) :
    l2ray F q r K v = ∑ k ∈ range (K + 1), ((∑ j, C (v j) * l2G F q j) ^ k).coeff r *
      (((s - 1 + k).factorial : ℝ) / ((k.factorial : ℝ) * (∑ j, l2b q j * v j) ^ (s + k))) := by
  have hmult := box_sum_eq_multinomial (l2G F q) h.G_zero v
    (fun k => ((s - 1 + k).factorial : ℝ) / (∑ j, l2b q j * v j) ^ (s - 1 + k + 1)) r K hrK
  unfold l2ray l2c l2box
  rw [hmult]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show s - 1 + k + 1 = s + k by omega]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The data of the pointwise inequality along `v`. -/
lemma l2ray_data (h : L2Hyp s F q) (v : Fin s → ℝ) (hv : ∀ j, 0 < v j) :
    NonnegCoeffs (∑ j, C (v j) * l2G F q j) ∧ (∑ j, C (v j) * l2G F q j).coeff 0 = 0 ∧
    (∑ j, C (v j) * l2G F q j).eval 1 ≤ ∑ j, v j * (l2b q j - 1) ∧ 0 ≤ ∑ j, v j * (l2b q j - 1) ∧
    ∑ j, v j + ∑ j, v j * (l2b q j - 1) = ∑ j, l2b q j * v j := by
  refine ⟨NonnegCoeffs.sum _ fun j _ => (NonnegCoeffs.C' (hv j).le).mul (h.G_nonneg j), ?_, ?_, ?_, ?_⟩
  · simp [finsetSum_coeff, coeff_C_mul, h.G_zero]
  · simp only [eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hv j).le
    simp only [l2G, eval_mul, eval_C]
    have : l2b q j * q j = l2b q j - 1 := by linarith [h.b_one_sub j]
    rw [← this]; exact mul_le_mul_of_nonneg_left (h.le_q j) (h.b_pos j).le
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hv j).le (by linarith [h.b_ge j])
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

/-- **The radial inequality.** -/
theorem l2ray_le (hs : 1 ≤ s) (h : L2Hyp s F q) (r K : ℕ) (hr : 1 ≤ r) (hrK : r ≤ K) (v : Fin s → ℝ)
    (hv : ∀ j, 0 < v j) :
    l2ray F q r K v ≤ clockBd s * (((s - 1).factorial : ℝ) / (∑ j, v j) ^ s) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨hHnn, hH0, hH1, hC0, hXC⟩ := l2ray_data h v hv
  have hX0 : 0 < ∑ j, v j := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have hpw := pointwise_bound s r K hs hr _ _ hX0 hC0 _ hHnn hH0 hH1
  rw [hXC] at hpw
  rw [l2ray_eq_sum h r K hrK v hs]; exact hpw

/-- **Equality along a direction.** -/
theorem l2ray_eq_imp (hs : 1 ≤ s) (h : L2Hyp s F q) (r K : ℕ) (hr : 1 ≤ r) (hrK : r ≤ K) (v : Fin s → ℝ)
    (hv : ∀ j, 0 < v j)
    (heq : l2ray F q r K v = clockBd s * (((s - 1).factorial : ℝ) / (∑ j, v j) ^ s)) :
    (∀ j, F j = C (q j) * X ^ r) ∧ ∑ j, v j * (l2b q j - 1) = (∑ j, v j) / s := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨hHnn, hH0, hH1, hC0, hXC⟩ := l2ray_data h v hv
  have hX0 : 0 < ∑ j, v j := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  rw [l2ray_eq_sum h r K hrK v hs, ← hXC] at heq
  obtain ⟨hCpos, hHX, hp⟩ := pointwise_bound_eq s r K hs hr _ _ hX0 hC0 _ hHnn hH0 hH1 heq
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  constructor
  · -- coefficients of `H = Σ_j v_j b_j F_j`
    have hcoef : ∀ m, ∑ j, v j * (l2b q j * (F j).coeff m) =
        if m = r then ∑ j, v j * (l2b q j - 1) else 0 := by
      intro m
      have := congrArg (fun P : Polynomial ℝ => P.coeff m) hHX
      simp only [finsetSum_coeff, coeff_C_mul, l2G] at this
      rw [this, coeff_X_pow]; split_ifs <;> simp
    have hterm_nn : ∀ m j, 0 ≤ v j * (l2b q j * (F j).coeff m) := fun m j =>
      mul_nonneg (hv j).le (mul_nonneg (h.b_pos j).le (h.nonneg j m))
    have hoff : ∀ m, m ≠ r → ∀ j, (F j).coeff m = 0 := by
      intro m hm j
      have h0 := hcoef m
      rw [if_neg hm] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn m j)).1 h0 j (Finset.mem_univ j)
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 (hv j).ne'
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 (h.b_pos j).ne'
        · exact h2
    have hFr_le : ∀ j, (F j).coeff r ≤ q j := fun j =>
      (coeff_le_eval_one (h.nonneg j) r).trans (h.le_q j)
    have hon : ∀ j, (F j).coeff r = q j := by
      have hr' := hcoef r
      rw [if_pos rfl] at hr'
      have hle : ∀ j ∈ (univ : Finset (Fin s)), v j * (l2b q j * (F j).coeff r) ≤ v j * (l2b q j - 1) := by
        intro j _
        refine mul_le_mul_of_nonneg_left ?_ (hv j).le
        have : l2b q j * q j = l2b q j - 1 := by linarith [h.b_one_sub j]
        rw [← this]; exact mul_le_mul_of_nonneg_left (hFr_le j) (h.b_pos j).le
      have hall := (Finset.sum_eq_sum_iff_of_le hle).1 hr'
      intro j
      have hj := hall j (Finset.mem_univ j)
      have hbq : l2b q j * q j = l2b q j - 1 := by linarith [h.b_one_sub j]
      rw [← hbq] at hj
      have := mul_left_cancel₀ (hv j).ne' hj
      exact mul_left_cancel₀ (h.b_pos j).ne' this
    intro j
    ext m
    rw [coeff_C_mul_X_pow]
    split_ifs with hm
    · subst hm; exact hon j
    · exact hoff m hm j
  · -- `X / (X + C) = s/(s+1)` gives `C = X/s`
    have hY : 0 < ∑ j, v j + ∑ j, v j * (l2b q j - 1) := by linarith
    rw [div_eq_div_iff hY.ne' (by positivity)] at hp
    field_simp
    linarith

/-- Homogeneity: `l2ray (ρ v) ρ^s = l2ray v` for `ρ > 0`. -/
lemma l2ray_smul (r K : ℕ) (v : Fin s → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hs : 1 ≤ s) :
    l2ray F q r K (ρ • v) * ρ ^ s = l2ray F q r K v := by
  unfold l2ray
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have e1 : ∏ j, (ρ * v j) ^ n j / ((n j).factorial : ℝ) = ρ ^ (∑ j, n j) *
      ∏ j, v j ^ n j / ((n j).factorial : ℝ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_pow]; ring
  have e2 : ∑ j, l2b q j * (ρ * v j) = ρ * ∑ j, l2b q j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, mul_pow]
  set N := ∑ j, n j
  have e3 : s - 1 + N + 1 = s + N := by omega
  rw [e3, pow_add ρ s N]
  by_cases hY : ∑ j, l2b q j * v j = 0
  · simp [hY, zero_pow (show s + N ≠ 0 by omega)]
  · field_simp

/-- Continuity of `l2ray` on the open positive orthant. -/
lemma continuousOn_l2ray (hs : 1 ≤ s) (h : L2Hyp s F q) (r K : ℕ) :
    ContinuousOn (l2ray F q r K) {v : Fin s → ℝ | ∀ j, 0 < v j} := by
  unfold l2ray
  refine continuousOn_finsetSum _ fun n _ => ?_
  refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
  refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) ?_
  intro v hv
  have hv' : ∀ j, 0 < v j := hv
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have : 0 < ∑ j, l2b q j * v j :=
    Finset.sum_pos (fun j _ => mul_pos (h.b_pos j) (hv' j)) Finset.univ_nonempty
  positivity

end Ray

end LeanProofs
