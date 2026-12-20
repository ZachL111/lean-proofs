import LeanProofs.E142.SignedTower.Statements
import LeanProofs.E142.SignedTower.Geometry

/-!
# signed-tower: Lemma 2 (excluding a triple sum) and Corollary 3 (Section 3)

`lemma_2_gen`: Lemma 2 for all real `z_j` (the hypothesis `z_j ∈ I` is not used), by induction on the depth,
following the paper's proof: (2) and (7) force `0 < ∑ Y_j < 3/2`, so the real sum is `1/2`; then
`∑ y_j ≤ 1/2` and `y_j > p_j ≥ 0` make all three branches direct; the children satisfy (7) (`Uv_zD`,
`sv_add_le_Uv_zD`, which uses (1) and (6)); the tails are unchanged and still sum to `τ`.
`corollary_3_gen`: Corollary 3 (again without `z_j ∈ I`): the children `x₁, τ - 2x₂, x₃` sum to `τ` and their
states satisfy (7), contradicting Lemma 2 one level down.
-/

namespace LeanProofs.E142.SignedTower

theorem tail_add {d : ℕ} (x y : Torus (d + 1)) : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
theorem tail_tau (d : ℕ) : Fin.tail (tau (d + 1)) = tau d := rfl

open Classical in
theorem mem_S_succ_succ {d : ℕ} {z : ℝ} {σ : Flag} {X : Torus (d + 2)} :
    X ∈ S (d + 2) z σ ↔ window z σ (rep (X 0) - σ.val * ell) ∧
      (if direct z σ (rep (X 0) - σ.val * ell) then
        Fin.tail X ∈ S (d + 1) (zD z σ (rep (X 0))) (fD z σ)
      else
        tau (d + 1) - 2 • Fin.tail X ∈ S (d + 1) (zR z σ (rep (X 0))) (fR z σ)) := by
  simp only [S, Set.mem_setOf_eq]

theorem mem_S_one {z : ℝ} {σ : Flag} {X : Torus 1} : X ∈ S 1 z σ ↔ rep (X 0) ∈ Set.Ioo (1 / 6) (1 / 2) := by
  simp only [S, Set.mem_setOf_eq]

/-- Lemma 2 for arbitrary real `z_j`. -/
theorem lemma_2_gen (d : ℕ) : ∀ z : Fin 3 → ℝ, ∀ σ : Fin 3 → Flag,
    ∑ j, Uv (z j) (σ j) = 0 → 0 ≤ ∑ j, (σ j).val * ell → ∑ j, (sv (z j) (σ j) + (σ j).val * ell) ≤ 0 →
    ∀ X : Fin 3 → Torus (d + 1), (∀ j, X j ∈ S (d + 1) (z j) (σ j)) → X 0 + X 1 + X 2 ≠ tau (d + 1) := by
  induction d with
  | zero =>
    intro z σ _ _ _ X hX hsum
    have h0 := congrFun hsum 0
    simp only [Pi.add_apply, tau] at h0
    obtain ⟨k, hk⟩ := rep_sum_half h0
    have m0 := mem_S_one.1 (hX 0)
    have m1 := mem_S_one.1 (hX 1)
    have m2 := mem_S_one.1 (hX 2)
    have : k = 0 := int_eq_zero_of_abs (by linarith [m0.1, m1.1, m2.1]) (by linarith [m0.2, m1.2, m2.2])
    subst this
    simp at hk
    linarith [m0.1, m1.1, m2.1]
  | succ d ih =>
    intro z σ hU hσ hs X hX hsum
    simp only [Fin.sum_univ_three] at hU hσ hs
    have m := fun j => mem_S_succ_succ.1 (hX j)
    set Y := fun j => rep (X j 0) with hY
    have h0 := congrFun hsum 0
    simp only [Pi.add_apply, tau] at h0
    obtain ⟨k, hk⟩ := rep_sum_half h0
    have w0 := (m 0).1; have w1 := (m 1).1; have w2 := (m 2).1
    have p0 := p_nonneg (z 0) (σ 0); have p1 := p_nonneg (z 1) (σ 1); have p2 := p_nonneg (z 2) (σ 2)
    obtain ⟨a0, b0, -⟩ := w0; obtain ⟨a1, b1, -⟩ := w1; obtain ⟨a2, b2, -⟩ := w2
    have b0' := lt_of_lt_of_le b0 (min_le_right _ _)
    have b1' := lt_of_lt_of_le b1 (min_le_right _ _)
    have b2' := lt_of_lt_of_le b2 (min_le_right _ _)
    have hk0 : k = 0 := int_eq_zero_of_abs (by linarith) (by linarith)
    subst hk0
    simp only [Int.cast_zero] at hk
    -- all three branches are direct
    have d0 : direct (z 0) (σ 0) (rep (X 0 0) - (σ 0).val * ell) := by unfold direct; linarith
    have d1 : direct (z 1) (σ 1) (rep (X 1 0) - (σ 1).val * ell) := by unfold direct; linarith
    have d2 : direct (z 2) (σ 2) (rep (X 2 0) - (σ 2).val * ell) := by unfold direct; linarith
    have c0 := (m 0).2; have c1 := (m 1).2; have c2 := (m 2).2
    rw [if_pos d0] at c0; rw [if_pos d1] at c1; rw [if_pos d2] at c2
    set z' : Fin 3 → ℝ := fun j => zD (z j) (σ j) (rep (X j 0)) with hz'
    set σ' : Fin 3 → Flag := fun j => fD (z j) (σ j) with hσ'
    have hfl : ∀ j, 0 ≤ (σ' j).val * ell := by
      intro j
      simp only [hσ', fD]
      split_ifs <;> simp [Flag.val, ell_pos.le]
    refine ih z' σ' ?_ ?_ ?_ (fun j => Fin.tail (X j)) ?_ ?_
    · simp only [Fin.sum_univ_three, hz', hσ', Uv_zD]
      linear_combination 2 * w * hk + g * hU
    · exact Finset.sum_nonneg (fun j _ => hfl j)
    · have e0 := sv_add_le_Uv_zD (z := z 0) (σ := σ 0) (Y := rep (X 0 0)) a0
      have e1 := sv_add_le_Uv_zD (z := z 1) (σ := σ 1) (Y := rep (X 1 0)) a1
      have e2 := sv_add_le_Uv_zD (z := z 2) (σ := σ 2) (Y := rep (X 2 0)) a2
      simp only [Fin.sum_univ_three, hz', hσ']
      rw [Uv_zD] at e0 e1 e2
      have hR : (2 * w * (rep (X 0 0) - 1 / 6) + g * Uv (z 0) (σ 0)) +
          (2 * w * (rep (X 1 0) - 1 / 6) + g * Uv (z 1) (σ 1)) +
          (2 * w * (rep (X 2 0) - 1 / 6) + g * Uv (z 2) (σ 2)) = 0 := by
        linear_combination 2 * w * hk + g * hU
      linarith
    · intro j; fin_cases j
      · exact c0
      · exact c1
      · exact c2
    · rw [← tail_add, ← tail_add, hsum, tail_tau]

/-- Lemma 2 of signed-tower. -/
theorem lemma_2 : Lemma_2 := fun d z σ _ hU hσ hs X hX => lemma_2_gen d z σ hU hσ hs X hX

/-- Corollary 3 for arbitrary real `z_j`. -/
theorem corollary_3_gen (d : ℕ) (z : Fin 3 → ℝ) (σ : Fin 3 → Flag)
    (X : Fin 3 → Torus (d + 2)) (hX : ∀ j, X j ∈ S (d + 2) (z j) (σ j)) (hprog : X 0 + X 2 = X 1 + X 1)
    (hact : (active (z 0) (σ 0) ↔ active (z 1) (σ 1)) ∧ (active (z 1) (σ 1) ↔ active (z 2) (σ 2)))
    (hU : Uv (z 0) (σ 0) + Uv (z 2) (σ 2) = 2 * Uv (z 1) (σ 1)) :
    ¬ (rep (X 0 0) + rep (X 2 0) - 2 * rep (X 1 0) = -1 ∧
        direct (z 0) (σ 0) (rep (X 0 0) - (σ 0).val * ell) ∧
        ¬ direct (z 1) (σ 1) (rep (X 1 0) - (σ 1).val * ell) ∧
        direct (z 2) (σ 2) (rep (X 2 0) - (σ 2).val * ell)) := by
  rintro ⟨hm, d0, d1, d2⟩
  have c0 := (mem_S_succ_succ.1 (hX 0)).2
  have c1 := (mem_S_succ_succ.1 (hX 1)).2
  have c2 := (mem_S_succ_succ.1 (hX 2)).2
  rw [if_pos d0] at c0; rw [if_neg d1] at c1; rw [if_pos d2] at c2
  set z' : Fin 3 → ℝ := ![zD (z 0) (σ 0) (rep (X 0 0)), zR (z 1) (σ 1) (rep (X 1 0)),
    zD (z 2) (σ 2) (rep (X 2 0))] with hz'
  set σ' : Fin 3 → Flag := ![fD (z 0) (σ 0), fR (z 1) (σ 1), fD (z 2) (σ 2)] with hσ'
  have hU' : ∑ j, Uv (z' j) (σ' j) = 0 := by
    simp only [Fin.sum_univ_three, hz', hσ', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Uv_zD, Uv_zR]
    linear_combination 2 * w * hm + g * hU
  -- the outgoing flags are `(ε, -2ε, ε)` with a common index
  have hflag : ∑ j, (σ' j).val * ell = 0 ∧ ∑ j, (sv (z' j) (σ' j) + (σ' j).val * ell) = 0 := by
    have hzsum : ∑ j, z' j = ∑ j, Uv (z' j) (σ' j) - ∑ j, (σ' j).val * t := by
      simp only [Uv, Finset.sum_add_distrib]; ring
    by_cases h : active (z 1) (σ 1)
    · have h0 : active (z 0) (σ 0) := hact.1.2 h
      have h2 : active (z 2) (σ 2) := hact.2.1 h
      have e : σ' = ![.one, .negTwo, .one] := by
        simp only [hσ', fD_val_of_active h0, fR_val_of_active h, fD_val_of_active h2]
      rw [e] at hzsum hU' ⊢
      rw [hU'] at hzsum
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Flag.val, sv, Flag.idx] at hzsum ⊢
      constructor
      · ring
      · linear_combination a 1 * hzsum
    · have h0 : ¬ active (z 0) (σ 0) := fun h0 => h (hact.1.1 h0)
      have h2 : ¬ active (z 2) (σ 2) := fun h2 => h (hact.2.2 h2)
      have e : σ' = ![.zero, .zero, .zero] := by
        simp only [hσ', fD_val_of_not_active h0, fR_val_of_not_active h, fD_val_of_not_active h2]
      rw [e] at hzsum hU' ⊢
      rw [hU'] at hzsum
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Flag.val, sv, Flag.idx] at hzsum ⊢
      constructor
      · ring
      · linear_combination a 0 * hzsum
  refine lemma_2_gen d z' σ' hU' hflag.1.symm.le hflag.2.le
    ![Fin.tail (X 0), tau (d + 1) - 2 • Fin.tail (X 1), Fin.tail (X 2)] ?_ ?_
  · intro j; fin_cases j
    · exact c0
    · exact c1
    · exact c2
  · have ht := congrArg Fin.tail hprog
    rw [tail_add, tail_add] at ht
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, two_nsmul]
    rw [show Fin.tail (X 0) + (tau (d + 1) - (Fin.tail (X 1) + Fin.tail (X 1))) + Fin.tail (X 2) =
      tau (d + 1) + ((Fin.tail (X 0) + Fin.tail (X 2)) - (Fin.tail (X 1) + Fin.tail (X 1))) by abel, ht]
    simp

/-- Corollary 3 of signed-tower. -/
theorem corollary_3 : Corollary_3 := fun d z σ _ X hX hprog hact hU => corollary_3_gen d z σ X hX hprog hact hU

end LeanProofs.E142.SignedTower
