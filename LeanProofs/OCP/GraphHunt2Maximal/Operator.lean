import LeanProofs.OCP.GraphHunt2Maximal.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The operator `R` of `graph-hunt-2/maximal`, Section 2: invertibility, order, linearity

* `Amat_mulVec_apply`: row `i` of `A u`;
* `nonneg_of_Amat_nonneg` (the paper's minimum principle): `A x ≥ 0 ⇒ x ≥ 0`;
* `Amat_isUnit`, `Amat_Rop`: the system has the unique solution `R f`;
* `Rop_mono`, `Rop_smul`, `Rop_iterate_mono`.
-/

namespace LeanProofs.OCP.GraphHunt2Maximal

open Matrix Finset

/-- The coupling weight `4^{-j}` of row `i`. -/
noncomputable def rw' (i : Fin 44) : ℝ := (4 : ℝ) ^ (-site i)

lemma rw'_pos (i : Fin 44) : 0 < rw' i := by unfold rw'; positivity

lemma tri_sum (α β γ : ℝ) (x : Fin 44 → ℝ) (i : Fin 44) :
    ∑ i', (if i' = i then α else if (i' : ℕ) = (i : ℕ) + 1 then β
      else if (i' : ℕ) + 1 = (i : ℕ) then γ else 0) * x i' =
    α * x i + (if h : (i : ℕ) + 1 < 44 then β * x ⟨(i : ℕ) + 1, h⟩ else 0) +
      (if h : 0 < (i : ℕ) then γ * x ⟨(i : ℕ) - 1, by omega⟩ else 0) := by
  have hsplit : ∀ i' : Fin 44, (if i' = i then α else if (i' : ℕ) = (i : ℕ) + 1 then β
      else if (i' : ℕ) + 1 = (i : ℕ) then γ else 0) * x i' =
      (if i' = i then α * x i' else 0) + (if (i' : ℕ) = (i : ℕ) + 1 then β * x i' else 0) +
        (if (i' : ℕ) + 1 = (i : ℕ) then γ * x i' else 0) := by
    intro i'
    by_cases h1 : i' = i
    · subst h1; simp
    · by_cases h2 : (i' : ℕ) = (i : ℕ) + 1
      · have : ¬ ((i' : ℕ) + 1 = (i : ℕ)) := by omega
        simp only [if_neg h1, if_pos h2, if_neg this]; ring
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun i' _ => hsplit i', Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
  congr 1
  · congr 1
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
      · simp
      · intro b _ hb; rw [if_neg]; intro hb'; exact hb (Fin.ext hb')
      · simp
    · refine Finset.sum_eq_zero fun i' _ => ?_
      rw [if_neg]; intro h'; have := i'.2; omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · simp; omega
      · intro b _ hb; rw [if_neg]; intro hb'; exact hb (Fin.ext (by simp; omega))
      · simp
    · refine Finset.sum_eq_zero fun i' _ => ?_
      rw [if_neg]; omega

/-- Row `i` of `A u`: `λ u_i + r_i (u_i - u_{i+1}) + 2 r_i 1_{i>0} (u_i - u_{i-1})`, `r_i = 4^{-j}`,
`u_{44} = 0`. -/
lemma Amat_mulVec_apply (x : Fin 44 → ℝ) (i : Fin 44) :
    (Amat *ᵥ x) i = lam * x i + rw' i * (x i - (if h : (i : ℕ) + 1 < 44 then x ⟨(i : ℕ) + 1, h⟩ else 0)) +
      (if h : 0 < (i : ℕ) then 2 * rw' i * (x i - x ⟨(i : ℕ) - 1, by omega⟩) else 0) := by
  have : (Amat *ᵥ x) i = ∑ i', (if i' = i then lam + rw' i + (if (i : ℕ) = 0 then 0 else 2 * rw' i)
      else if (i' : ℕ) = (i : ℕ) + 1 then -rw' i
      else if (i' : ℕ) + 1 = (i : ℕ) then -(2 * rw' i) else 0) * x i' := rfl
  rw [this, tri_sum]
  by_cases h1 : (i : ℕ) + 1 < 44 <;> by_cases h2 : 0 < (i : ℕ) <;>
    simp [h1, h2, show ((i : ℕ) = 0) ↔ ¬ 0 < (i : ℕ) by omega] <;> ring

/-- **Minimum principle.** `A x ≥ 0` implies `x ≥ 0`. -/
theorem nonneg_of_Amat_nonneg (x : Fin 44 → ℝ) (h : ∀ i, 0 ≤ (Amat *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  obtain ⟨i0, _, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  by_contra hneg
  push Not at hneg
  obtain ⟨i1, hi1⟩ := hneg
  have hx0 : x i0 < 0 := lt_of_le_of_lt (hmin i1 (Finset.mem_univ _)) hi1
  have hrow := h i0
  rw [Amat_mulVec_apply] at hrow
  have hr := rw'_pos i0
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have t1 : rw' i0 * (x i0 - (if h : (i0 : ℕ) + 1 < 44 then x ⟨(i0 : ℕ) + 1, h⟩ else 0)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hr.le
    split_ifs with h
    · linarith [hmin ⟨(i0 : ℕ) + 1, h⟩ (Finset.mem_univ _)]
    · linarith
  have t2 : (if h : 0 < (i0 : ℕ) then 2 * rw' i0 * (x i0 - x ⟨(i0 : ℕ) - 1, by omega⟩) else 0) ≤ 0 := by
    split_ifs with h
    · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      linarith [hmin ⟨(i0 : ℕ) - 1, by omega⟩ (Finset.mem_univ _)]
    · exact le_rfl
  nlinarith

lemma Amat_mulVec_injective : Function.Injective (Amat.mulVec) := by
  intro x y hxy
  have h0 : Amat *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have h1 := nonneg_of_Amat_nonneg (x - y) (fun i => by rw [h0]; simp)
  have h2 := nonneg_of_Amat_nonneg (y - x) (fun i => by
    rw [show y - x = -(x - y) by abel, Matrix.mulVec_neg, h0]; simp)
  funext i
  have := h1 i; have := h2 i
  simp only [Pi.sub_apply] at *
  linarith

theorem Amat_isUnit : IsUnit Amat := (Matrix.mulVec_injective_iff_isUnit).1 Amat_mulVec_injective

/-- `R f` solves the system: `A (R f) = λ f`. -/
theorem Amat_Rop (f : Fin 44 → ℝ) : Amat *ᵥ Rop f = lam • f := by
  rw [Rop, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 Amat_isUnit),
    Matrix.one_mulVec]

/-- Uniqueness: any solution of `A u = λ f` is `R f`. -/
theorem eq_Rop_of_Amat (f u : Fin 44 → ℝ) (h : Amat *ᵥ u = lam • f) : u = Rop f :=
  Amat_mulVec_injective (h.trans (Amat_Rop f).symm)

theorem Rop_mono {f g : Fin 44 → ℝ} (h : ∀ i, f i ≤ g i) : ∀ i, Rop f i ≤ Rop g i := by
  have := nonneg_of_Amat_nonneg (Rop g - Rop f) (fun i => by
    rw [Matrix.mulVec_sub, Amat_Rop, Amat_Rop]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := h i; have : (0 : ℝ) < lam := by norm_num [lam]
    nlinarith)
  intro i; have := this i; simp only [Pi.sub_apply] at this; linarith

theorem Rop_smul (c : ℝ) (f : Fin 44 → ℝ) : Rop (c • f) = c • Rop f := by
  rw [Rop, Rop, smul_comm, Matrix.mulVec_smul]

theorem Rop_iterate_mono (n : ℕ) {f g : Fin 44 → ℝ} (h : ∀ i, f i ≤ g i) :
    ∀ i, (Rop^[n] f) i ≤ (Rop^[n] g) i := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (Rop_mono h)

theorem Rop_iterate_smul (n : ℕ) (c : ℝ) (f : Fin 44 → ℝ) : Rop^[n] (c • f) = c • Rop^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, Rop_smul, ih]

end LeanProofs.OCP.GraphHunt2Maximal
