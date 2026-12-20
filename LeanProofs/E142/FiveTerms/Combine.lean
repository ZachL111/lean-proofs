import LeanProofs.E142.FiveTerms.EnergyClass
import LeanProofs.E142.FiveTerms.Statements
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# five-terms, proof of Theorem 1: combining the two sets

The energy `E(n) = ∑_{j<d} V_j(n)²` lies in `[0, M)`, `M = d q² + 1`. Along a five-term progression of `A`
(Lemma 3) the digit vector is affine, so the energy is quadratic with second difference `2 ∑ wⱼ²`. In the most
frequent class `E(n) - m = c` (`energy_class`), a nonconstant progression of `n`'s gives a quadratic sequence
of `m`'s in `Y`, which Lemma 4 forces to be constant; then all `wⱼ = 0`, the digit vectors agree, and
injectivity gives a constant progression. Hence `r₅(N) ≥ |A| |Y| / (2M)` (paper, Section 5).
-/

namespace LeanProofs.E142.FiveTerms

open Finset

/-- The energy `E(n) = ∑_{j<d} V_j(n)²`. -/
def energy (q d n : ℕ) : ℕ := ∑ j : Fin d, V q j n ^ 2

theorem energy_lt (q d n : ℕ) (hq : 0 < q) : energy q d n < d * q ^ 2 + 1 := by
  unfold energy
  have h : ∀ j : Fin d, V q j n ^ 2 ≤ q ^ 2 := fun j => by
    have : V q j n < q := Nat.mod_lt _ hq
    exact Nat.pow_le_pow_left this.le 2
  have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => h j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

theorem combine {N d q M : ℕ} (A Y : Finset ℕ) (hq : 0 < q) (hM : M = d * q ^ 2 + 1)
    (hAN : A ⊆ Finset.range N)
    (hinj : Set.InjOn (fun n => fun j : Fin d => V q j n) A)
    (haff : ∀ a e : ℕ, (∀ i : ℕ, i < 5 → a + i * e ∈ A) →
      ∃ v w : Fin d → ℝ, ∀ i : ℕ, i < 5 → ∀ j : Fin d, (V q j (a + i * e) : ℝ) = v j + i * w j)
    (hYM : Y ⊆ Finset.range M)
    (hYq : ∀ m : Fin 5 → ℕ, (∀ i, m i ∈ Y) → IsQuadratic5 (fun i => (m i : ℤ)) → ∀ i, m i = m 0)
    (hA : A.Nonempty) (hY : Y.Nonempty) :
    ((A.card * Y.card : ℕ) : ℝ) ≤ 2 * M * (r 5 N : ℝ) := by
  obtain ⟨c, hc⟩ := energy_class A Y (energy q d) M (fun n _ => hM ▸ energy_lt q d n hq)
    (fun m hm => Finset.mem_range.1 (hYM hm)) hA hY
  set A' := A.filter (fun n => ∃ m ∈ Y, (energy q d n : ℤ) - c = m) with hA'
  have hfree : (A' : Set ℕ).IsAPOfLengthFree (5 : ℕ) := by
    refine (isAPOfLengthFree_iff (by norm_num)).2 (fun a e he hall => he ?_)
    have hall' : ∀ i : ℕ, i < 5 → a + i * e ∈ A' := fun i hi => Finset.mem_coe.1 (hall i hi)
    obtain ⟨v, w, hvw⟩ := haff a e (fun i hi => (Finset.mem_filter.1 (hall' i hi)).1)
    set mm : Fin 5 → ℕ := fun i => ((energy q d (a + (i : ℕ) * e) : ℤ) - c).toNat with hmm
    have hmmE : ∀ i : Fin 5, (mm i : ℤ) = (energy q d (a + (i : ℕ) * e) : ℤ) - c := by
      intro i
      obtain ⟨m, -, hm⟩ := (Finset.mem_filter.1 (hall' i i.isLt)).2
      simp only [hmm]; rw [hm]; simp
    have hmmY : ∀ i, mm i ∈ Y := by
      intro i
      obtain ⟨m, hmY, hm⟩ := (Finset.mem_filter.1 (hall' i i.isLt)).2
      have : mm i = m := by have := hmmE i; omega
      rw [this]; exact hmY
    have hE : ∀ i : ℕ, i < 5 → (energy q d (a + i * e) : ℝ) = ∑ j, (v j + i * w j) ^ 2 := by
      intro i hi
      unfold energy; push_cast
      exact Finset.sum_congr rfl (fun j _ => by rw [hvw i hi j])
    have hq5 : IsQuadratic5 (fun i => (mm i : ℤ)) := by
      have r1 : (energy q d (a + 0 * e) : ℝ) - 3 * energy q d (a + 1 * e) + 3 * energy q d (a + 2 * e) -
          energy q d (a + 3 * e) = 0 := by
        rw [hE 0 (by norm_num), hE 1 (by norm_num), hE 2 (by norm_num), hE 3 (by norm_num)]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero (fun j _ => by push_cast; ring)
      have r2 : (energy q d (a + 1 * e) : ℝ) - 3 * energy q d (a + 2 * e) + 3 * energy q d (a + 3 * e) -
          energy q d (a + 4 * e) = 0 := by
        rw [hE 1 (by norm_num), hE 2 (by norm_num), hE 3 (by norm_num), hE 4 (by norm_num)]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero (fun j _ => by push_cast; ring)
      have r1' : (energy q d (a + 0 * e) : ℤ) - 3 * energy q d (a + 1 * e) + 3 * energy q d (a + 2 * e) -
          energy q d (a + 3 * e) = 0 := by exact_mod_cast r1
      have r2' : (energy q d (a + 1 * e) : ℤ) - 3 * energy q d (a + 2 * e) + 3 * energy q d (a + 3 * e) -
          energy q d (a + 4 * e) = 0 := by exact_mod_cast r2
      have e0 := hmmE 0; have e1 := hmmE 1; have e2 := hmmE 2; have e3 := hmmE 3; have e4 := hmmE 4
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
      have e3' : (mm 3 : ℤ) = (energy q d (a + 3 * e) : ℤ) - c := e3
      have e4' : (mm 4 : ℤ) = (energy q d (a + 4 * e) : ℤ) - c := e4
      constructor
      · simp only; rw [e0, e1, e2, e3']; linear_combination r1'
      · simp only; rw [e1, e2, e3', e4']; linear_combination r2'
    have hconst := hYq mm hmmY hq5
    have c1 := hconst 1; have c2 := hconst 2
    have z1 : (energy q d (a + 1 * e) : ℤ) = energy q d (a + 0 * e) := by
      have h1 := hmmE 1; have h0 := hmmE 0
      simp only [Fin.val_zero, Fin.val_one] at h1 h0
      rw [c1] at h1; linarith
    have z2 : (energy q d (a + 2 * e) : ℤ) = energy q d (a + 0 * e) := by
      have h2 := hmmE 2; have h0 := hmmE 0
      simp only [Fin.val_zero, Fin.val_two] at h2 h0
      rw [c2] at h2; linarith
    have zR : (energy q d (a + 0 * e) : ℝ) - 2 * energy q d (a + 1 * e) + energy q d (a + 2 * e) = 0 := by
      have : (energy q d (a + 0 * e) : ℤ) - 2 * energy q d (a + 1 * e) + energy q d (a + 2 * e) = 0 := by
        rw [z1, z2]; ring
      exact_mod_cast this
    rw [hE 0 (by norm_num), hE 1 (by norm_num), hE 2 (by norm_num)] at zR
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at zR
    have hw2 : ∑ j, w j ^ 2 = 0 := by
      have : ∑ j, ((v j + (0 : ℕ) * w j) ^ 2 - 2 * (v j + (1 : ℕ) * w j) ^ 2 + (v j + (2 : ℕ) * w j) ^ 2) =
          2 * ∑ j, w j ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)
      linarith
    have hw : ∀ j, w j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).1 hw2 j (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hVeq : (fun j : Fin d => V q j (a + 1 * e)) = (fun j : Fin d => V q j (a + 0 * e)) := by
      funext j
      have h1 := hvw 1 (by norm_num) j
      have h0 := hvw 0 (by norm_num) j
      rw [hw j] at h1 h0
      have : (V q j (a + 1 * e) : ℝ) = V q j (a + 0 * e) := by rw [h1, h0]; simp
      exact_mod_cast this
    have := hinj (Finset.mem_coe.2 (Finset.mem_filter.1 (hall' 1 (by norm_num))).1)
      (Finset.mem_coe.2 (Finset.mem_filter.1 (hall' 0 (by norm_num))).1) hVeq
    omega
  have hle : A'.card ≤ r 5 N :=
    card_le_r_of_subset_range ((Finset.filter_subset _ _).trans hAN) hfree
  have hle' : (A'.card : ℝ) ≤ r 5 N := by exact_mod_cast hle
  calc ((A.card * Y.card : ℕ) : ℝ) ≤ 2 * M * (A'.card : ℝ) := hc
    _ ≤ 2 * M * (r 5 N : ℝ) := by gcongr

end LeanProofs.E142.FiveTerms
