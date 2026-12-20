import LeanProofs.E142.ReplicaPermutation.Phase24
import LeanProofs.Common.Fourier

/-!
# replica-permutation, Section 2.4: trigonometric polynomials with spectrum in an integer box

For the proof of Lemma 2.19(c) (l.1543-1547: "each squared factor has Fourier support in `[-(L_i - 1), L_i - 1] γ_i`,
so `supp K̂` lies in the dual box of half-widths `J(L_i - 1)`").

`SpecIn axis b f`: the function `f : G → ℂ` is a finite combination of characters `∑_i k_i γ_i` with integer
vectors `k` in the box `|k_i| ≤ b_i` (`idxBox b`, `axSum`, `Absorb.lean`). The class contains the constants, is
closed under products (boxes add), powers, finite products and complex conjugation, and contains the normalized
geometric sums `(1/L) ∑_{j<L} γ_i(x)^j` (box `(L-1) e_i`). The Fourier transform of such a function vanishes
outside `intBox axis b` (`SpecIn.ftC_eq_zero`).
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.E142.ReplicaPermutation

section Spec

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ}

lemma mem_idxBox_iff (b : Fin d → ℕ) (k : Fin d → ℤ) :
    k ∈ idxBox b ↔ ∀ i, -(b i : ℤ) ≤ k i ∧ k i ≤ (b i : ℤ) := by
  unfold idxBox
  simp only [Fintype.mem_piFinset, mem_Icc]

lemma axSum_neg (axis : Fin d → AddChar G ℂ) (k : Fin d → ℤ) : axSum axis (-k) = -axSum axis k := by
  unfold axSum
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.neg_apply, neg_zsmul]

lemma axSum_zero (axis : Fin d → AddChar G ℂ) : axSum axis 0 = 0 := by
  unfold axSum
  exact sum_eq_zero fun i _ => by rw [Pi.zero_apply, zero_zsmul]

lemma axSum_single (axis : Fin d → AddChar G ℂ) (i : Fin d) (m : ℤ) :
    axSum axis (Pi.single i m) = m • axis i := by
  classical
  unfold axSum
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_zsmul]
  · intro h
    exact absurd (mem_univ i) h

/-- `f` is a finite combination of the characters `∑ k_i γ_i`, `k ∈ ∏ [-b_i, b_i]`. -/
def SpecIn (axis : Fin d → AddChar G ℂ) (b : Fin d → ℕ) (f : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (k : ι → Fin d → ℤ),
    (∀ j, k j ∈ idxBox b) ∧ ∀ x, f x = ∑ j, c j * (axSum axis (k j)) x

variable {axis : Fin d → AddChar G ℂ}

lemma specIn_one : SpecIn axis 0 (fun _ : G => (1 : ℂ)) := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => ?_, fun x => ?_⟩
  · rw [mem_idxBox_iff]
    intro i
    simp
  · simp [axSum_zero]

lemma SpecIn.mono {b b' : Fin d → ℕ} {f : G → ℂ} (hf : SpecIn axis b f) (h : ∀ i, b i ≤ b' i) :
    SpecIn axis b' f := by
  obtain ⟨ι, inst, c, k, hk, hf⟩ := hf
  refine ⟨ι, inst, c, k, fun j => ?_, hf⟩
  have h1 := (mem_idxBox_iff b (k j)).1 (hk j)
  rw [mem_idxBox_iff]
  intro i
  have h2 := h1 i
  have h3 : (b i : ℤ) ≤ (b' i : ℤ) := by exact_mod_cast h i
  constructor <;> omega

lemma SpecIn.mul {b b' : Fin d → ℕ} {f g : G → ℂ} (hf : SpecIn axis b f) (hg : SpecIn axis b' g) :
    SpecIn axis (b + b') (fun x => f x * g x) := by
  obtain ⟨ι, inst, c, k, hk, hf⟩ := hf
  obtain ⟨ι', inst', c', k', hk', hg⟩ := hg
  refine ⟨ι × ι', inferInstance, fun p => c p.1 * c' p.2, fun p => k p.1 + k' p.2, fun p => ?_,
    fun x => ?_⟩
  · have h1 := (mem_idxBox_iff b (k p.1)).1 (hk p.1)
    have h2 := (mem_idxBox_iff b' (k' p.2)).1 (hk' p.2)
    rw [mem_idxBox_iff]
    intro i
    have h3 := h1 i
    have h4 := h2 i
    show -(((b i + b' i : ℕ)) : ℤ) ≤ k p.1 i + k' p.2 i ∧ k p.1 i + k' p.2 i ≤ ((b i + b' i : ℕ) : ℤ)
    constructor <;> omega
  · dsimp only
    rw [hf x, hg x, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
    show c j * (axSum axis (k j)) x * (c' j' * (axSum axis (k' j')) x) =
      c j * c' j' * (axSum axis (k j + k' j')) x
    rw [axSum_add, AddChar.add_apply]
    ring

lemma SpecIn.pow {b : Fin d → ℕ} {f : G → ℂ} (hf : SpecIn axis b f) (n : ℕ) :
    SpecIn axis (fun i => n * b i) (fun x => f x ^ n) := by
  induction n with
  | zero =>
    have h : (fun x => f x ^ 0) = fun _ : G => (1 : ℂ) := funext fun x => pow_zero _
    rw [h]
    exact specIn_one.mono fun i => by simp
  | succ n ih =>
    have h : (fun x => f x ^ (n + 1)) = fun x => f x ^ n * f x := funext fun x => pow_succ _ _
    rw [h]
    refine (ih.mul hf).mono fun i => ?_
    show n * b i + b i ≤ (n + 1) * b i
    exact le_of_eq (by ring)

lemma SpecIn.prod {ι : Type*} (s : Finset ι) (b : ι → Fin d → ℕ) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, SpecIn axis (b i) (f i)) :
    SpecIn axis (∑ i ∈ s, b i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty]
    exact specIn_one
  | insert a s ha ih =>
    have h : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => prod_insert ha
    rw [h, sum_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma SpecIn.conj {b : Fin d → ℕ} {f : G → ℂ} (hf : SpecIn axis b f) :
    SpecIn axis b (fun x => conj (f x)) := by
  obtain ⟨ι, inst, c, k, hk, hf⟩ := hf
  refine ⟨ι, inst, fun j => conj (c j), fun j => -k j, fun j => ?_, fun x => ?_⟩
  · have h1 := (mem_idxBox_iff b (k j)).1 (hk j)
    rw [mem_idxBox_iff]
    intro i
    have h2 := h1 i
    show -(b i : ℤ) ≤ -k j i ∧ -k j i ≤ (b i : ℤ)
    constructor <;> omega
  · dsimp only
    rw [hf x, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, axSum_neg, AddChar.neg_apply, AddChar.map_neg_eq_conj]

/-- The normalized geometric sum `(1/L) ∑_{j<L} γ_i(x)^j` has spectrum in the box `(L - 1) e_i`. -/
lemma specIn_geom (axis : Fin d → AddChar G ℂ) (i : Fin d) (L : ℕ) :
    SpecIn axis (Pi.single i (L - 1)) (fun x => (L : ℂ)⁻¹ * ∑ j ∈ range L, (axis i x) ^ j) := by
  classical
  refine ⟨Fin L, inferInstance, fun _ => (L : ℂ)⁻¹, fun j => Pi.single i ((j : ℕ) : ℤ), fun j => ?_,
    fun x => ?_⟩
  · rw [mem_idxBox_iff]
    intro i'
    dsimp only
    by_cases h : i' = i
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
      have hj := j.2
      constructor <;> omega
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      simp
  · dsimp only
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (L : ℂ)⁻¹ * (axis i x) ^ j) L]
    refine sum_congr rfl fun j _ => ?_
    rw [axSum_single, natCast_zsmul, AddChar.nsmul_apply]

/-- If `f` has spectrum in the box `b`, its Fourier transform vanishes outside `intBox axis b`. -/
lemma SpecIn.ftC_eq_zero {b : Fin d → ℕ} {f : G → ℂ} (hf : SpecIn axis b f) {γ : AddChar G ℂ}
    (hγ : γ ∉ intBox axis b) : ftC f γ = 0 := by
  obtain ⟨ι, inst, c, k, hk, hf⟩ := hf
  unfold ftC
  have h1 : ∀ x, f x * conj (γ x) = ∑ j, c j * ((axSum axis (k j)) x * conj (γ x)) := by
    intro x
    rw [hf x, Finset.sum_mul]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [Finset.expect_congr rfl fun x _ => h1 x, Finset.expect_sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_expect, LeanProofs.FinAnalysis.expect_char_mul_conj, if_neg, mul_zero]
  intro h
  exact hγ ((mem_intBox_iff axis b γ).2 ⟨k j, hk j, h⟩)

/-- The integer box sits inside the dual box with real half-widths `W` when `b_i ≤ W_i`. -/
lemma intBox_subset_dualBox (axis : Fin d → AddChar G ℂ) {b : Fin d → ℕ} {W : Fin d → ℝ}
    (h : ∀ i, (b i : ℝ) ≤ W i) : intBox axis b ⊆ dualBox axis W := by
  intro a ha
  obtain ⟨k, hk, rfl⟩ := (mem_intBox_iff axis b a).1 ha
  have h1 := (mem_idxBox_iff b k).1 hk
  rw [mem_dualBox_iff]
  refine ⟨k, fun i => ?_, rfl⟩
  have h2 : (b i : ℤ) ≤ ⌊W i⌋ := Int.le_floor.2 (by exact_mod_cast h i)
  have h3 := h1 i
  constructor <;> omega

end Spec

end LeanProofs.E142.ReplicaPermutation
