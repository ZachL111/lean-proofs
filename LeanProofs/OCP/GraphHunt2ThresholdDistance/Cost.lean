import LeanProofs.OCP.GraphHunt2ThresholdDistance.Threshold

/-! # The cost of a realized threshold list as a pair sum (Theorem 2, additive formula) -/

namespace LeanProofs.OCP.GraphHunt2ThresholdDistance

open Finset

/-- Pair-sum form of `Σ_k f_k · deg k`. -/
theorem sum_mul_nb (A : ℕ → ℕ → Bool) (hsym : ∀ i j, A i j = A j i) (hirr : ∀ i, A i i = false)
    (n : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ range n, f k * (nb A n k : ℤ) =
      ∑ i ∈ range n, ∑ j ∈ range n, (if i < j ∧ A i j = true then f i + f j else 0) := by
  have h1 : ∀ k, f k * (nb A n k : ℤ) = ∑ v ∈ range n, (if A k v = true then f k else 0) := by
    intro k
    rw [nb_eq_sum, Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro v _
    split_ifs <;> simp
  simp_rw [h1]
  have h2 : ∀ k v, (if A k v = true then f k else 0) =
      (if k < v ∧ A k v = true then f k else 0) + (if v < k ∧ A v k = true then f k else 0) := by
    intro k v
    rcases lt_trichotomy k v with h | rfl | h
    · simp [h, h.not_gt, hsym v k]
    · simp [hirr]
    · simp [h, h.not_gt, hsym v k]
  simp_rw [h2, sum_add_distrib]
  rw [sum_comm (f := fun k v => if v < k ∧ A v k = true then f k else 0), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp_all

/-- The cost of a realized threshold list. -/
theorem cost_eq (A : ℕ → ℕ → Bool) (hsym : ∀ i j, A i j = A j i) (hirr : ∀ i, A i i = false)
    (n : ℕ) (hid : ∑ k ∈ range n, nb A n k ^ 2 = 2 * ∑ k ∈ range n, k * nb A n k) (d : ℕ → ℤ) :
    ∑ k ∈ range n, (d k - nb A n k) ^ 2 =
      ∑ k ∈ range n, d k ^ 2 -
        2 * ∑ i ∈ range n, ∑ j ∈ range n,
          (if i < j ∧ A i j = true then (d i - i) + (d j - j) else 0) := by
  rw [← sum_mul_nb A hsym hirr n (fun k => d k - k)]
  have hid' : ∑ k ∈ range n, (nb A n k : ℤ) ^ 2 = 2 * ∑ k ∈ range n, (k : ℤ) * nb A n k := by
    exact_mod_cast hid
  have e : ∀ k, (d k - nb A n k) ^ 2 = d k ^ 2 - 2 * ((d k - k) * nb A n k) +
      ((nb A n k : ℤ) ^ 2 - 2 * ((k : ℤ) * nb A n k)) := fun k => by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hid']
  ring

/-- Termwise bound for the pair sum. -/
theorem pair_le (A : ℕ → ℕ → Bool) (n : ℕ) (b : ℕ → ℤ) :
    ∑ i ∈ range n, ∑ j ∈ range n, (if i < j ∧ A i j = true then b i + b j else 0) ≤
      ∑ i ∈ range n, ∑ j ∈ range n, (if i < j then max (b i + b j) 0 else 0) := by
  apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
  split_ifs with h1 h2 h2
  · exact le_max_left _ _
  · exact absurd h1.1 h2
  · exact le_max_right _ _
  · exact le_rfl

theorem pair_eq_iff (A : ℕ → ℕ → Bool) (n : ℕ) (b : ℕ → ℤ) :
    ∑ i ∈ range n, ∑ j ∈ range n, (if i < j ∧ A i j = true then b i + b j else 0) =
      ∑ i ∈ range n, ∑ j ∈ range n, (if i < j then max (b i + b j) 0 else 0) ↔
    ∀ i < n, ∀ j < n, i < j → (0 < b i + b j → A i j = true) ∧ (A i j = true → 0 ≤ b i + b j) := by
  rw [← sum_product', ← sum_product']
  rw [sum_eq_sum_iff_of_le]
  · constructor
    · intro h i hi j hj hij
      have := h (i, j) (mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩)
      simp only [hij, true_and, ↓reduceIte] at this
      constructor
      · intro hpos
        by_contra hA
        simp only [hA, Bool.false_eq_true, ↓reduceIte] at this
        have := le_max_left (b i + b j) 0
        omega
      · intro hA
        simp only [hA, ↓reduceIte] at this
        have := le_max_right (b i + b j) 0
        omega
    · rintro h ⟨i, j⟩ hp
      obtain ⟨hi, hj⟩ := mem_product.1 hp
      simp only
      by_cases hij : i < j
      · obtain ⟨h1, h2⟩ := h i (mem_range.1 hi) j (mem_range.1 hj) hij
        simp only [hij, true_and, ↓reduceIte]
        by_cases hA : A i j = true
        · simp only [hA, ↓reduceIte]
          exact (max_eq_left (h2 hA)).symm
        · simp only [hA, Bool.false_eq_true, ↓reduceIte]
          have : b i + b j ≤ 0 := by
            by_contra hc
            exact hA (h1 (by omega))
          exact (max_eq_right this).symm
      · simp [hij]
  · rintro ⟨i, j⟩ _
    simp only
    split_ifs with h1 h2 h2
    · exact le_max_left _ _
    · exact absurd h1.1 h2
    · exact le_max_right _ _
    · exact le_rfl

theorem sqDist_cons (a b : ℕ) (l l' : List ℕ) :
    sqDist (a :: l) (b :: l') = ((a : ℤ) - b).natAbs ^ 2 + sqDist l l' := by
  simp [sqDist]

/-- `sqDist` of two `ofFn` lists. -/
theorem sqDist_ofFn : ∀ (n : ℕ) (f g : Fin n → ℕ),
    (sqDist (List.ofFn f) (List.ofFn g) : ℤ) = ∑ k : Fin n, ((f k : ℤ) - g k) ^ 2 := by
  intro n
  induction n with
  | zero => intro f g; simp [sqDist]
  | succ n ih =>
    intro f g
    have := ih (fun k => f k.succ) (fun k => g k.succ)
    rw [List.ofFn_succ, List.ofFn_succ, sqDist_cons, Nat.cast_add, this, Fin.sum_univ_succ]
    simp

/-- Degrees of an edge set of ordered pairs, as a neighbor count. -/
theorem degE_eq_nb {n : ℕ} (E : Finset (Fin n × Fin n)) (A : ℕ → ℕ → Bool)
    (hsym : ∀ i j, A i j = A j i) (hirr : ∀ i, A i i = false)
    (hE : ∀ i j : Fin n, (i, j) ∈ E ↔ i < j ∧ A i j = true) (k : Fin n) :
    (E.filter fun p => p.1 = k ∨ p.2 = k).card = nb A n k := by
  classical
  have hf : E.filter (fun p => p.1 = k ∨ p.2 = k) = univ.filter (fun p => p ∈ E ∧ (p.1 = k ∨ p.2 = k)) := by
    ext p; simp
  rw [hf, card_filter, ← univ_product_univ, sum_product]
  have e : ∀ i j : Fin n, (if (i, j) ∈ E ∧ ((i, j).1 = k ∨ (i, j).2 = k) then 1 else 0) =
      (if i = k then (if k < j ∧ A k j = true then 1 else 0) else 0) +
      (if j = k then (if i < k ∧ A i k = true then 1 else 0) else 0) := by
    intro i j
    simp only [hE]
    by_cases hij : i < j
    · by_cases hik : i = k
      · subst hik; simp [hij, hij.ne]
      · by_cases hjk : j = k
        · subst hjk; simp [hik]
        · simp [hik, hjk]
    · have h1 : ¬ (i < j ∧ A i j = true) := fun h => hij h.1
      simp only [h1, false_and, ↓reduceIte]
      split_ifs <;> simp_all
  simp_rw [e, sum_add_distrib]
  rw [sum_comm (f := fun i j => if j = k then (if i < k ∧ A i k = true then 1 else 0) else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [nb_eq_sum, ← Fin.sum_univ_eq_sum_range (fun v => if A k v = true then 1 else 0), ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rcases lt_trichotomy k v with h | rfl | h
  · simp [h, h.not_gt, Fin.lt_def.1 h]
  · simp [hirr]
  · simp [h, h.not_gt, hsym v k]

end LeanProofs.OCP.GraphHunt2ThresholdDistance
