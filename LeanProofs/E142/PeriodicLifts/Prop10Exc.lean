import LeanProofs.E142.PeriodicLifts.Prop10Key

/-!
# periodic-lifts, Proposition 10: the exceptional case `(k, D, t, r) = (15, 8, 1, 4)`

Block sizes `3, 4, 4, 4`; two blocks of size four carry a nonzero element of the space, so their ninth-difference
vectors are proportional, which `tuples_eq_of_cross` (the kernel check) excludes.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset P10Data

/-! ### The exceptional case `(k, D, r, s) = (15, 8, 4, 3)` -/

theorem fwdDiff9_eq (y : ℕ → ℚ) (i : ℕ) :
    (fwdDiff 1)^[9] y i = ∑ j ∈ range 10, (coefAt j : ℚ) * y (i + j) := by
  rw [fwdDiff_iter_apply_eq_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [coefAt_eq j (mem_range.1 hj), zsmul_eq_mul]

theorem no_exception (π : Finpartition (univ : Finset (Fin 15))) (hr : π.parts.card = 4)
    (hs : Module.finrank ℚ (blockSpace 15 8 π) = 3) : False := by
  classical
  -- any two blocks have total size at most `8`
  have h2 : ∀ P₁ ∈ π.parts, ∀ P₂ ∈ π.parts, P₁ ≠ P₂ → P₁.card + P₂.card ≤ 8 := by
    intro P₁ h₁ P₂ h₂ hne
    have := sum_card_le_of_card_lt (D := 8) π {P₁, P₂} (insert_subset h₁ (singleton_subset_iff.2 h₂))
      (by rw [hs, card_pair hne]; norm_num)
    rwa [sum_pair hne] at this
  have hsum : ∑ P ∈ π.parts, P.card = 15 := by rw [π.sum_card_parts]; simp
  -- two distinct blocks of size four
  obtain ⟨S₁, hS₁, S₂, hS₂, hne, hc₁, hc₂⟩ : ∃ S₁ ∈ π.parts, ∃ S₂ ∈ π.parts, S₁ ≠ S₂ ∧
      S₁.card = 4 ∧ S₂.card = 4 := by
    obtain ⟨A, T, hAT, hins, hT⟩ := card_eq_succ.1 hr
    obtain ⟨B, C, E, hBC, hBE, hCE, rfl⟩ := card_eq_three.1 hT
    have hA : A ∈ π.parts := hins ▸ mem_insert_self _ _
    have hB : B ∈ π.parts := hins ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hC : C ∈ π.parts := hins ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    have hE : E ∈ π.parts :=
      hins ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hAB : A ≠ B := fun h => hAT (h ▸ mem_insert_self _ _)
    have hAC : A ≠ C := fun h => hAT (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hAE : A ≠ E := fun h => hAT (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hs4 : A.card + B.card + C.card + E.card = 15 := by
      rw [← hins] at hsum
      rw [sum_insert hAT, sum_insert (by simp [hBC, hBE]), sum_insert (by simp [hCE]), sum_singleton] at hsum
      omega
    have := h2 A hA B hB hAB; have := h2 A hA C hC hAC; have := h2 A hA E hE hAE
    have := h2 B hB C hC hBC; have := h2 B hB E hE hBE; have := h2 C hC E hE hCE
    have hcase : (A.card = 4 ∧ B.card = 4) ∨ (A.card = 4 ∧ C.card = 4) ∨ (A.card = 4 ∧ E.card = 4) ∨
        (B.card = 4 ∧ C.card = 4) ∨ (B.card = 4 ∧ E.card = 4) ∨ (C.card = 4 ∧ E.card = 4) := by omega
    rcases hcase with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨A, hA, B, hB, hAB, h, h'⟩
    · exact ⟨A, hA, C, hC, hAC, h, h'⟩
    · exact ⟨A, hA, E, hE, hAE, h, h'⟩
    · exact ⟨B, hB, C, hC, hBC, h, h'⟩
    · exact ⟨B, hB, E, hE, hBE, h, h'⟩
    · exact ⟨C, hC, E, hE, hCE, h, h'⟩
  -- a nonzero element of the space supported on `S₁ ∪ S₂`
  have hQ : (π.parts \ {S₁, S₂}).card < Module.finrank ℚ (blockSpace 15 8 π) := by
    rw [card_sdiff_of_subset (insert_subset hS₁ (singleton_subset_iff.2 hS₂)), card_pair hne, hr, hs]
    norm_num
  obtain ⟨y, hyW, hy0, hyv⟩ := exists_vanishing π _ sdiff_subset hQ
  have hyW' := mem_blockSpace.1 hyW
  have hoff : ∀ i, i ∉ S₁ → i ∉ S₂ → y i = 0 := by
    intro i h₁ h₂
    refine hyv (π.part i) (mem_sdiff.2 ⟨π.part_mem.2 (mem_univ i), ?_⟩) i (π.mem_part (mem_univ i))
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => h₁ (h ▸ π.mem_part (mem_univ i)), fun h => h₂ (h ▸ π.mem_part (mem_univ i))⟩
  obtain ⟨a₁, ha₁⟩ := π.nonempty_of_mem_parts hS₁
  obtain ⟨a₂, ha₂⟩ := π.nonempty_of_mem_parts hS₂
  have hconst : ∀ {S}, S ∈ π.parts → ∀ {a}, a ∈ S → ∀ i ∈ S, y i = y a := fun hS _ ha i hi =>
    hyW'.2 i _ (by rw [π.part_eq_of_mem hS hi, π.part_eq_of_mem hS ha])
  have hdisj : Disjoint S₁ S₂ := π.disjoint hS₁ hS₂ hne
  set α := y a₁
  set β := y a₂
  have hy : ∀ i, y i = (if i ∈ S₁ then α else 0) + (if i ∈ S₂ then β else 0) := by
    intro i
    by_cases h₁ : i ∈ S₁
    · have h₂ : i ∉ S₂ := disjoint_left.1 hdisj h₁
      simp only [h₁, h₂, if_true, if_false, add_zero, hconst hS₁ ha₁ i h₁]; rfl
    · by_cases h₂ : i ∈ S₂
      · simp only [h₁, h₂, if_true, if_false, zero_add, hconst hS₂ ha₂ i h₂]; rfl
      · simp [h₁, h₂, hoff i h₁ h₂]
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h; push Not at h
    exact hy0 (funext fun i => by rw [hy i, h.1, h.2]; simp)
  -- the tuples of the two blocks
  obtain ⟨t₁, ht₁, hm₁⟩ := exists_tuple S₁ hc₁
  obtain ⟨t₂, ht₂, hm₂⟩ := exists_tuple S₂ hc₂
  -- the linear relation `α c(S₁) + β c(S₂) = 0`
  have hrel : ∀ i < 6, α * (centAux t₁ i 10 : ℚ) + β * (centAux t₂ i 10 : ℚ) = 0 := by
    intro i hi
    have h := hyW'.1 i (by omega)
    rw [fwdDiff9_eq] at h
    refine Eq.trans ?_ h
    rw [centAux_eq, centAux_eq]
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hij : i + j < 15 := by have := mem_range.1 hj; omega
    have hext : extend y (i + j) = y ⟨i + j, hij⟩ := by simp [extend, hij]
    rw [hext, hy]
    have e₁ := hm₁ ⟨i + j, hij⟩
    have e₂ := hm₂ ⟨i + j, hij⟩
    simp only at e₁ e₂
    by_cases h₁ : i + j ∈ t₁ <;> by_cases h₂ : i + j ∈ t₂ <;> simp [h₁, h₂, e₁, e₂] <;> ring
  -- both vectors are nonzero, hence cross-proportional
  have hnz : ∀ t ∈ tuples4, ∃ i < 6, centAux t i 10 ≠ 0 := by
    intro t ht
    have hok := List.all_eq_true.1 tuples4_ok t ht
    simp only [ok4, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    by_contra h; push Not at h
    exact hok.1 (firstNZL_eq_zero _ fun i hi => by
      rw [length_centL] at hi; rw [centL_getD _ hi]; exact h i hi)
  have hα : α ≠ 0 := by
    intro hα0
    have hβ : β ≠ 0 := hαβ.resolve_left (by simpa using hα0)
    obtain ⟨i, hi, hne'⟩ := hnz t₂ ht₂
    have := hrel i hi
    rw [hα0, zero_mul, zero_add] at this
    exact hne' (by exact_mod_cast (mul_eq_zero.1 this).resolve_left hβ)
  have hβ : β ≠ 0 := by
    intro hβ0
    obtain ⟨i, hi, hne'⟩ := hnz t₁ ht₁
    have := hrel i hi
    rw [hβ0, zero_mul, add_zero] at this
    exact hne' (by exact_mod_cast (mul_eq_zero.1 this).resolve_left hα)
  have hcr : ∀ i j, i < 6 → j < 6 →
      centAux t₁ i 10 * centAux t₂ j 10 = centAux t₁ j 10 * centAux t₂ i 10 := by
    intro i j hi hj
    have hi' := hrel i hi
    have hj' := hrel j hj
    have : ((centAux t₁ i 10 * centAux t₂ j 10 : ℤ) : ℚ) = ((centAux t₁ j 10 * centAux t₂ i 10 : ℤ) : ℚ) := by
      push_cast
      have e₁ : (centAux t₂ i 10 : ℚ) = -(α / β) * centAux t₁ i 10 := by
        field_simp; linear_combination hi'
      have e₂ : (centAux t₂ j 10 : ℚ) = -(α / β) * centAux t₁ j 10 := by
        field_simp; linear_combination hj'
      rw [e₁, e₂]; ring
    exact_mod_cast this
  have ht := tuples_eq_of_cross ht₁ ht₂ hcr
  subst ht
  exact hne (Finset.ext fun x => by rw [hm₁, hm₂])

end LeanProofs.E142.PeriodicLifts
