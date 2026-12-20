import LeanProofs.E142.PeriodicLifts.Thin

/-!
# periodic-lifts, Lemma 9: counting tools

The random set of the paper ("retain each of the `H` integers independently with probability `p`") is replaced by
the uniform average over the `m`-element subsets of `[0, H)`. The only probabilistic input is then

* `card_superset_le`: the number of `m`-subsets of `[0,H)` containing a fixed `t`-set `T` is at most
  `C(H,m) (m/H)^t` (the survival probability of `T` is `(m)_t/(H)_t ≤ (m/H)^t`),

and the kernel partition of a sequence (`kerP`): its blocks are the fibres of the sequence.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset

/-! ### Survival of a fixed set in a uniform `m`-subset -/

theorem card_filter_superset {S T : Finset ℕ} (hT : T ⊆ S) {m : ℕ} (hm : T.card ≤ m) :
    ((S.powersetCard m).filter (fun X => T ⊆ X)).card = (S.card - T.card).choose (m - T.card) := by
  rw [← card_sdiff_of_subset hT, ← card_powersetCard]
  refine card_nbij' (fun X => X \ T) (fun Y => Y ∪ T) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_coe, mem_filter, mem_powersetCard] at hX ⊢
    refine ⟨sdiff_subset_sdiff hX.1.1 le_rfl, ?_⟩
    rw [card_sdiff_of_subset hX.2, hX.1.2]
  · intro Y hY
    simp only [mem_coe, mem_filter, mem_powersetCard] at hY ⊢
    refine ⟨⟨union_subset (hY.1.trans sdiff_subset) hT, ?_⟩, subset_union_right⟩
    have hdisj : Disjoint Y T := by
      rw [disjoint_left]; intro a ha haT
      exact (mem_sdiff.1 (hY.1 ha)).2 haT
    rw [card_union_of_disjoint hdisj, hY.2]; omega
  · intro X hX
    simp only [mem_coe, mem_filter, mem_powersetCard] at hX
    show X \ T ∪ T = X
    exact sdiff_union_of_subset hX.2
  · intro Y hY
    simp only [mem_coe, mem_powersetCard] at hY
    show (Y ∪ T) \ T = Y
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint]
    rw [disjoint_left]; intro a ha haT
    exact (mem_sdiff.1 (hY.1 ha)).2 haT

theorem card_filter_superset_eq_zero {S T : Finset ℕ} {m : ℕ} (hm : m < T.card) :
    ((S.powersetCard m).filter (fun X => T ⊆ X)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro X hX hTX
  have := card_le_card hTX
  rw [(mem_powersetCard.1 hX).2] at this
  omega

theorem descFactorial_mul_pow_le {m H : ℕ} (hmH : m ≤ H) (t : ℕ) :
    m.descFactorial t * H ^ t ≤ H.descFactorial t * m ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (m - t) * H ≤ (H - t) * m := by
      rcases Nat.lt_or_ge m t with h | h
      · rw [Nat.sub_eq_zero_of_le h.le]; simp
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
        obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hmH
        rw [show t + u - t = u by omega, show t + u + w - t = u + w by omega]
        nlinarith
    calc (m - t) * m.descFactorial t * (H ^ t * H)
        = (m.descFactorial t * H ^ t) * ((m - t) * H) := by ring
      _ ≤ (H.descFactorial t * m ^ t) * ((H - t) * m) := Nat.mul_le_mul ih h1
      _ = (H - t) * H.descFactorial t * (m ^ t * m) := by ring

/-- The number of `m`-subsets of `[0,H)` containing a fixed `t`-subset is at most `C(H,m) (m/H)^t`. -/
theorem card_superset_le {H m : ℕ} (hH : 1 ≤ H) (hmH : m ≤ H) {T : Finset ℕ} (hT : T ⊆ range H) :
    ((((range H).powersetCard m).filter (fun X => T ⊆ X)).card : ℝ) ≤
      (H.choose m : ℝ) * ((m : ℝ) / H) ^ T.card := by
  set t := T.card with ht
  rcases Nat.lt_or_ge m t with hmt | hmt
  · rw [card_filter_superset_eq_zero hmt, Nat.cast_zero]; positivity
  rw [card_filter_superset hT hmt, card_range]
  have hkey := Nat.choose_mul (n := H) (k := m) (s := t) hmt
  have htH : t ≤ H := hmt.trans hmH
  have hpos : (0 : ℝ) < H.choose t := by exact_mod_cast Nat.choose_pos htH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hdesc := descFactorial_mul_pow_le hmH t
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hdesc' : (m.choose t : ℝ) * (H : ℝ) ^ t ≤ (H.choose t : ℝ) * (m : ℝ) ^ t := by
    have : t.factorial * (m.choose t * H ^ t) ≤ t.factorial * (H.choose t * m ^ t) := by
      calc t.factorial * (m.choose t * H ^ t) = t.factorial * m.choose t * H ^ t := by ring
        _ ≤ t.factorial * H.choose t * m ^ t := hdesc
        _ = t.factorial * (H.choose t * m ^ t) := by ring
    have := Nat.le_of_mul_le_mul_left this (Nat.factorial_pos t)
    exact_mod_cast this
  have hkey' : ((H - t).choose (m - t) : ℝ) * H.choose t = H.choose m * m.choose t := by
    rw [mul_comm]; exact_mod_cast hkey.symm
  rw [div_pow]
  have hHt : (0 : ℝ) < (H : ℝ) ^ t := by positivity
  rw [mul_div_assoc', le_div_iff₀ hHt]
  have : ((H - t).choose (m - t) : ℝ) * (H : ℝ) ^ t * H.choose t ≤ H.choose m * m ^ t * H.choose t := by
    calc ((H - t).choose (m - t) : ℝ) * (H : ℝ) ^ t * H.choose t
        = (H.choose m : ℝ) * (m.choose t * (H : ℝ) ^ t) := by linear_combination (H : ℝ) ^ t * hkey'
      _ ≤ (H.choose m : ℝ) * (H.choose t * (m : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left hdesc' (by positivity)
      _ = H.choose m * m ^ t * H.choose t := by ring
  exact le_of_mul_le_mul_right this hpos

/-! ### The kernel partition of a sequence -/

/-- The partition of the positions into the fibres of `a`. -/
noncomputable def kerP {k : ℕ} (a : Fin k → ℕ) : Finpartition (univ : Finset (Fin k)) := by
  classical exact Finpartition.ofSetoid (Setoid.ker a)

theorem kerP_part_eq_iff {k : ℕ} (a : Fin k → ℕ) (i j : Fin k) :
    (kerP a).part i = (kerP a).part j ↔ a i = a j := by
  classical
  unfold kerP
  constructor
  · intro h
    have hj : j ∈ (Finpartition.ofSetoid (Setoid.ker a)).part j :=
      (Finpartition.ofSetoid (Setoid.ker a)).mem_part (mem_univ j)
    rw [← h, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def] at hj
    exact hj
  · intro h
    have hj : j ∈ (Finpartition.ofSetoid (Setoid.ker a)).part i := by
      rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]; exact h
    exact (((Finpartition.ofSetoid (Setoid.ker a)).mem_part_iff_part_eq_part (mem_univ j)
      (mem_univ i)).1 hj).symm

theorem card_kerP_le {k : ℕ} (a : Fin k → ℕ) : (kerP a).parts.card ≤ (univ.image a).card := by
  classical
  have hsurj : ∀ P ∈ (kerP a).parts, ∃ i, (kerP a).part i = P := by
    intro P hP
    obtain ⟨i, hi⟩ := (kerP a).nonempty_of_mem_parts hP
    exact ⟨i, (kerP a).part_eq_of_mem hP hi⟩
  -- an injection of the parts into the values
  choose rep hrep using hsurj
  refine card_le_card_of_injOn (fun P => if h : P ∈ (kerP a).parts then a (rep P h) else 0) ?_ ?_
  · intro P hP
    simp only [mem_coe] at hP
    simp only [hP, dite_true, coe_image, coe_univ, Set.image_univ, Set.mem_range, exists_apply_eq_apply]
  · intro P hP P' hP' h
    simp only [mem_coe] at hP hP'
    simp only [hP, hP', dite_true] at h
    rw [← hrep P hP, ← hrep P' hP', kerP_part_eq_iff]
    exact h

theorem mem_blockSpace_kerP {k D : ℕ} (a : Fin k → ℕ) (ha : DegLE k D (extend (fun i => (a i : ℚ)))) :
    (fun i => (a i : ℚ)) ∈ blockSpace k D (kerP a) := by
  refine mem_blockSpace.2 ⟨ha, fun i j h => ?_⟩
  rw [(kerP_part_eq_iff a i j).1 h]

end LeanProofs.E142.PeriodicLifts
