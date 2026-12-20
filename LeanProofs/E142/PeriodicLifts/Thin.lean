import LeanProofs.E142.PeriodicLifts.Statements

/-!
# periodic-lifts, Section 7: linear algebra of equality patterns

Facts about `blockSpace k D π` (the rational sequences of degree `≤ D` constant on the blocks of `π`) used by
Lemma 9 and Proposition 10.

* `card_zeros_le`: a nonzero sequence of degree `≤ D` has at most `D` zeros among its `k` positions (the "root
  bound" of the proof of Proposition 10).
* `exists_coord_set`: a subspace of `ℚ^k` of dimension `s` is determined by at most `s` coordinates ("some `s`
  coordinates determine every element of the space", proof of Lemma 9).
* `sum_card_le_of_card_lt`: fewer than `s` blocks have total size at most `D` (a nonzero element of the space
  vanishes on them).
* `two_le_finrank_of_mem`: a nonconstant element of the space forces `s ≥ 2`.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset Polynomial

theorem mem_blockSpace {k D : ℕ} {π : Finpartition (univ : Finset (Fin k))} {y : Fin k → ℚ} :
    y ∈ blockSpace k D π ↔ DegLE k D (extend y) ∧ ∀ i j, π.part i = π.part j → y i = y j := Iff.rfl

/-- `DegLE` only depends on the positions `< k`. -/
theorem degLE_congr {G : Type*} [AddCommGroup G] {k D : ℕ} {x y : ℕ → G} (h : ∀ i < k, x i = y i) :
    DegLE k D x ↔ DegLE k D y := by
  unfold DegLE
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [fwdDiff_iter_congr (fun j hj => h (i + j) (by omega))]

theorem degLE_ratCast_iff {k D : ℕ} {y : ℕ → ℚ} : DegLE k D (fun i => (y i : ℝ)) ↔ DegLE k D y := by
  unfold DegLE
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  have h := fwdDiff_iter_map (Rat.castHom ℝ).toAddMonoidHom y (D + 1) i
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Rat.coe_castHom] at h
  rw [h, Rat.cast_eq_zero]

/-- The root bound: a nonzero length-`k` sequence of degree `≤ D` has at most `D` zeros. -/
theorem card_zeros_le {k D : ℕ} {y : Fin k → ℚ} (hy : DegLE k D (extend y)) (hne : y ≠ 0) :
    (univ.filter (fun i => y i = 0)).card ≤ D := by
  have hR : DegLE k D (fun i => ((extend y i : ℚ) : ℝ)) := degLE_ratCast_iff.2 hy
  obtain ⟨P, hP, hPx⟩ := degLE_iff_exists_poly.1 hR
  have hval : ∀ i : Fin k, ((y i : ℚ) : ℝ) = P.eval ((i : ℕ) : ℝ) := by
    intro i
    have := hPx i i.2
    simpa [extend, i.2] using this
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hne; funext i
    have := hval i
    simpa using this
  set Z : Finset ℝ := (univ.filter (fun i => y i = 0)).image (fun i : Fin k => ((i : ℕ) : ℝ)) with hZdef
  have hZ : Z.card = (univ.filter (fun i => y i = 0)).card := by
    refine card_image_of_injective _ ?_
    intro a b h
    have h' : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := h
    exact Fin.ext (by exact_mod_cast h')
  rw [← hZ]
  refine (card_le_degree_of_subset_roots ?_).trans hP
  intro z hz
  have hz' : z ∈ Z := hz
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hz'
  rw [mem_roots hP0, IsRoot, ← hval i, (mem_filter.1 hi).2, Rat.cast_zero]

/-- A subspace of `ℚ^k` is determined by at most `dim` coordinates. -/
theorem exists_coord_set {k : ℕ} (W : Submodule ℚ (Fin k → ℚ)) :
    ∃ I : Finset (Fin k), I.card ≤ Module.finrank ℚ W ∧ ∀ w ∈ W, (∀ i ∈ I, w i = 0) → w = 0 := by
  classical
  set S := (univ : Finset (Finset (Fin k))).filter
    (fun I => ∀ w ∈ W, (∀ i ∈ I, w i = 0) → w = 0) with hSdef
  have hS : S.Nonempty :=
    ⟨univ, mem_filter.2 ⟨mem_univ _, fun w _ h => funext fun i => h i (mem_univ i)⟩⟩
  obtain ⟨I, hI, hmin⟩ := S.exists_min_image Finset.card hS
  have hIsep := (mem_filter.1 hI).2
  refine ⟨I, ?_, hIsep⟩
  have hw : ∀ i : I, ∃ w ∈ W, (∀ j ∈ I.erase i, w j = 0) ∧ w i ≠ 0 := by
    rintro ⟨i, hi⟩
    by_contra hcon
    push Not at hcon
    have hmem : I.erase i ∈ S := mem_filter.2 ⟨mem_univ _, fun w hw h => hIsep w hw (fun j hj => by
      by_cases hji : j = i
      · subst hji; exact hcon w hw h
      · exact h j (mem_erase.2 ⟨hji, hj⟩))⟩
    have h1 := hmin _ hmem
    have h2 := card_erase_lt_of_mem hi
    omega
  choose w hwW hw0 hwi using hw
  let f : I → W := fun i => ⟨w i, hwW i⟩
  have hli : LinearIndependent ℚ f := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congrArg (fun v : W => (v : Fin k → ℚ) (i : Fin k)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply, f] at h
    rw [Finset.sum_eq_single i] at h
    · exact (mul_eq_zero.1 h).resolve_right (hwi i)
    · intro j _ hji
      rw [hw0 j i (mem_erase.2 ⟨fun h' => hji (Subtype.ext h'.symm), i.2⟩), mul_zero]
    · intro h'; exact absurd hi h'
  have := hli.fintype_card_le_finrank
  simpa using this

/-- Fewer than `dim (blockSpace k D π)` blocks have total size at most `D`. -/
theorem sum_card_le_of_card_lt {k D : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    (Q : Finset (Finset (Fin k))) (hQ : Q ⊆ π.parts)
    (hcard : Q.card < Module.finrank ℚ (blockSpace k D π)) :
    ∑ P ∈ Q, P.card ≤ D := by
  classical
  have hrep : ∀ P ∈ Q, ∃ i, i ∈ P := fun P hP => π.nonempty_of_mem_parts (hQ hP)
  choose rep hrep using hrep
  let ev : blockSpace k D π →ₗ[ℚ] (Q → ℚ) :=
    { toFun := fun y P => (y : Fin k → ℚ) (rep P.1 P.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin : Module.finrank ℚ (Q → ℚ) < Module.finrank ℚ (blockSpace k D π) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hcard
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := ev) hfin
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hyW := (mem_blockSpace.1 y.2)
  have hvan : ∀ P ∈ Q, ∀ i ∈ P, (y : Fin k → ℚ) i = 0 := by
    intro P hP i hi
    have h1 : (y : Fin k → ℚ) (rep P hP) = 0 := congrFun (LinearMap.mem_ker.1 hy) ⟨P, hP⟩
    have hpart : π.part i = π.part (rep P hP) := by
      rw [π.part_eq_of_mem (hQ hP) hi, π.part_eq_of_mem (hQ hP) (hrep P hP)]
    rw [hyW.2 i (rep P hP) hpart, h1]
  have hzeros := card_zeros_le hyW.1 (fun h => hy0 (Subtype.ext h))
  have hdisj : (Q : Set (Finset (Fin k))).PairwiseDisjoint id :=
    π.disjoint.subset (by exact_mod_cast hQ)
  calc ∑ P ∈ Q, P.card = (Q.biUnion id).card := (card_biUnion hdisj).symm
    _ ≤ (univ.filter fun i => (y : Fin k → ℚ) i = 0).card := by
        refine card_le_card fun i hi => ?_
        obtain ⟨P, hP, hiP⟩ := mem_biUnion.1 hi
        exact mem_filter.2 ⟨mem_univ _, hvan P hP i hiP⟩
    _ ≤ D := hzeros

/-- A nonconstant element of `blockSpace k D π` forces dimension at least two (it is independent of the
constants). -/
theorem two_le_finrank_of_mem {k D : ℕ} {π : Finpartition (univ : Finset (Fin k))} {y : Fin k → ℚ}
    (hy : y ∈ blockSpace k D π) {i j : Fin k} (hij : y i ≠ y j) :
    2 ≤ Module.finrank ℚ (blockSpace k D π) := by
  have hc : (fun _ => (1 : ℚ)) ∈ blockSpace k D π := by
    refine mem_blockSpace.2 ⟨?_, fun _ _ _ => rfl⟩
    rw [degLE_congr (y := fun _ => (1 : ℚ)) (fun n hn => by simp [extend, hn])]
    exact degLE_const k D 1
  have hli : LinearIndependent ℚ ![(⟨_, hc⟩ : blockSpace k D π), ⟨y, hy⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := congrArg (fun v : blockSpace k D π => (v : Fin k → ℚ)) hst
    have hi := congrFun h i
    have hj := congrFun h j
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, Submodule.coe_zero, Pi.zero_apply] at hi hj
    have ht : t = 0 := by
      have : t * (y i - y j) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hij)
    subst ht
    refine ⟨by linarith, rfl⟩
  have := hli.fintype_card_le_finrank
  simpa using this

end LeanProofs.E142.PeriodicLifts
