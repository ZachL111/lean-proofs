import LeanProofs.E142.PeriodicLifts.ThinCount

/-!
# periodic-lifts, Lemma 9 (lem:thin, page 11): thin sets from equality patterns

The paper retains each integer of `[0,H)` with probability `p = ε H^{-γ}`, bounds the expected number of
surviving nonconstant sequences with equality partition `π` by `ε^r H^{s - γ r} ≤ ε² H^{1-γ}`, and deletes one
element of each. Here the random set is replaced by the uniform average over the `m`-element subsets of `[0,H)`,
`m = ⌊ε H^{1-γ}⌋`, so that the argument is a finite count:

* a nonconstant length-`k` sequence of degree `≤ D` with values in `[0,H)` whose kernel partition `π` has `r`
  blocks survives in at most `C(H,m) (m/H)^r` of the `m`-subsets (`card_superset_le`);
* there are at most `H^s` such sequences with kernel partition `π` (`exists_coord_set`: `s` coordinates determine
  an element of `blockSpace k D π`);
* `H^s (m/H)^r ≤ ε² H^{1-γ}` by the hypothesis `(s-1)/(r-1) ≤ γ` (`key_ineq`);
* some `m`-subset therefore contains at most `#partitions · ε² H^{1-γ}` bad sequences; deleting one element
  of each leaves a free set (`exists_free_subset`).

With `ε = 1/(4 #partitions)` the free set has at least `(ε/4) H^{1-γ}` elements once `ε H^{1-γ} ≥ 2`, and a
singleton suffices below that.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset

/-- The rational vector of a sequence of naturals. -/
def qvec {k : ℕ} (a : Fin k → ℕ) : Fin k → ℚ := fun i => (a i : ℚ)

open Classical in
/-- The nonconstant length-`k` sequences of degree `≤ D` with values in `[0,H)`. -/
noncomputable def badSeqs (k D H : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => range H).filter
    (fun a => DegLE k D (extend (qvec a)) ∧ ∃ i j, a i ≠ a j)

/-- The real inequality behind "expected count at most `ε^r H^{s-γr} ≤ ε² H^{1-γ}`". -/
theorem key_ineq {H ε γ m : ℝ} (hH : 1 ≤ H) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hm0 : 0 ≤ m)
    (hm : m ≤ ε * H ^ (1 - γ)) {r s : ℕ} (hr : 2 ≤ r) (hs : (s : ℝ) - 1 ≤ γ * ((r : ℝ) - 1)) :
    H ^ s * (m / H) ^ r ≤ ε ^ 2 * H ^ (1 - γ) := by
  have hH0 : 0 < H := by linarith
  have h1 : m / H ≤ ε * H ^ (-γ) := by
    rw [div_le_iff₀ hH0, mul_assoc, ← Real.rpow_add_one hH0.ne', show -γ + 1 = 1 - γ by ring]
    exact hm
  have h2 : (m / H) ^ r ≤ ε ^ r * H ^ (-γ * r) := by
    calc (m / H) ^ r ≤ (ε * H ^ (-γ)) ^ r := pow_le_pow_left₀ (div_nonneg hm0 hH0.le) h1 r
      _ = ε ^ r * H ^ (-γ * r) := by
        rw [mul_pow, ← Real.rpow_natCast (H ^ (-γ)) r, ← Real.rpow_mul hH0.le]
  have h3 : ε ^ r ≤ ε ^ 2 := pow_le_pow_of_le_one hε0 hε1 hr
  have h4 : H ^ ((s : ℝ) + -γ * r) ≤ H ^ (1 - γ) :=
    Real.rpow_le_rpow_of_exponent_le hH (by nlinarith)
  calc H ^ s * (m / H) ^ r ≤ H ^ s * (ε ^ r * H ^ (-γ * r)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ε ^ r * H ^ ((s : ℝ) + -γ * r) := by
        rw [Real.rpow_add hH0, Real.rpow_natCast]; ring
    _ ≤ ε ^ 2 * H ^ (1 - γ) := mul_le_mul h3 h4 (by positivity) (by positivity)

theorem degLE_qvec_of_int {k D : ℕ} {b : ℕ → ℕ} (hb : DegLE k D (fun i => (b i : ℤ))) :
    DegLE k D (extend (qvec (fun j : Fin k => b j))) := by
  have hq : DegLE k D (fun i => ((b i : ℤ) : ℚ)) := by
    intro i hi
    have h := fwdDiff_iter_map (Int.castAddHom ℚ) (fun j => (b j : ℤ)) (D + 1) i
    simp only [Int.coe_castAddHom] at h
    rw [h, hb i hi, Int.cast_zero]
  refine (degLE_congr fun n hn => ?_).1 hq
  simp [extend, qvec, hn]

/-- The counting core of Lemma 9. -/
theorem exists_free_subset {k D : ℕ} {γ : ℝ} (hk : 2 ≤ k) (hthin : ThinHyp k D γ) {H m : ℕ} (hH : 1 ≤ H)
    (hmH : m ≤ H) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hm : (m : ℝ) ≤ ε * (H : ℝ) ^ (1 - γ)) :
    ∃ A : Finset ℕ, A ⊆ range H ∧ DegFree k D (A : Set ℕ) ∧
      (m : ℝ) - (Fintype.card (Finpartition (univ : Finset (Fin k))) : ℝ) * (ε ^ 2 * (H : ℝ) ^ (1 - γ))
        ≤ A.card := by
  classical
  set Bad := badSeqs k D H with hBad
  set Xs := (range H).powersetCard m with hXs
  set NP := Fintype.card (Finpartition (univ : Finset (Fin k))) with hNP
  set E : ℝ := (NP : ℝ) * (ε ^ 2 * (H : ℝ) ^ (1 - γ)) with hE
  set q : ℝ := (m : ℝ) / H with hq
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; exact_mod_cast hmH
  have hmem : ∀ a ∈ Bad, (∀ i, a i ∈ range H) ∧ DegLE k D (extend (qvec a)) ∧ ∃ i j, a i ≠ a j := by
    intro a ha
    rw [hBad, badSeqs, mem_filter, Fintype.mem_piFinset] at ha
    exact ⟨ha.1, ha.2⟩
  -- Step A: double counting
  have hA : ∑ X ∈ Xs, ((Bad.filter (fun a => ∀ i, a i ∈ X)).card : ℝ) =
      ∑ a ∈ Bad, ((Xs.filter (fun X => univ.image a ⊆ X)).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun X _ => ?_
    have : (∀ i, a i ∈ X) ↔ univ.image a ⊆ X := by
      constructor
      · intro h v hv; obtain ⟨i, _, rfl⟩ := mem_image.1 hv; exact h i
      · intro h i; exact h (mem_image.2 ⟨i, mem_univ _, rfl⟩)
    simp only [this]
  -- Step B: survival of one sequence
  have hB : ∀ a ∈ Bad, ((Xs.filter (fun X => univ.image a ⊆ X)).card : ℝ) ≤
      (H.choose m : ℝ) * q ^ (kerP a).parts.card := by
    intro a ha
    have hsub : univ.image a ⊆ range H := by
      intro v hv; obtain ⟨i, _, rfl⟩ := mem_image.1 hv; exact (hmem a ha).1 i
    calc ((Xs.filter (fun X => univ.image a ⊆ X)).card : ℝ) ≤ (H.choose m : ℝ) * q ^ (univ.image a).card :=
          card_superset_le hH hmH hsub
      _ ≤ (H.choose m : ℝ) * q ^ (kerP a).parts.card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (card_kerP_le a)) (by positivity)
  -- Step C/D: count by kernel partition
  have hfib : ∀ π ∈ Bad.image kerP,
      ((Bad.filter (fun a => kerP a = π)).card : ℝ) * q ^ π.parts.card ≤ ε ^ 2 * (H : ℝ) ^ (1 - γ) := by
    intro π hπ
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 hπ
    obtain ⟨-, hdeg₀, i₀, j₀, hij₀⟩ := hmem a₀ ha₀
    set π := kerP a₀ with hπdef
    set s := Module.finrank ℚ (blockSpace k D π)
    have hr : 2 ≤ π.parts.card := by
      rw [show 2 ≤ π.parts.card ↔ 1 < π.parts.card from Iff.rfl, Finset.one_lt_card]
      refine ⟨π.part i₀, π.part_mem.2 (mem_univ _), π.part j₀, π.part_mem.2 (mem_univ _), ?_⟩
      rw [Ne, hπdef, kerP_part_eq_iff]; exact hij₀
    have hs2 : 2 ≤ s := two_le_finrank_of_mem (mem_blockSpace_kerP a₀ hdeg₀)
      (i := i₀) (j := j₀) (by simp only [qvec, Ne, Nat.cast_inj] at hij₀ ⊢; exact hij₀)
    have hthin' := hthin π hr hs2
    have hr1 : (0 : ℝ) < (π.parts.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ π.parts.card := by exact_mod_cast hr
      linarith
    have hsγ : (s : ℝ) - 1 ≤ γ * ((π.parts.card : ℝ) - 1) := by
      rwa [div_le_iff₀ hr1] at hthin'
    -- at most `H^s` sequences with this kernel partition
    obtain ⟨I, hIcard, hIsep⟩ := exists_coord_set (blockSpace k D π)
    have hcount : (Bad.filter (fun a => kerP a = π)).card ≤ H ^ s := by
      have h1 : (Bad.filter (fun a => kerP a = π)).card ≤
          (Fintype.piFinset fun _ : I => range H).card := by
        refine card_le_card_of_injOn (fun a i => a i) ?_ ?_
        · intro a ha
          simp only [mem_coe, mem_filter] at ha
          rw [mem_coe, Fintype.mem_piFinset]
          intro i; exact (hmem a ha.1).1 i
        · intro a ha b hb hab
          simp only [mem_coe, mem_filter] at ha hb
          have hamem := mem_blockSpace_kerP a (hmem a ha.1).2.1
          have hbmem := mem_blockSpace_kerP b (hmem b hb.1).2.1
          rw [ha.2] at hamem; rw [hb.2] at hbmem
          have hsub := Submodule.sub_mem _ hamem hbmem
          have hz := hIsep _ hsub (fun i hi => by
            have := congrFun hab ⟨i, hi⟩
            simp only at this
            simp [this])
          funext i
          have := congrFun hz i
          simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
          exact this
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_coe] at h1
      exact h1.trans (Nat.pow_le_pow_right hH hIcard)
    calc ((Bad.filter (fun a => kerP a = π)).card : ℝ) * q ^ π.parts.card
        ≤ (H : ℝ) ^ s * q ^ π.parts.card := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcount
      _ ≤ ε ^ 2 * (H : ℝ) ^ (1 - γ) := key_ineq hHr hε0 hε1 (by positivity) hm hr hsγ
  have hsumBad : ∑ a ∈ Bad, ((Xs.filter (fun X => univ.image a ⊆ X)).card : ℝ) ≤ (H.choose m : ℝ) * E := by
    calc ∑ a ∈ Bad, ((Xs.filter (fun X => univ.image a ⊆ X)).card : ℝ)
        ≤ ∑ a ∈ Bad, (H.choose m : ℝ) * q ^ (kerP a).parts.card := sum_le_sum hB
      _ = (H.choose m : ℝ) * ∑ π ∈ Bad.image kerP, ∑ a ∈ Bad.filter (fun a => kerP a = π),
            q ^ π.parts.card := by
          rw [← mul_sum, sum_fiberwise_of_maps_to' (fun a ha => mem_image_of_mem kerP ha)
            (fun π : Finpartition (univ : Finset (Fin k)) => q ^ π.parts.card)]
      _ ≤ (H.choose m : ℝ) * ∑ π ∈ Bad.image kerP, ε ^ 2 * (H : ℝ) ^ (1 - γ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun π hπ => ?_) (by positivity)
          rw [sum_const, nsmul_eq_mul]; exact hfib π hπ
      _ ≤ (H.choose m : ℝ) * E := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [sum_const, nsmul_eq_mul, hE]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_le_univ _
  -- Step F: a good `m`-subset
  have hXne : Xs.Nonempty := powersetCard_nonempty.2 (by rw [card_range]; exact hmH)
  obtain ⟨X, hX, hXbad⟩ : ∃ X ∈ Xs, ((Bad.filter (fun a => ∀ i, a i ∈ X)).card : ℝ) ≤ E := by
    by_contra hcon
    push Not at hcon
    have hlt := sum_lt_sum_of_nonempty hXne hcon
    rw [sum_const, nsmul_eq_mul, hXs, card_powersetCard, card_range, hA] at hlt
    linarith
  have hXsub : X ⊆ range H := (mem_powersetCard.1 hX).1
  have hXcard : X.card = m := (mem_powersetCard.1 hX).2
  -- Step G: deletion
  set badX := Bad.filter (fun a => ∀ i, a i ∈ X) with hbadX
  set del := badX.image (fun a => a ⟨0, by omega⟩) with hdel
  refine ⟨X \ del, sdiff_subset.trans hXsub, ?_, ?_⟩
  · intro b hb hdeg i hi
    by_contra hne
    have hb' : ∀ j < k, b j ∈ X \ del := fun j hj => by simpa using hb j hj
    set a : Fin k → ℕ := fun j => b j with ha
    have haBad : a ∈ badX := by
      rw [hbadX, mem_filter, hBad, badSeqs, mem_filter, Fintype.mem_piFinset]
      refine ⟨⟨fun j => hXsub (mem_sdiff.1 (hb' j j.2)).1, degLE_qvec_of_int hdeg,
        ⟨i, hi⟩, ⟨0, by omega⟩, ?_⟩, fun j => (mem_sdiff.1 (hb' j j.2)).1⟩
      simp only [a]; exact hne
    have h0 : b 0 ∈ del := mem_image.2 ⟨a, haBad, rfl⟩
    exact (mem_sdiff.1 (hb' 0 (by omega))).2 h0
  · have h1 : X.card ≤ (X \ del).card + del.card := card_le_card_sdiff_add_card
    have h2 : del.card ≤ badX.card := card_image_le
    have h3 : (m : ℝ) ≤ (X \ del).card + badX.card := by
      rw [← hXcard]; exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    linarith

/-- `γ > 0` follows from the hypothesis applied to the partition into singletons. -/
theorem gamma_pos {k D : ℕ} {γ : ℝ} (hD : 1 ≤ D) (hk : 2 ≤ k) (hthin : ThinHyp k D γ) : 0 < γ := by
  classical
  set π : Finpartition (univ : Finset (Fin k)) := ⊥
  set y : Fin k → ℚ := fun i => ((i : ℕ) : ℚ)
  have hpart : ∀ i : Fin k, π.part i = {i} := by
    intro i
    refine π.part_eq_of_mem ?_ (mem_singleton_self i)
    simp [π]
  have hy : y ∈ blockSpace k D π := by
    refine mem_blockSpace.2 ⟨?_, fun i j h => ?_⟩
    · have hR : DegLE k D (fun n : ℕ => (n : ℝ)) :=
        degLE_of_poly (P := Polynomial.X) (Polynomial.natDegree_X_le.trans hD) (fun i _ => by simp)
      refine degLE_ratCast_iff.1 ((degLE_congr fun n hn => ?_).1 hR)
      simp [extend, y, hn]
    · rw [hpart, hpart, singleton_inj] at h; rw [h]
  have hs := two_le_finrank_of_mem hy (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [y])
  have hr : 2 ≤ π.parts.card := by
    rw [Finpartition.card_bot, card_univ, Fintype.card_fin]; exact hk
  have h := hthin π hr hs
  have h1 : (1 : ℝ) ≤ (Module.finrank ℚ (blockSpace k D π) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℚ (blockSpace k D π) := by exact_mod_cast hs
    linarith
  have h2 : (0 : ℝ) < (π.parts.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ π.parts.card := by exact_mod_cast hr
    linarith
  exact lt_of_lt_of_le (div_pos (by linarith) h2) h

/-- **Lemma 9** (lem:thin). -/
theorem lemma_9 : Lemma_9 := by
  intro k D γ hD hk hthin
  have hγ := gamma_pos hD hk hthin
  set NP : ℕ := Fintype.card (Finpartition (univ : Finset (Fin k))) with hNPdef
  have hNP : (1 : ℝ) ≤ NP := by
    have : 0 < NP := Fintype.card_pos_iff.2 ⟨⊥⟩
    exact_mod_cast this
  set ε : ℝ := 1 / (4 * NP) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one (by positivity)]; linarith
  refine ⟨ε / 4, by positivity, fun H hH => ?_⟩
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set x := ε * (H : ℝ) ^ (1 - γ) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hxH : x ≤ H := by
    have : (H : ℝ) ^ (1 - γ) ≤ H := by
      calc (H : ℝ) ^ (1 - γ) ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hHr (by linarith)
        _ = H := Real.rpow_one _
    calc x ≤ 1 * H := mul_le_mul hε1 this (by positivity) (by norm_num)
      _ = H := one_mul _
  by_cases hx : x < 2
  · have h1 : (1 : ℝ) ≤ rkD k D H := by exact_mod_cast one_le_rkD hH
    calc ε / 4 * (H : ℝ) ^ (1 - γ) = x / 4 := by rw [hxdef]; ring
      _ ≤ 1 := by linarith
      _ ≤ _ := h1
  · push Not at hx
    set m := ⌊x⌋₊ with hmdef
    have hm1 : (m : ℝ) ≤ x := Nat.floor_le hx0
    have hm2 : x - 1 < m := Nat.sub_one_lt_floor x
    have hmH : m ≤ H := by exact_mod_cast hm1.trans hxH
    obtain ⟨A, hA, hfree, hcard⟩ := exists_free_subset hk hthin hH hmH hε0.le hε1 hm1
    have hE : (NP : ℝ) * (ε ^ 2 * (H : ℝ) ^ (1 - γ)) = x / 4 := by
      rw [hxdef, hεdef]; field_simp
    rw [hE] at hcard
    have := card_le_rkD hA hfree
    calc ε / 4 * (H : ℝ) ^ (1 - γ) = x / 4 := by rw [hxdef]; ring
      _ ≤ m - x / 4 := by linarith
      _ ≤ A.card := hcard
      _ ≤ rkD k D H := by exact_mod_cast this

end LeanProofs.E142.PeriodicLifts
