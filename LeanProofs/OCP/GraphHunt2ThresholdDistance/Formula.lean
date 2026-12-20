import LeanProofs.OCP.GraphHunt2ThresholdDistance.Cost

/-! # Theorem 2: the exact distance formula and the nearest threshold partitions -/

namespace LeanProofs.OCP.GraphHunt2ThresholdDistance

open Finset

/-- Extension of `d : Fin n → ℕ` by zero, as an integer sequence. -/
def ext {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : ℤ := if h : k < n then (d ⟨k, h⟩ : ℤ) else 0

theorem ext_val {n : ℕ} (d : Fin n → ℕ) (k : Fin n) : ext d k = d k := by
  simp [ext, k.2]

theorem threshold_realized' {n : ℕ} {τ : List ℕ} (h : IsThresholdPartition n τ) :
    ∃ A : ℕ → ℕ → Bool, (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
      τ = List.ofFn (fun k : Fin n => nb A n k) ∧
      ∑ k ∈ range n, nb A n k ^ 2 = 2 * ∑ k ∈ range n, k * nb A n k := by
  obtain ⟨s, hs, rfl⟩ := h
  subst hs
  exact threshold_realized s

theorem isThreshold_pairwise {n : ℕ} {τ : List ℕ} (h : IsThresholdPartition n τ) :
    τ.Pairwise (fun a b => b ≤ a) := by
  obtain ⟨s, _, rfl⟩ := h
  exact sortDesc_pairwise _

/-- Squared distance from a realized threshold list. -/
theorem sqDist_realized {n : ℕ} (d : Fin n → ℕ) (A : ℕ → ℕ → Bool) (hsym : ∀ i j, A i j = A j i)
    (hirr : ∀ i, A i i = false)
    (hid : ∑ k ∈ range n, nb A n k ^ 2 = 2 * ∑ k ∈ range n, k * nb A n k) :
    (sqDist (List.ofFn d) (List.ofFn fun k : Fin n => nb A n k) : ℤ) =
      ∑ k ∈ range n, ext d k ^ 2 -
        2 * ∑ i ∈ range n, ∑ j ∈ range n,
          (if i < j ∧ A i j = true then (ext d i - i) + (ext d j - j) else 0) := by
  rw [sqDist_ofFn, ← cost_eq A hsym hirr n hid (ext d)]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (ext d k - nb A n k) ^ 2)]
  simp [ext_val]

/-- The graph of an edge set of ordered pairs, as a Boolean relation on `ℕ`. -/
def relOf {n : ℕ} (E : Finset (Fin n × Fin n)) (i j : ℕ) : Bool :=
  if h : i < n ∧ j < n then decide ((⟨i, h.1⟩, ⟨j, h.2⟩) ∈ E ∨ (⟨j, h.2⟩, ⟨i, h.1⟩) ∈ E) else false

theorem relOf_symm {n : ℕ} (E : Finset (Fin n × Fin n)) (i j : ℕ) : relOf E i j = relOf E j i := by
  unfold relOf
  by_cases h : i < n ∧ j < n
  · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
    exact decide_eq_decide.2 or_comm
  · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]

theorem relOf_irr {n : ℕ} (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2) (i : ℕ) :
    relOf E i i = false := by
  unfold relOf
  by_cases h : i < n ∧ i < n
  · rw [dif_pos h]
    simp only [or_self, decide_eq_false_iff_not]
    intro hm
    exact lt_irrefl _ (hE _ hm)
  · rw [dif_neg h]

theorem relOf_mem {n : ℕ} (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2) (i j : Fin n) :
    (i, j) ∈ E ↔ i < j ∧ relOf E i j = true := by
  unfold relOf
  rw [dif_pos ⟨i.2, j.2⟩]
  simp only [Fin.eta, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨hE _ h, Or.inl h⟩
  · rintro ⟨hij, h | h⟩
    · exact h
    · exact absurd (hE _ h) (lt_asymm hij)

/-- The value of the formula, in terms of the extended sequence. -/
theorem formula_eq {n : ℕ} (d : Fin n → ℕ) :
    (∑ i : Fin n, ((d i : ℤ)) ^ 2 - 2 * ∑ i : Fin n, ∑ j : Fin n,
        if i < j then max (((d i : ℤ) - (i : ℕ)) + ((d j : ℤ) - (j : ℕ))) 0 else 0) =
      ∑ k ∈ range n, ext d k ^ 2 -
        2 * ∑ i ∈ range n, ∑ j ∈ range n,
          (if i < j then max ((ext d i - i) + (ext d j - j)) 0 else 0) := by
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun k => ext d k ^ 2)]
    simp [ext_val]
  · congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    rw [ext_val, ext_val]
    simp only [Fin.lt_def]

/-- `b_i = d_i - i` is strictly decreasing on `0, …, n-1` when `d` is nonincreasing. -/
theorem ext_b_strict {n : ℕ} (d : Fin n → ℕ) (hd : Antitone d) {i j : ℕ} (hij : i < j) (hj : j < n) :
    ext d j - j < ext d i - i := by
  have hi : i < n := by omega
  have : d ⟨j, hj⟩ ≤ d ⟨i, hi⟩ := hd (Fin.mk_le_mk.2 hij.le)
  simp only [ext, hj, hi, dite_true]
  have : ((d ⟨j, hj⟩ : ℕ) : ℤ) ≤ d ⟨i, hi⟩ := by exact_mod_cast this
  omega

theorem ext_b_anti {n : ℕ} (d : Fin n → ℕ) (hd : Antitone d) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    ext d j - j ≤ ext d i - i := by
  rcases hij.lt_or_eq with h | rfl
  · exact (ext_b_strict d hd h hj).le
  · exact le_rfl

/-- **Theorem 2** (exact distance formula and all nearest threshold partitions). -/
theorem theorem_2 : Theorem_2 := by
  intro n hn d hd _
  dsimp only
  rw [formula_eq]
  set b : ℕ → ℤ := fun k => ext d k - k with hb
  have hbF : ∀ i : Fin n, b i = (d i : ℤ) - (i : ℕ) := fun i => by simp [hb, ext_val]
  set Q := ∑ i ∈ range n, ∑ j ∈ range n, (if i < j then max (b i + b j) 0 else 0) with hQ
  set V := ∑ k ∈ range n, ext d k ^ 2 - 2 * Q with hV
  -- lower bound and its equality case
  have lower : ∀ τ, IsThresholdPartition n τ → V ≤ sqDist (List.ofFn d) τ := by
    intro τ hτ
    obtain ⟨A, hsym, hirr, rfl, hid⟩ := threshold_realized' hτ
    rw [sqDist_realized d A hsym hirr hid]
    have := pair_le A n b
    simp only [hb] at this
    rw [hV, hQ]
    linarith
  -- every admissible edge set gives a threshold partition at value `V`
  have achieve : ∀ E : Finset (Fin n × Fin n),
      (∀ i j : Fin n, i < j → 0 < (d i : ℤ) - (i : ℕ) + ((d j : ℤ) - (j : ℕ)) → (i, j) ∈ E) →
      (∀ p ∈ E, p.1 < p.2 ∧ 0 ≤ (d p.1 : ℤ) - (p.1 : ℕ) + ((d p.2 : ℤ) - (p.2 : ℕ))) →
      IsThresholdPartition n (sortDesc (List.ofFn fun k => (E.filter fun p => p.1 = k ∨ p.2 = k).card)) ∧
      (sqDist (List.ofFn d) (sortDesc (List.ofFn fun k => (E.filter fun p => p.1 = k ∨ p.2 = k).card)) : ℤ)
        = V := by
    intro E hpos' hnn'
    have hpos : ∀ i j : Fin n, i < j → 0 < b i + b j → (i, j) ∈ E := fun i j hij h =>
      hpos' i j hij (by rw [hbF, hbF] at h; exact h)
    have hnn : ∀ p ∈ E, p.1 < p.2 ∧ 0 ≤ b p.1 + b p.2 := fun p hp => by
      rw [hbF, hbF]; exact hnn' p hp
    have hE : ∀ p ∈ E, p.1 < p.2 := fun p hp => (hnn p hp).1
    obtain ⟨A, hA⟩ : ∃ A, A = relOf E := ⟨_, rfl⟩
    have hsym : ∀ i j, A i j = A j i := by rw [hA]; exact relOf_symm E
    have hirr : ∀ i, A i i = false := by rw [hA]; exact relOf_irr E hE
    have hmem : ∀ i j : Fin n, (i, j) ∈ E ↔ i < j ∧ A i j = true := by rw [hA]; exact relOf_mem E hE
    have hdeg : ∀ k : Fin n, (E.filter fun p => p.1 = k ∨ p.2 = k).card = nb A n k :=
      degE_eq_nb E A hsym hirr hmem
    -- membership in terms of `A`
    have hAE : ∀ i j (hi : i < n) (hj : j < n), i < j → (A i j = true ↔ (⟨i, hi⟩, ⟨j, hj⟩) ∈ E) := by
      intro i j hi hj hij
      rw [hmem]
      simp [hij]
    have hAnn : ∀ i j, i < n → j < n → A i j = true → 0 ≤ b i + b j := by
      intro i j hi hj h
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact (hnn _ ((hAE i j hi hj hij).1 h)).2
      · simp [hirr] at h
      · rw [hsym] at h
        have := (hnn _ ((hAE j i hj hi hij).1 h)).2
        simp only at this
        linarith
    have hApos : ∀ i j, i < n → j < n → i ≠ j → 0 < b i + b j → A i j = true := by
      intro i j hi hj hne h
      rcases lt_or_gt_of_ne hne with hij | hij
      · exact (hAE i j hi hj hij).2 (hpos ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.2 hij) h)
      · rw [hsym]
        exact (hAE j i hj hi hij).2 (hpos ⟨j, hj⟩ ⟨i, hi⟩ (Fin.mk_lt_mk.2 hij) (by linarith))
    have hdc : DownClosed A n := by
      intro i j i' j' hi hj h hi' hj' hne
      by_cases heq : i' = i ∧ j' = j
      · rw [heq.1, heq.2]; exact h
      · apply hApos i' j' (by omega) (by omega) hne
        have h0 := hAnn i j hi hj h
        have h1 := ext_b_anti d hd hi' hi
        have h2 := ext_b_anti d hd hj' hj
        rcases not_and_or.1 heq with h3 | h3
        · have := ext_b_strict d hd (lt_of_le_of_ne hi' h3) hi
          simp only [hb]; linarith
        · have := ext_b_strict d hd (lt_of_le_of_ne hj' h3) hj
          simp only [hb]; linarith
    obtain ⟨⟨s, hs, hlist⟩, -⟩ := downClosed_threshold n hn A hsym hirr hdc
    have hofFn : (List.ofFn fun k : Fin n => (E.filter fun p => p.1 = k ∨ p.2 = k).card) =
        List.ofFn fun k : Fin n => nb A n k := by
      congr 1; funext k; exact hdeg k
    have hsorted : sortDesc (List.ofFn fun k : Fin n => (E.filter fun p => p.1 = k ∨ p.2 = k).card) =
        List.ofFn fun k : Fin n => nb A n k := by
      rw [hofFn]
      apply sortDesc_of_pairwise
      rw [← hlist]
      exact sortDesc_pairwise _
    have hthr : IsThresholdPartition n (List.ofFn fun k : Fin n => nb A n k) := ⟨s, hs, hlist.symm⟩
    refine ⟨hsorted ▸ hthr, ?_⟩
    rw [hsorted]
    obtain ⟨A', _, _, hl', hid'⟩ := threshold_realized' hthr
    have hnbeq : ∀ k ∈ range n, nb A n k = nb A' n k := by
      intro k hk
      have := congrFun (List.ofFn_inj.1 hl') ⟨k, mem_range.1 hk⟩
      exact this
    have hid : ∑ k ∈ range n, nb A n k ^ 2 = 2 * ∑ k ∈ range n, k * nb A n k := by
      have s1 : ∑ k ∈ range n, nb A n k ^ 2 = ∑ k ∈ range n, nb A' n k ^ 2 :=
        sum_congr rfl (fun k hk => by rw [hnbeq k hk])
      have s2 : ∑ k ∈ range n, k * nb A n k = ∑ k ∈ range n, k * nb A' n k :=
        sum_congr rfl (fun k hk => by rw [hnbeq k hk])
      rw [s1, s2]
      exact hid'
    rw [sqDist_realized d A hsym hirr hid, hV, hQ]
    congr 2
    apply (pair_eq_iff A n b).2
    intro i hi j hj hij
    exact ⟨hApos i j hi hj hij.ne, hAnn i j hi hj⟩
  -- the minimizing edge set
  obtain ⟨hT0, hV0⟩ := achieve
    (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ 0 < b p.1 + b p.2)
    (fun i j hij h => by simp only [mem_filter, mem_univ, true_and, hbF]; exact ⟨hij, h⟩)
    (fun p hp => by
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [← hbF, ← hbF]; exact ⟨hp.1, hp.2.le⟩)
  set τ0 := sortDesc (List.ofFn fun k : Fin n =>
    ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ 0 < b p.1 + b p.2).filter
      fun p => p.1 = k ∨ p.2 = k).card)
  have hdelta : (delta2 n (List.ofFn d) : ℤ) = V := by
    have h1 : delta2 n (List.ofFn d) = sqDist (List.ofFn d) τ0 := by
      unfold delta2
      apply le_antisymm
      · exact Nat.sInf_le ⟨τ0, hT0, rfl⟩
      · refine le_csInf ⟨sqDist (List.ofFn d) τ0, τ0, hT0, rfl⟩ ?_
        rintro x ⟨τ, hτ, rfl⟩
        have := lower τ hτ
        omega
    rw [h1, hV0]
  refine ⟨hdelta, fun τ => ⟨?_, ?_⟩⟩
  · rintro ⟨hτ, hmin⟩
    have hmin' : (sqDist (List.ofFn d) τ : ℤ) = V := by rw [hmin, hdelta]
    have hsort := isThreshold_pairwise hτ
    obtain ⟨A, hsym, hirr, hτA, hid⟩ := threshold_realized' hτ
    rw [hτA, sqDist_realized d A hsym hirr hid, hV] at hmin'
    have hP : ∑ i ∈ range n, ∑ j ∈ range n, (if i < j ∧ A i j = true then b i + b j else 0) = Q := by
      simp only [hb]; linarith
    have hcond := (pair_eq_iff A n b).1 hP
    refine ⟨univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ A p.1 p.2 = true, ?_, ?_, ?_⟩
    · intro i j hij h
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hij, (hcond i i.2 j j.2 hij).1 (by rw [hbF, hbF]; exact h)⟩
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      have := (hcond p.1 p.1.2 p.2 p.2.2 hp.1).2 hp.2
      rw [hbF, hbF] at this
      exact ⟨hp.1, this⟩
    · have hdeg := degE_eq_nb (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ A p.1 p.2 = true) A
        hsym hirr (fun i j => by simp)
      have : (List.ofFn fun k : Fin n =>
          ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ A p.1 p.2 = true).filter
            fun p => p.1 = k ∨ p.2 = k).card) = τ := by
        rw [hτA]; congr 1; funext k; exact hdeg k
      rw [this, sortDesc_of_pairwise hsort]
  · rintro ⟨E, hpos, hnn, rfl⟩
    obtain ⟨hT, hval⟩ := achieve E hpos hnn
    refine ⟨hT, ?_⟩
    have : (sqDist (List.ofFn d) (sortDesc (List.ofFn fun k =>
        (E.filter fun p => p.1 = k ∨ p.2 = k).card)) : ℤ) = delta2 n (List.ofFn d) := by
      rw [hval, hdelta]
    exact_mod_cast this

end LeanProofs.OCP.GraphHunt2ThresholdDistance
