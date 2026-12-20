import LeanProofs.E142.PeriodicLifts.Prop10Lin
import LeanProofs.E142.PeriodicLifts.Prop10Data
import Mathlib.Data.Finset.Sort

/-!
# periodic-lifts, Proposition 10: the kernel check in mathematical form

`tuples_eq_of_cross`: two listed four-element subsets of `{0, …, 14}` whose ninth-difference vectors are
proportional are equal. This turns the computation of `Prop10Data.lean` (`tuples4_ok`, `nodup_encs`) into the
statement the proof uses.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset P10Data

/-! ### Facts about the data -/

theorem memB_iff (t : List ℕ) (x : ℕ) : memB t x = true ↔ x ∈ t := by
  induction t with
  | nil => simp [memB]
  | cons y ys ih => simp [memB, ih, Nat.beq_eq_true_eq]

theorem coefAt_eq : ∀ j < 10, coefAt j = (-1 : ℤ) ^ (9 - j) * (Nat.choose 9 j : ℤ) := by decide

theorem centAux_eq (t : List ℕ) (i n : ℕ) :
    centAux t i n = ∑ j ∈ range n, if i + j ∈ t then coefAt j else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    show Int.add (cond (memB t (i + n)) (coefAt n) (Int.ofNat 0)) (centAux t i n) = _
    have hb := memB_iff t (i + n)
    cases h : memB t (i + n)
    · have : i + n ∉ t := fun h' => by rw [← hb] at h'; simp [h] at h'
      simp [this, Int.add_def]
    · have : i + n ∈ t := hb.1 h
      simp [this, Int.add_def, add_comm]

theorem mem_rangeL (a n x : ℕ) : x ∈ rangeL a n ↔ a ≤ x ∧ x < a + n := by
  induction n generalizing a with
  | zero => simp [rangeL]
  | succ n ih => simp only [rangeL, List.mem_cons, ih]; omega

theorem mem_tuples4 {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < 15) :
    [a, b, c, d] ∈ tuples4 := by
  simp only [tuples4, List.mem_flatMap, List.mem_map, mem_rangeL]
  exact ⟨a, ⟨by omega, by omega⟩, b, ⟨by omega, by omega⟩, c, ⟨by omega, by omega⟩, d,
    ⟨by omega, by omega⟩, rfl⟩

/-- Every four-element subset of `Fin 15` is one of the listed tuples. -/
theorem exists_tuple (S : Finset (Fin 15)) (hS : S.card = 4) :
    ∃ t ∈ tuples4, ∀ x : Fin 15, x ∈ S ↔ (x : ℕ) ∈ t := by
  set S' := S.map Fin.valEmbedding with hS'def
  have hS' : S'.card = 4 := by simp [S', hS]
  set e := S'.orderEmbOfFin hS' with he
  have hmem : ∀ i, e i ∈ S' := fun i => S'.orderEmbOfFin_mem hS' i
  have hlt : ∀ i, e i < 15 := by
    intro i
    obtain ⟨x, -, hx⟩ := mem_map.1 (hmem i)
    rw [← hx]; exact x.2
  refine ⟨[e 0, e 1, e 2, e 3], mem_tuples4 (e.strictMono (by decide)) (e.strictMono (by decide))
    (e.strictMono (by decide)) (hlt 3), fun x => ?_⟩
  have h1 : x ∈ S ↔ (x : ℕ) ∈ S' := by
    rw [hS'def, mem_map]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨a, ha, hax⟩ => by rwa [show a = x from Fin.ext hax] at ha⟩
  have h2 : (x : ℕ) ∈ S' ↔ (x : ℕ) ∈ Set.range e := by
    rw [he, Finset.range_orderEmbOfFin]; rfl
  rw [h1, h2, Set.mem_range]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all
  · rintro (h | h | h | h) <;> exact ⟨_, h.symm⟩

theorem centL_getD (t : List ℕ) {i : ℕ} (hi : i < 6) : (centL t).getD i 0 = centAux t i 10 := by
  interval_cases i <;> rfl

theorem length_centL (t : List ℕ) : (centL t).length = 6 := rfl

theorem firstNZL_eq_zero : ∀ l : List ℤ, (∀ i < l.length, l.getD i 0 = 0) → firstNZL l = 0
  | [], _ => rfl
  | e :: es, h => by
    have he : e = 0 := h 0 (by simp)
    simp only [firstNZL, he, if_true]
    exact firstNZL_eq_zero es fun i hi => h (i + 1) (by simp; omega)

/-- Cross-proportional lists have proportional first nonzero entries. -/
theorem firstNZL_cross : ∀ l l' : List ℤ, l.length = l'.length →
    (∀ i j, i < l.length → j < l.length → l.getD i 0 * l'.getD j 0 = l.getD j 0 * l'.getD i 0) →
    firstNZL l ≠ 0 → firstNZL l' ≠ 0 → ∀ i < l.length, l.getD i 0 * firstNZL l' = l'.getD i 0 * firstNZL l
  | [], _, _, _, _, _ => fun i hi => absurd hi (by simp)
  | _ :: _, [], hlen, _, _, _ => absurd hlen (by simp)
  | e :: es, e' :: es', hlen, hcr, h0, h0' => by
    have hlen' : es.length = es'.length := by simpa using hlen
    by_cases he : e = 0 <;> by_cases he' : e' = 0
    · -- both leading entries vanish
      simp only [firstNZL, he, he', if_true] at h0 h0' ⊢
      intro i hi
      rcases i with _ | i
      · simp [he, he']
      · simp only [List.getD_cons_succ]
        refine firstNZL_cross es es' hlen' (fun a b ha hb => ?_) h0 h0' i (by simpa using hi)
        exact hcr (a + 1) (b + 1) (by simp; omega) (by simp; omega)
    · exfalso
      apply h0
      simp only [firstNZL, he, if_true]
      refine firstNZL_eq_zero es fun i hi => ?_
      have := hcr (i + 1) 0 (by simp; omega) (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, he, mul_zero, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right he'
    · exfalso
      apply h0'
      simp only [firstNZL, he', if_true]
      refine firstNZL_eq_zero es' fun i hi => ?_
      have := hcr 0 (i + 1) (by simp) (by simp; omega)
      simp only [List.getD_cons_succ, List.getD_cons_zero, he', mul_zero, zero_mul] at this
      exact (mul_eq_zero.1 (by linarith)).resolve_left he
    · simp only [firstNZL, he, he', if_false]
      intro i hi
      have := hcr i 0 hi (by simp)
      simp only [List.getD_cons_zero] at this
      linarith

theorem scaleL_getD (q : ℤ) : ∀ (l : List ℤ) (i : ℕ), (scaleL q l).getD i 0 = l.getD i 0 * q
  | [], _ => by simp [scaleL]
  | e :: es, 0 => by simp [scaleL]
  | e :: es, i + 1 => by
    have := scaleL_getD q es i
    simp only [scaleL, List.getD_cons_succ]
    exact this

theorem length_scaleL (q : ℤ) : ∀ l : List ℤ, (scaleL q l).length = l.length
  | [] => rfl
  | _ :: es => by simp [scaleL, length_scaleL q es]

/-- Cross-proportional vectors whose first nonzero entries divide `Lc` have the same key. -/
theorem keyL_eq {l l' : List ℤ} (hlen : l.length = l'.length)
    (hcr : ∀ i j, i < l.length → j < l.length → l.getD i 0 * l'.getD j 0 = l.getD j 0 * l'.getD i 0)
    (h0 : firstNZL l ≠ 0) (h0' : firstNZL l' ≠ 0) (hd : firstNZL l ∣ Lc) (hd' : firstNZL l' ∣ Lc) :
    keyL l = keyL l' := by
  have hc := firstNZL_cross l l' hlen hcr h0 h0'
  set f := firstNZL l
  set f' := firstNZL l'
  have hu : f * (Lc / f) = Lc := Int.mul_ediv_cancel' hd
  have hu' : f' * (Lc / f') = Lc := Int.mul_ediv_cancel' hd'
  refine List.ext_getElem (by simp [keyL, length_scaleL, hlen]) fun i hi hi' => ?_
  have hil : i < l.length := by simpa [keyL, length_scaleL] using hi
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, keyL, keyL, scaleL_getD, scaleL_getD]
  have hci := hc i hil
  have hff : f * f' ≠ 0 := mul_ne_zero h0 h0'
  apply mul_right_cancel₀ hff
  calc l.getD i 0 * (Lc / f) * (f * f') = (l.getD i 0 * f') * (f * (Lc / f)) := by ring
    _ = (l'.getD i 0 * f) * (f' * (Lc / f')) := by rw [hci, hu, hu']
    _ = l'.getD i 0 * (Lc / f') * (f * f') := by ring

/-- The kernel check, in mathematical form: distinct four-element subsets of `{0, …, 14}` have
non-proportional ninth-difference vectors. -/
theorem tuples_eq_of_cross {t₁ t₂ : List ℕ} (h₁ : t₁ ∈ tuples4) (h₂ : t₂ ∈ tuples4)
    (hcr : ∀ i j, i < 6 → j < 6 →
      centAux t₁ i 10 * centAux t₂ j 10 = centAux t₁ j 10 * centAux t₂ i 10) : t₁ = t₂ := by
  have hok₁ := List.all_eq_true.1 tuples4_ok t₁ h₁
  have hok₂ := List.all_eq_true.1 tuples4_ok t₂ h₂
  simp only [ok4, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok₁ hok₂
  have hkey : keyL (centL t₁) = keyL (centL t₂) := by
    refine keyL_eq rfl (fun i j hi hj => ?_) hok₁.1 hok₂.1
      (Int.dvd_of_emod_eq_zero hok₁.2) (Int.dvd_of_emod_eq_zero hok₂.2)
    rw [length_centL] at hi hj
    rw [centL_getD _ hi, centL_getD _ hj, centL_getD _ hi, centL_getD _ hj]
    exact hcr i j hi hj
  exact List.inj_on_of_nodup_map nodup_encs h₁ h₂ (by rw [hkey])

end LeanProofs.E142.PeriodicLifts
