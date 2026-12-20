import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import LeanProofs.Vendor.FormalConjectures.AP


namespace LeanProofs

/-- `r k N`: the largest size of a subset of `{1, ..., N}` containing no non-trivial `k`-term arithmetic
progression. Same function as `Erdos142.r` in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/142.lean`). -/
noncomputable abbrev r (k N : ℕ) : ℕ := Set.IsAPOfLengthFree.maxCard k N

section General

variable {α : Type*} [AddCommMonoid α]

/-- The set of terms in the vendored definition of a progression, as an image of `Set.Iio k`. -/
theorem apSet_eq_image (a d : α) (k : ℕ) :
    {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < (k : ℕ∞), a + n • d = x} =
      (fun n : ℕ => a + n • d) '' Set.Iio k := by
  ext x; simp

omit [AddCommMonoid α] in
/-- The image of `{0, ..., k - 1}` has `k` elements iff the map is injective there. -/
theorem encard_image_Iio_eq_iff (f : ℕ → α) (k : ℕ) :
    ENat.card ↥(f '' Set.Iio k) = (k : ℕ∞) ↔ Set.InjOn f (Set.Iio k) := by
  classical
  have h1 : f '' Set.Iio k = ((Finset.range k).image f : Finset α) := by
    rw [Finset.coe_image, Finset.coe_range]
  have h2 : ENat.card ↥(f '' Set.Iio k) = (((Finset.range k).image f).card : ℕ∞) := by
    rw [h1]; exact Set.encard_coe_eq_coe_finsetCard _
  have h3 : ((Finset.range k).image f).card = k ↔ Set.InjOn f (Finset.range k : Set ℕ) := by
    simpa using (Finset.card_image_iff (s := Finset.range k) (f := f))
  rw [h2, Nat.cast_inj, h3, Finset.coe_range]

/-- `t` is a progression of length `k` with first term `a` and difference `d` iff it is the set of the `k`
terms `a + n • d`, `n < k`, and these are distinct. -/
theorem isAPOfLengthWith_iff {t : Set α} {k : ℕ} {a d : α} :
    t.IsAPOfLengthWith k a d ↔
      t = (fun n : ℕ => a + n • d) '' Set.Iio k ∧ Set.InjOn (fun n : ℕ => a + n • d) (Set.Iio k) := by
  unfold Set.IsAPOfLengthWith
  rw [apSet_eq_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h2] at h1
    exact (encard_image_Iio_eq_iff _ k).1 h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [h1]
    exact (encard_image_Iio_eq_iff _ k).2 h2

/-- Characterization in any commutative additive monoid, for `k ≥ 2`: a set is free of progressions of
length `k` iff it contains no `k` distinct terms `a, a + d, ..., a + (k - 1) • d`. -/
theorem isAPOfLengthFree_iff_forall_injOn {s : Set α} {k : ℕ} (hk : 2 ≤ k) :
    s.IsAPOfLengthFree k ↔
      ∀ a d : α, Set.InjOn (fun n : ℕ => a + n • d) (Set.Iio k) → ¬ ∀ i < k, a + i • d ∈ s := by
  have hk' : ¬ ((k : ℕ∞) ≤ 1) := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_le]; omega
  constructor
  · intro h a d hinj hmem
    refine hk' (h _ ?_ ⟨a, d, isAPOfLengthWith_iff.2 ⟨rfl, hinj⟩⟩)
    rintro x ⟨i, hi, rfl⟩
    exact hmem i hi
  · rintro h t hts ⟨a, d, hap⟩
    obtain ⟨rfl, hinj⟩ := isAPOfLengthWith_iff.1 hap
    exact absurd (fun i hi => hts ⟨i, hi, rfl⟩) (h a d hinj)

end General

section TorsionFree

variable {α : Type*} [AddCancelCommMonoid α] [IsAddTorsionFree α]

/-- In a cancellative torsion-free monoid the terms of a progression of length `k ≥ 2` are distinct iff
the difference is non-zero. -/
theorem injOn_add_nsmul_iff (a d : α) {k : ℕ} (hk : 2 ≤ k) :
    Set.InjOn (fun n : ℕ => a + n • d) (Set.Iio k) ↔ d ≠ 0 := by
  constructor
  · rintro h rfl
    have h01 := h (show (0 : ℕ) ∈ Set.Iio k from Set.mem_Iio.2 (by omega))
      (show (1 : ℕ) ∈ Set.Iio k from Set.mem_Iio.2 (by omega)) (by simp)
    exact absurd h01 (by norm_num)
  · intro hd
    have key : ∀ m j : ℕ, m • d = (m + j) • d → j = 0 := by
      intro m j h
      rw [add_nsmul] at h
      exact (nsmul_eq_zero_iff_left hd).1 (left_eq_add.1 h)
    intro m _ n _ hmn
    have hmn' : m • d = n • d := add_left_cancel hmn
    rcases le_total m n with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have := key m j hmn'
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have := key n j hmn'.symm
      omega

/-- Characterization in a cancellative torsion-free commutative monoid (ℕ, ℤ, ℚ, ℝ, `ℤ^n`, ...), for
`k ≥ 2`: no `a` and `d ≠ 0` with `a + i • d ∈ s` for all `i < k`. -/
theorem isAPOfLengthFree_iff_of_torsionFree {s : Set α} {k : ℕ} (hk : 2 ≤ k) :
    s.IsAPOfLengthFree k ↔ ∀ a d : α, d ≠ 0 → ¬ ∀ i < k, a + i • d ∈ s := by
  rw [isAPOfLengthFree_iff_forall_injOn hk]
  exact forall₂_congr fun a d => by rw [injOn_add_nsmul_iff a d hk]

end TorsionFree

/-- **The characterization for sets of naturals**, `k ≥ 2`: `s` is free of non-trivial `k`-term progressions
iff there are no `a` and `d ≠ 0` with `a + i * d ∈ s` for all `i < k`. -/
theorem isAPOfLengthFree_iff {s : Set ℕ} {k : ℕ} (hk : 2 ≤ k) :
    s.IsAPOfLengthFree k ↔ ∀ a d : ℕ, d ≠ 0 → ¬ ∀ i < k, a + i * d ∈ s := by
  simpa only [smul_eq_mul] using isAPOfLengthFree_iff_of_torsionFree (s := s) hk

/-- Negated form of `isAPOfLengthFree_iff`. -/
theorem not_isAPOfLengthFree_iff {s : Set ℕ} {k : ℕ} (hk : 2 ≤ k) :
    ¬ s.IsAPOfLengthFree k ↔ ∃ a d : ℕ, d ≠ 0 ∧ ∀ i < k, a + i * d ∈ s := by
  rw [isAPOfLengthFree_iff hk]
  constructor
  · intro h
    by_contra hc
    exact h fun a d hd hmem => hc ⟨a, d, hd, hmem⟩
  · rintro ⟨a, d, hd, hmem⟩ h
    exact h a d hd hmem

/-- The characterization for sets of integers, `k ≥ 2` (the difference may be negative; see
`isAPOfLengthFree_int_iff_pos` for positive differences only). -/
theorem isAPOfLengthFree_int_iff {s : Set ℤ} {k : ℕ} (hk : 2 ≤ k) :
    s.IsAPOfLengthFree k ↔ ∀ a d : ℤ, d ≠ 0 → ¬ ∀ i : ℕ, i < k → a + (i : ℤ) * d ∈ s := by
  simpa only [nsmul_eq_mul] using isAPOfLengthFree_iff_of_torsionFree (s := s) hk

/-- For sets of naturals, freeness of 3-term progressions is Mathlib's `ThreeAPFree`. -/
theorem isAPOfLengthFree_three_iff_threeAPFree {s : Set ℕ} :
    s.IsAPOfLengthFree (3 : ℕ) ↔ ThreeAPFree s := by
  rw [isAPOfLengthFree_iff (by norm_num)]
  constructor
  · intro h a ha b hb c hc habc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine h a (b - a) (by omega) fun i hi => ?_
      interval_cases i
      · simpa using ha
      · have : a + 1 * (b - a) = b := by omega
        rw [this]; exact hb
      · have : a + 2 * (b - a) = c := by omega
        rw [this]; exact hc
    · refine h c (b - c) (by omega) fun i hi => ?_
      interval_cases i
      · simpa using hc
      · have : c + 1 * (b - c) = b := by omega
        rw [this]; exact hb
      · have : c + 2 * (b - c) = a := by omega
        rw [this]; exact ha
  · intro h a d hd hmem
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    have := h h0 h1 h2 (by omega)
    omega

section MaxCard

/-- The empty set is free of progressions of every length. -/
theorem isAPOfLengthFree_empty {α : Type*} [AddCommMonoid α] (l : ℕ∞) :
    (∅ : Set α).IsAPOfLengthFree l := by
  intro t ht hap
  have h0 : ENat.card ↥t = 0 := by
    rw [Set.subset_empty_iff.1 ht]; simp
  rw [← hap.card, h0]; exact zero_le_one

/-- The sizes in the definition of `r k N` are bounded by `N`. -/
theorem bddAbove_card (k N : ℕ) :
    BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  rintro m ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

/-- Every free subset of `{1, ..., N}` has at most `r k N` elements. -/
theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  le_csSup (bddAbove_card k N) ⟨S, hS, hf, rfl⟩

/-- `r k N` is attained: some free subset of `{1, ..., N}` has exactly `r k N` elements. -/
theorem exists_card_eq_r (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem
    (s := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)})
    ⟨0, ∅, Finset.empty_subset _, by simpa using isAPOfLengthFree_empty (α := ℕ) k, rfl⟩
    (bddAbove_card k N)
  exact ⟨S, hS, hf, h⟩

/-- `r k N` is the greatest element of the set of sizes of free subsets of `{1, ..., N}`. -/
theorem isGreatest_r (k N : ℕ) :
    IsGreatest {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
      (r k N) := by
  obtain ⟨S, hS, hf, h⟩ := exists_card_eq_r k N
  refine ⟨⟨S, hS, hf, h⟩, ?_⟩
  rintro m ⟨T, hT, hfT, rfl⟩
  exact card_le_r hT hfT

end MaxCard

/-- `r 3 N` is Mathlib's additive Roth number of `{1, ..., N}`. -/
theorem r_three_eq_addRothNumber_Icc (N : ℕ) : r 3 N = addRothNumber (Finset.Icc 1 N) := by
  apply le_antisymm
  · obtain ⟨S, hS, hf, h⟩ := exists_card_eq_r 3 N
    rw [← h]
    exact (isAPOfLengthFree_three_iff_threeAPFree.1 hf).le_addRothNumber hS
  · obtain ⟨t, ht, hcard, hfree⟩ := addRothNumber_spec (Finset.Icc 1 N)
    rw [← hcard]
    exact card_le_r ht (isAPOfLengthFree_three_iff_threeAPFree.2 hfree)

/-- **The bridge to Mathlib**: `r 3 N` is Mathlib's Roth number `rothNumberNat N` (which is defined on
`Finset.range N = {0, ..., N - 1}` with `ThreeAPFree`). -/
theorem r_three_eq_rothNumberNat (N : ℕ) : r 3 N = rothNumberNat N := by
  have h : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x; simp
  rw [r_three_eq_addRothNumber_Icc, h, addRothNumber_Ico, Nat.add_sub_cancel]

/-! ### Elementary facts about freeness -/

/-- A subset of a free set is free. -/
theorem isAPOfLengthFree_mono {α : Type*} [AddCommMonoid α] {s t : Set α} {l : ℕ∞}
    (hts : t ⊆ s) (hs : s.IsAPOfLengthFree l) : t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans hts) hap

/-- For lengths `l ≤ 1` every set is free (no progression of such a length counts as non-trivial). -/
theorem isAPOfLengthFree_of_le_one {α : Type*} [AddCommMonoid α] (s : Set α) {l : ℕ∞}
    (hl : l ≤ 1) : s.IsAPOfLengthFree l :=
  fun _ _ _ => hl

/-- `isAPOfLengthFree_of_le_one` for a natural length. -/
theorem isAPOfLengthFree_natCast_of_le_one {α : Type*} [AddCommMonoid α] (s : Set α) {k : ℕ}
    (hk : k ≤ 1) : s.IsAPOfLengthFree k :=
  isAPOfLengthFree_of_le_one s (by exact_mod_cast hk)

/-- With the numeral `3 : ℕ∞` instead of the cast of `3 : ℕ`. -/
theorem isAPOfLengthFree_three_iff_threeAPFree' {s : Set ℕ} :
    s.IsAPOfLengthFree 3 ↔ ThreeAPFree s :=
  isAPOfLengthFree_three_iff_threeAPFree

/-- In a torsion-free commutative group, freeness of 3-term progressions is Mathlib's `ThreeAPFree`.
(False with 2-torsion: in `ZMod 2` the set `{0, 1}` is free in the vendored sense and not `ThreeAPFree`.) -/
theorem isAPOfLengthFree_three_iff_threeAPFree_of_group {α : Type*} [AddCommGroup α]
    [IsAddTorsionFree α] {s : Set α} : s.IsAPOfLengthFree (3 : ℕ) ↔ ThreeAPFree s := by
  rw [isAPOfLengthFree_iff_of_torsionFree (by norm_num)]
  constructor
  · intro h a ha b hb c hc habc
    by_contra hne
    refine h a (b - a) (sub_ne_zero.2 (Ne.symm hne)) fun i hi => ?_
    have hc' : c = b + b - a := eq_sub_of_add_eq' habc
    interval_cases i
    · simpa using ha
    · simpa using hb
    · have : a + 2 • (b - a) = c := by rw [hc']; abel
      rw [this]; exact hc
  · intro h a d hd hmem
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    have := h h0 h1 h2 (by abel)
    simp at this
    exact hd this

/-- For sets of integers, freeness of 3-term progressions is Mathlib's `ThreeAPFree`. -/
theorem isAPOfLengthFree_three_iff_threeAPFree_int {s : Set ℤ} :
    s.IsAPOfLengthFree (3 : ℕ) ↔ ThreeAPFree s :=
  isAPOfLengthFree_three_iff_threeAPFree_of_group

/-! ### Basic properties of `r` -/

/-- `r k N ≤ m` iff every free subset of `{1, ..., N}` has at most `m` elements. -/
theorem r_le_iff {k N m : ℕ} :
    r k N ≤ m ↔ ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ m := by
  constructor
  · intro h S hS hf
    exact (card_le_r hS hf).trans h
  · intro h
    obtain ⟨S, hS, hf, hc⟩ := exists_card_eq_r k N
    exact hc ▸ h S hS hf

/-- `m ≤ r k N` iff some free subset of `{1, ..., N}` has at least `m` elements. -/
theorem le_r_iff {k N m : ℕ} :
    m ≤ r k N ↔ ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ m ≤ S.card := by
  constructor
  · intro h
    obtain ⟨S, hS, hf, hc⟩ := exists_card_eq_r k N
    exact ⟨S, hS, hf, hc ▸ h⟩
  · rintro ⟨S, hS, hf, hc⟩
    exact hc.trans (card_le_r hS hf)

/-- The trivial bound. -/
theorem r_le (k N : ℕ) : r k N ≤ N :=
  r_le_iff.2 fun S hS _ => by simpa using Finset.card_le_card hS

/-- `r k N` is monotone in `N`. -/
theorem r_mono (k : ℕ) : Monotone (r k) := fun _ _ hMN =>
  r_le_iff.2 fun _ hS hf => card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

/-- `r k N` is monotone in `N`, unbundled. -/
theorem r_le_r_of_le {k M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := r_mono k hMN

@[simp] theorem r_zero_right (k : ℕ) : r k 0 = 0 := Nat.le_zero.1 (r_le k 0)

/-- Degenerate length 0: every set is free, so `r 0 N = N`. -/
theorem r_zero_left (N : ℕ) : r 0 N = N := Set.IsAPOfLengthFree.maxCard_zero N

/-- Degenerate length 1: every set is free, so `r 1 N = N`. -/
theorem r_one_left (N : ℕ) : r 1 N = N := Set.IsAPOfLengthFree.maxCard_one N

/-- A set with no non-trivial `k`-term progression has no non-trivial `l`-term progression for `l ≥ k`,
as long as `k ≥ 2`. (For `k ≤ 1` every set is "free", so the statement fails there.) -/
theorem isAPOfLengthFree_of_le {s : Set ℕ} {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hs : s.IsAPOfLengthFree k) : s.IsAPOfLengthFree l := by
  rw [isAPOfLengthFree_iff (hk.trans hkl)]
  rw [isAPOfLengthFree_iff hk] at hs
  exact fun a d hd hmem => hs a d hd fun i hi => hmem i (hi.trans_le hkl)

/-- `r k N` is monotone in the length `k` from `k = 2` on. -/
theorem r_le_r_of_length_le {k l : ℕ} (N : ℕ) (hk : 2 ≤ k) (hkl : k ≤ l) : r k N ≤ r l N :=
  r_le_iff.2 fun _ hS hf => card_le_r hS (isAPOfLengthFree_of_le hk hkl hf)

/-- `r k N ≤ r (k + 1) N` for every `k ≠ 1`. It fails at `k = 1`: `r 1 2 = 2` and `r 2 2 = 1`
(`r_not_mono_length_at_one` in `APFreeSanity.lean`). -/
theorem r_le_r_succ {k : ℕ} (N : ℕ) (hk : k ≠ 1) : r k N ≤ r (k + 1) N := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 0 := by omega
    rw [r_zero_left, r_one_left]
  · exact r_le_r_of_length_le N h (Nat.le_succ k)

/-- Short intervals: if `N < k` then the whole of `{1, ..., N}` is free. -/
theorem r_eq_self_of_lt {k N : ℕ} (h : N < k) : r k N = N := by
  refine le_antisymm (r_le k N) ?_
  have hfree : ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · exact isAPOfLengthFree_natCast_of_le_one _ (by omega)
    · rw [isAPOfLengthFree_iff hk]
      intro a d hd hmem
      have h0 := hmem 0 (by omega)
      have h1 := hmem (k - 1) (by omega)
      simp only [Finset.coe_Icc, Set.mem_Icc] at h0 h1
      have : (k - 1) * 1 ≤ (k - 1) * d := Nat.mul_le_mul_left _ (by omega)
      omega
  simpa using card_le_r (Finset.Subset.refl _) hfree

/-- Length 2: a free set has at most one element, so `r 2 N = min N 1`. -/
theorem r_two_left (N : ℕ) : r 2 N = min N 1 := by
  apply le_antisymm
  · refine le_min (r_le 2 N) ?_
    obtain ⟨S, -, hf, hc⟩ := exists_card_eq_r 2 N
    rw [← hc, Finset.card_le_one]
    rw [isAPOfLengthFree_iff le_rfl] at hf
    have key : ∀ a ∈ S, ∀ b ∈ S, ¬ a < b := by
      intro a ha b hb hab
      refine hf a (b - a) (by omega) fun i hi => ?_
      interval_cases i
      · simpa using ha
      · have : a + 1 * (b - a) = b := by omega
        rw [this]; exact hb
    intro a ha b hb
    have h1 := key a ha b hb
    have h2 := key b hb a ha
    omega
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree (2 : ℕ) := by
        rw [isAPOfLengthFree_iff le_rfl]
        intro a d hd hmem
        have h0 := hmem 0 (by norm_num)
        have h1 := hmem 1 (by norm_num)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h0 h1
        omega
      have := card_le_r (N := N) (S := {1}) (by simp; omega) hfree
      simpa [Nat.min_eq_right hN] using this

/-! ### Translation invariance -/

/-- Freeness is invariant under translation. -/
theorem isAPOfLengthFree_image_add_right {α : Type*} [AddCancelCommMonoid α] {s : Set α} (c : α)
    (k : ℕ) : ((· + c) '' s).IsAPOfLengthFree k ↔ s.IsAPOfLengthFree k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · simp [isAPOfLengthFree_natCast_of_le_one _ (show k ≤ 1 by omega)]
  · have hinj : ∀ a d : α, Set.InjOn (fun n : ℕ => a + c + n • d) (Set.Iio k) ↔
        Set.InjOn (fun n : ℕ => a + n • d) (Set.Iio k) := by
      intro a d
      have e : (fun n : ℕ => a + c + n • d) = (· + c) ∘ (fun n : ℕ => a + n • d) := by
        funext n; exact add_right_comm a c (n • d)
      rw [e]
      constructor
      · exact fun h => Set.InjOn.of_comp h
      · exact fun h => (add_left_injective c).comp_injOn h
    rw [isAPOfLengthFree_iff_forall_injOn hk, isAPOfLengthFree_iff_forall_injOn hk]
    constructor
    · intro h a d hi hmem
      exact h (a + c) d ((hinj a d).2 hi) fun i hi => ⟨a + i • d, hmem i hi, add_right_comm a (i • d) c⟩
    · intro h a d hi hmem
      obtain ⟨a', -, ha'⟩ := hmem 0 (by omega)
      obtain rfl : a = a' + c := by simpa using ha'.symm
      refine h a' d ((hinj a' d).1 hi) fun i hi => ?_
      obtain ⟨x, hx, (hxe : x + c = _)⟩ := hmem i hi
      have : x = a' + i • d := by
        apply add_right_cancel (b := c)
        rw [hxe]; exact add_right_comm a' c (i • d)
      exact this ▸ hx

/-- The characterization for sets of integers with positive differences only, `k ≥ 2`. -/
theorem isAPOfLengthFree_int_iff_pos {s : Set ℤ} {k : ℕ} (hk : 2 ≤ k) :
    s.IsAPOfLengthFree k ↔ ∀ a d : ℤ, 0 < d → ¬ ∀ i : ℕ, i < k → a + (i : ℤ) * d ∈ s := by
  rw [isAPOfLengthFree_int_iff hk]
  constructor
  · exact fun h a d hd => h a d hd.ne'
  · intro h a d hd hmem
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · refine h (a + ((k - 1 : ℕ) : ℤ) * d) (-d) (by omega) fun i hi => ?_
      have hm := hmem (k - 1 - i) (by omega)
      have e1 : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
      have e : a + ((k - 1 : ℕ) : ℤ) * d + (i : ℤ) * (-d) = a + ((k - 1 - i : ℕ) : ℤ) * d := by
        rw [e1]; ring
      rw [e]; exact hm
    · exact h a d hpos hmem

/-- A set of naturals is free iff its image in the integers is free. -/
theorem isAPOfLengthFree_image_natCast {s : Set ℕ} (k : ℕ) :
    ((Nat.cast : ℕ → ℤ) '' s).IsAPOfLengthFree k ↔ s.IsAPOfLengthFree k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · simp [isAPOfLengthFree_natCast_of_le_one _ (show k ≤ 1 by omega)]
  · rw [isAPOfLengthFree_int_iff_pos hk, isAPOfLengthFree_iff hk]
    constructor
    · intro h a d hd hmem
      exact h a d (by omega) fun i hi => ⟨a + i * d, hmem i hi, by push_cast; rfl⟩
    · intro h a d hd hmem
      obtain ⟨a', -, ha'⟩ := hmem 0 (by omega)
      have ha : a = a' := by simpa using ha'.symm
      have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
      refine h a' d.toNat (by omega) fun i hi => ?_
      obtain ⟨x, hx, hxe⟩ := hmem i hi
      have : x = a' + i * d.toNat := by
        apply Nat.cast_injective (R := ℤ)
        push_cast
        rw [hd', hxe, ha]
      exact this ▸ hx

/-- Translation invariance over ℤ: a free set inside any `N` consecutive integers `{a + 1, ..., a + N}`
has at most `r k N` elements. -/
theorem card_le_r_of_subset_Ioc_int {k N : ℕ} {a : ℤ} {S : Finset ℤ}
    (hS : S ⊆ Finset.Ioc a (a + N)) (hf : (S : Set ℤ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  classical
  have hmem : ∀ x ∈ S, a < x ∧ x ≤ a + N := fun x hx => Finset.mem_Ioc.1 (hS hx)
  set T : Finset ℕ := S.image (fun x => (x - a).toNat) with hT
  have hcast : (Nat.cast : ℕ → ℤ) '' (T : Set ℕ) = (· + (-a)) '' (S : Set ℤ) := by
    ext y
    simp only [hT, Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by have := hmem x hx; omega⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by have := hmem x hx; omega⟩
  have hTfree : (T : Set ℕ).IsAPOfLengthFree k := by
    rw [← isAPOfLengthFree_image_natCast, hcast, isAPOfLengthFree_image_add_right]; exact hf
  have hTsub : T ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
    have := hmem x hx
    rw [Finset.mem_Icc]; omega
  have hcard : T.card = S.card := Finset.card_image_of_injOn (by
    intro x hx y hy hxy
    have := hmem x hx
    have := hmem y hy
    simp only at hxy
    omega)
  rw [← hcard]; exact card_le_r hTsub hTfree

/-- Translation invariance over ℤ: `r k N` is attained inside any `N` consecutive integers. -/
theorem exists_card_eq_r_Ioc_int (k N : ℕ) (a : ℤ) :
    ∃ S : Finset ℤ, S ⊆ Finset.Ioc a (a + N) ∧ (S : Set ℤ).IsAPOfLengthFree k ∧ S.card = r k N := by
  classical
  obtain ⟨T, hT, hf, hc⟩ := exists_card_eq_r k N
  refine ⟨T.image (fun n : ℕ => (n : ℤ) + a), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_Icc.1 (hT hn)
    rw [Finset.mem_Ioc]; omega
  · have : ((T.image (fun n : ℕ => (n : ℤ) + a) : Finset ℤ) : Set ℤ) =
        (· + a) '' ((Nat.cast : ℕ → ℤ) '' (T : Set ℕ)) := by
      ext y
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    rw [this, isAPOfLengthFree_image_add_right, isAPOfLengthFree_image_natCast]; exact hf
  · rw [← hc]
    exact Finset.card_image_of_injective _ (fun x y h => by simpa using h)

/-- Translation invariance over ℕ: a free set inside `{m + 1, ..., m + N}` has at most `r k N` elements. -/
theorem card_le_r_of_subset_Ioc {k N m : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Ioc m (m + N)) (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  classical
  have h := card_le_r_of_subset_Ioc_int (k := k) (N := N) (a := (m : ℤ))
    (S := S.image (Nat.cast : ℕ → ℤ)) ?_ ?_
  · rwa [Finset.card_image_of_injective _ Nat.cast_injective] at h
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_Ioc.1 (hS hn)
    rw [Finset.mem_Ioc]; omega
  · rw [Finset.coe_image, isAPOfLengthFree_image_natCast]; exact hf

/-- Translation invariance over ℕ: `r k N` is attained inside `{m + 1, ..., m + N}`. -/
theorem exists_card_eq_r_Ioc (k N m : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Ioc m (m + N) ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  classical
  obtain ⟨T, hT, hf, hc⟩ := exists_card_eq_r k N
  refine ⟨T.image (· + m), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_Icc.1 (hT hn)
    rw [Finset.mem_Ioc]; omega
  · rw [Finset.coe_image, isAPOfLengthFree_image_add_right]; exact hf
  · rw [← hc]
    exact Finset.card_image_of_injective _ (add_left_injective m)

/-- `{0, ..., N - 1}` in place of `{1, ..., N}`. -/
theorem card_le_r_of_subset_range {k N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range N) (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  classical
  have h := card_le_r (k := k) (N := N) (S := S.image (· + 1)) ?_ ?_
  · rwa [Finset.card_image_of_injective _ (add_left_injective 1)] at h
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_range.1 (hS hn)
    rw [Finset.mem_Icc]; omega
  · rw [Finset.coe_image, isAPOfLengthFree_image_add_right]; exact hf

/-- `r k N` is attained inside `{0, ..., N - 1}`. -/
theorem exists_card_eq_r_range (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  classical
  obtain ⟨T, hT, hf, hc⟩ := exists_card_eq_r k N
  refine ⟨T.image (· - 1), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_Icc.1 (hT hn)
    rw [Finset.mem_range]; omega
  · have : (· + 1) '' ((T.image (· - 1) : Finset ℕ) : Set ℕ) = (T : Set ℕ) := by
      ext x
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
      constructor
      · rintro ⟨n, hn, rfl⟩
        have := Finset.mem_Icc.1 (hT hn)
        rwa [Nat.sub_add_cancel this.1]
      · intro hx
        have := Finset.mem_Icc.1 (hT hx)
        exact ⟨x, hx, Nat.sub_add_cancel this.1⟩
    rw [← isAPOfLengthFree_image_add_right 1, this]; exact hf
  · rw [← hc]
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    have := Finset.mem_Icc.1 (hT hx)
    have := Finset.mem_Icc.1 (hT hy)
    simp only at hxy
    omega

/-! ### Subadditivity -/

/-- Subadditivity in `N`. -/
theorem r_add_le (k M N : ℕ) : r k (M + N) ≤ r k M + r k N := by
  classical
  obtain ⟨S, hS, hf, hc⟩ := exists_card_eq_r k (M + N)
  rw [← hc, ← Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)]
  refine Nat.add_le_add (card_le_r ?_ ?_) (card_le_r_of_subset_Ioc (m := M) ?_ ?_)
  · intro x hx
    have h1 := Finset.mem_filter.1 hx
    have := Finset.mem_Icc.1 (hS h1.1)
    rw [Finset.mem_Icc]; omega
  · exact isAPOfLengthFree_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hf
  · intro x hx
    have h1 := Finset.mem_filter.1 hx
    have := Finset.mem_Icc.1 (hS h1.1)
    rw [Finset.mem_Ioc]; omega
  · exact isAPOfLengthFree_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hf

/-! ### Decidable forms, for finite checks -/

/-- A decidable form of freeness for finite sets of naturals: test every pair `a < b` as the first two
terms of a progression. -/
theorem isAPOfLengthFree_finset_iff {S : Finset ℕ} {k : ℕ} (hk : 2 ≤ k) :
    (S : Set ℕ).IsAPOfLengthFree k ↔
      ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ i < k, a + i * (b - a) ∉ S := by
  rw [isAPOfLengthFree_iff hk]
  constructor
  · intro h a _ b _ hab
    by_contra hc
    refine h a (b - a) (by omega) fun i hi => ?_
    by_contra hni
    exact hc ⟨i, hi, hni⟩
  · intro h a d hd hmem
    have h0 := hmem 0 (by omega)
    have h1 := hmem 1 (by omega)
    obtain ⟨i, hi, hni⟩ := h (a + 0 * d) h0 (a + 1 * d) h1 (by omega)
    have e : a + 0 * d + i * (a + 1 * d - (a + 0 * d)) = a + i * d := by
      have : a + 1 * d - (a + 0 * d) = d := by omega
      rw [this]; omega
    rw [e] at hni
    exact hni (hmem i hi)

/-- Negated form of `isAPOfLengthFree_finset_iff`. -/
theorem not_isAPOfLengthFree_finset_iff {S : Finset ℕ} {k : ℕ} (hk : 2 ≤ k) :
    ¬ (S : Set ℕ).IsAPOfLengthFree k ↔
      ∃ a ∈ S, ∃ b ∈ S, a < b ∧ ∀ i < k, a + i * (b - a) ∈ S := by
  rw [isAPOfLengthFree_finset_iff hk]
  constructor
  · intro h
    by_contra hc
    refine h fun a ha b hb hab => ?_
    by_contra hni
    refine hc ⟨a, ha, b, hb, hab, fun i hi => ?_⟩
    by_contra hx
    exact hni ⟨i, hi, hx⟩
  · rintro ⟨a, ha, b, hb, hab, hall⟩ h
    obtain ⟨i, hi, hni⟩ := h a ha b hb hab
    exact hni (hall i hi)

/-- To bound `r k N` by `m` it is enough to see that no `(m + 1)`-element subset of `{1, ..., N}` is free. -/
theorem r_le_of_forall_powersetCard {k N m : ℕ}
    (h : ∀ S ∈ (Finset.Icc 1 N).powersetCard (m + 1), ¬ (S : Set ℕ).IsAPOfLengthFree k) :
    r k N ≤ m := by
  rw [r_le_iff]
  intro S hS hf
  by_contra hlt
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ S.card by omega)
  exact h T (Finset.mem_powersetCard.2 ⟨hTS.trans hS, hT⟩)
    (isAPOfLengthFree_mono (Finset.coe_subset.2 hTS) hf)

/-- Lower bound for `r k N` from an explicit witness, in a form that `decide` can check. -/
theorem le_r_of_witness {k N m : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hc : m ≤ S.card) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ i < k, a + i * (b - a) ∉ S) : m ≤ r k N :=
  hc.trans (card_le_r hS ((isAPOfLengthFree_finset_iff hk).2 hf))

/-- Upper bound for `r k N`, in a form that `decide` can check for small `N`: every `(m + 1)`-element
subset of `{1, ..., N}` contains a progression, given by its first two terms `a < b`. -/
theorem r_le_of_forall_powersetCard_exists {k N m : ℕ} (hk : 2 ≤ k)
    (h : ∀ S ∈ (Finset.Icc 1 N).powersetCard (m + 1),
      ∃ a ∈ S, ∃ b ∈ S, a < b ∧ ∀ i < k, a + i * (b - a) ∈ S) : r k N ≤ m :=
  r_le_of_forall_powersetCard fun S hS => (not_isAPOfLengthFree_finset_iff hk).2 (h S hS)

end LeanProofs
