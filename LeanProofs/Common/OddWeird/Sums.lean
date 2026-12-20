import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith


namespace LeanProofs.OddWeird

open Finset

/-- The subset sums of the weights `W`, including the empty sum. -/
def sums (W : Finset ℕ) : Finset ℕ := W.powerset.image (fun s => ∑ i ∈ s, i)

theorem mem_sums {W : Finset ℕ} {t : ℕ} : t ∈ sums W ↔ ∃ s ⊆ W, ∑ i ∈ s, i = t := by
  simp [sums]

theorem zero_mem_sums (W : Finset ℕ) : 0 ∈ sums W := mem_sums.2 ⟨∅, empty_subset _, by simp⟩

theorem total_mem_sums (W : Finset ℕ) : (∑ i ∈ W, i) ∈ sums W := mem_sums.2 ⟨W, subset_refl _, rfl⟩

theorem le_total_of_mem_sums {W : Finset ℕ} {t : ℕ} (h : t ∈ sums W) : t ≤ ∑ i ∈ W, i := by
  obtain ⟨s, hs, rfl⟩ := mem_sums.1 h
  exact sum_le_sum_of_subset hs

theorem sums_mono {V W : Finset ℕ} (h : V ⊆ W) : sums V ⊆ sums W := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_sums.1 ht
  exact mem_sums.2 ⟨s, hs.trans h, rfl⟩

/-- Complementation inside `sums W`. -/
theorem sums_compl {W : Finset ℕ} {t : ℕ} (h : t ∈ sums W) : (∑ i ∈ W, i) - t ∈ sums W := by
  obtain ⟨s, hs, rfl⟩ := mem_sums.1 h
  refine mem_sums.2 ⟨W \ s, sdiff_subset, ?_⟩
  rw [← sum_sdiff hs]; omega

theorem sums_insert {W : Finset ℕ} {x : ℕ} (hx : x ∉ W) :
    sums (insert x W) = sums W ∪ (sums W).image (· + x) := by
  ext t
  simp only [mem_union, mem_image, mem_sums]
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_cases hxs : x ∈ s
    · right
      refine ⟨∑ i ∈ s.erase x, i, ⟨s.erase x, ?_, rfl⟩, ?_⟩
      · intro y hy
        have hy' := mem_erase.1 hy
        rcases mem_insert.1 (hs hy'.2) with h | h
        · exact absurd h hy'.1
        · exact h
      · rw [sum_erase_add _ _ hxs]
    · left
      refine ⟨s, ?_, rfl⟩
      intro y hy
      rcases mem_insert.1 (hs hy) with h | h
      · exact absurd (h ▸ hy) hxs
      · exact h
  · rintro (⟨s, hs, rfl⟩ | ⟨u, ⟨s, hs, rfl⟩, rfl⟩)
    · exact ⟨s, hs.trans (subset_insert _ _), rfl⟩
    · refine ⟨insert x s, insert_subset_insert _ hs, ?_⟩
      rw [sum_insert (fun h => hx (hs h)), add_comm]

theorem mem_sums_insert {W : Finset ℕ} {x t : ℕ} (hx : x ∉ W) :
    t ∈ sums (insert x W) ↔ t ∈ sums W ∨ (x ≤ t ∧ t - x ∈ sums W) := by
  rw [sums_insert hx, mem_union, mem_image]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by simpa using hu⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t - x, h2, by omega⟩

/-- Sums over a disjoint union: one sum from each part. -/
theorem add_mem_sums_union {V W : Finset ℕ} (hVW : Disjoint V W) {a b : ℕ} (ha : a ∈ sums V)
    (hb : b ∈ sums W) : a + b ∈ sums (V ∪ W) := by
  obtain ⟨s, hs, rfl⟩ := mem_sums.1 ha
  obtain ⟨u, hu, rfl⟩ := mem_sums.1 hb
  refine mem_sums.2 ⟨s ∪ u, union_subset_union hs hu, ?_⟩
  rw [sum_union (hVW.mono hs hu)]

theorem mem_sums_union {V W : Finset ℕ} (hVW : Disjoint V W) {t : ℕ} :
    t ∈ sums (V ∪ W) ↔ ∃ a ∈ sums V, ∃ b ∈ sums W, a + b = t := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_sums.1 h
    refine ⟨∑ i ∈ s.filter (· ∈ V), i, mem_sums.2 ⟨_, fun y hy => (mem_filter.1 hy).2, rfl⟩,
      ∑ i ∈ s.filter (· ∉ V), i, mem_sums.2 ⟨_, fun y hy => ?_, rfl⟩, ?_⟩
    · have := mem_filter.1 hy
      rcases mem_union.1 (hs this.1) with h | h
      · exact absurd h this.2
      · exact h
    · exact sum_filter_add_sum_filter_not s (· ∈ V) _
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact add_mem_sums_union hVW ha hb

theorem sums_image_mul {W : Finset ℕ} {c : ℕ} (hc : 0 < c) :
    sums (W.image (c * ·)) = (sums W).image (c * ·) := by
  have inj : Function.Injective (c * · : ℕ → ℕ) := fun a b h => Nat.eq_of_mul_eq_mul_left hc h
  ext t
  simp only [mem_image, mem_sums]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s', hs', rfl⟩ := subset_image_iff.1 hs
    exact ⟨∑ i ∈ s', i, ⟨s', hs', rfl⟩, by rw [sum_image (fun a _ b _ h => inj h), mul_sum]⟩
  · rintro ⟨u, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s.image (c * ·), image_subset_image hs, ?_⟩
    rw [sum_image (fun a _ b _ h => inj h), mul_sum]

theorem sum_image_mul {W : Finset ℕ} {c : ℕ} (hc : 0 < c) :
    ∑ i ∈ W.image (c * ·), i = c * ∑ i ∈ W, i := by
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hc h), mul_sum]

/-! ### Gaps -/

/-- Every `y < top` has an element of `S` in `(y, y + g]`. -/
def GapAll (S : Finset ℕ) (top g : ℕ) : Prop := ∀ y, y < top → ∃ z ∈ S, y < z ∧ z ≤ y + g

/-- The gap after `y` in `S`: the distance to the next element of `S`, or `0` if there is none. -/
def nextGap (S : Finset ℕ) (y : ℕ) : ℕ := ((S.filter (y < ·)).image (· - y)).min.untopD 0

/-- The largest difference between successive elements of `S` (`0` if `S` has at most one element). -/
def maxGap (S : Finset ℕ) : ℕ := S.sup (nextGap S)

theorem nextGap_le_iff {S : Finset ℕ} {y g : ℕ} (hy : ∃ z ∈ S, y < z) :
    nextGap S y ≤ g ↔ ∃ z ∈ S, y < z ∧ z ≤ y + g := by
  obtain ⟨z0, hz0, hyz0⟩ := hy
  have hne : ((S.filter (y < ·)).image (· - y)).Nonempty :=
    ⟨z0 - y, mem_image.2 ⟨z0, mem_filter.2 ⟨hz0, hyz0⟩, rfl⟩⟩
  obtain ⟨w, hw⟩ := Finset.min_of_nonempty hne
  have hwmem : w ∈ ((S.filter (y < ·)).image (· - y)) := Finset.mem_of_min hw
  unfold nextGap
  rw [hw, WithTop.untopD_coe]
  constructor
  · intro hwg
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hwmem
    have := mem_filter.1 hz
    exact ⟨z, this.1, this.2, by omega⟩
  · rintro ⟨z, hz, hyz, hzg⟩
    have : w ≤ z - y := Finset.min_le_of_eq (mem_image.2 ⟨z, mem_filter.2 ⟨hz, hyz⟩, rfl⟩) hw
    omega

theorem maxGap_le_iff {S : Finset ℕ} {g : ℕ} :
    maxGap S ≤ g ↔ ∀ y ∈ S, (∃ z ∈ S, y < z) → ∃ z ∈ S, y < z ∧ z ≤ y + g := by
  unfold maxGap
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun y _ => ?_
  constructor
  · intro h hz; exact (nextGap_le_iff hz).1 h
  · intro h
    by_cases hz : ∃ z ∈ S, y < z
    · exact (nextGap_le_iff hz).2 (h hz)
    · have : (S.filter (y < ·)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro z hz' hyz; exact hz ⟨z, hz', hyz⟩
      simp [nextGap, this]

/-- For a set containing `0` with largest element `top`, the gap bound in the two forms. -/
theorem maxGap_le_iff_gapAll {S : Finset ℕ} {top g : ℕ} (h0 : 0 ∈ S) (htop : top ∈ S)
    (hle : ∀ z ∈ S, z ≤ top) : maxGap S ≤ g ↔ GapAll S top g := by
  rw [maxGap_le_iff]
  constructor
  · intro h y hy
    have hne : (S.filter (· ≤ y)).Nonempty := ⟨0, mem_filter.2 ⟨h0, Nat.zero_le _⟩⟩
    obtain ⟨w, hwS, hwy, hwmax⟩ : ∃ w ∈ S, w ≤ y ∧ ∀ z ∈ S, z ≤ y → z ≤ w :=
      ⟨_, (mem_filter.1 (max'_mem _ hne)).1, (mem_filter.1 (max'_mem _ hne)).2,
        fun z hz hzy => le_max' _ z (mem_filter.2 ⟨hz, hzy⟩)⟩
    obtain ⟨z, hzS, hwz, hzg⟩ := h w hwS ⟨top, htop, by omega⟩
    refine ⟨z, hzS, ?_, by omega⟩
    by_contra hzy
    have : z ≤ w := hwmax z hzS (by omega)
    omega
  · intro h y hyS ⟨z, hzS, hyz⟩
    exact h y (lt_of_lt_of_le hyz (hle z hzS))

theorem maxGap_sums_le_iff {W : Finset ℕ} {g : ℕ} :
    maxGap (sums W) ≤ g ↔ GapAll (sums W) (∑ i ∈ W, i) g :=
  maxGap_le_iff_gapAll (zero_mem_sums W) (total_mem_sums W) (fun _ h => le_total_of_mem_sums h)

theorem gapAll_maxGap (W : Finset ℕ) : GapAll (sums W) (∑ i ∈ W, i) (maxGap (sums W)) :=
  maxGap_sums_le_iff.1 le_rfl

theorem GapAll.mono {S S' : Finset ℕ} {top g g' : ℕ} (h : GapAll S top g) (hS : S ⊆ S') (hg : g ≤ g') :
    GapAll S' top g' := by
  intro y hy
  obtain ⟨z, hz, h1, h2⟩ := h y hy
  exact ⟨z, hS hz, h1, by omega⟩

/-- The gap recurrence: adjoining a weight `x` to weights of total `S` with gap bound `G` gives the gap bound
`max(G, x - S)`. -/
theorem gapAll_insert {W : Finset ℕ} {x g : ℕ} (hx : x ∉ W) (h : GapAll (sums W) (∑ i ∈ W, i) g) :
    GapAll (sums (insert x W)) (∑ i ∈ insert x W, i) (max g (x - ∑ i ∈ W, i)) := by
  rw [sum_insert hx]
  intro y hy
  set S := ∑ i ∈ W, i
  by_cases h1 : y < S
  · obtain ⟨z, hz, h2, h3⟩ := h y h1
    exact ⟨z, sums_mono (subset_insert _ _) hz, h2, by omega⟩
  · by_cases h2 : y < x
    · refine ⟨x, (mem_sums_insert hx).2 (Or.inr ⟨le_rfl, by simpa using zero_mem_sums W⟩), h2, ?_⟩
      omega
    · obtain ⟨z, hz, h3, h4⟩ := h (y - x) (by omega)
      refine ⟨z + x, (mem_sums_insert hx).2 (Or.inr ⟨by omega, by simpa using hz⟩), by omega, ?_⟩
      omega

/-- Adjoining weights that never exceed the current total keeps the gap bound. -/
theorem gapAll_union_small {W V : Finset ℕ} {g : ℕ} (hVW : Disjoint W V)
    (hV : ∀ x ∈ V, x ≤ ∑ i ∈ W, i) (h : GapAll (sums W) (∑ i ∈ W, i) g) :
    GapAll (sums (W ∪ V)) (∑ i ∈ W ∪ V, i) g := by
  induction V using Finset.induction_on with
  | empty => simpa using h
  | insert x V hxV ih =>
    have hdis : Disjoint W V := hVW.mono_right (subset_insert _ _)
    have ih' := ih hdis (fun y hy => hV y (mem_insert_of_mem hy))
    have hxW : x ∉ W := fun hx => disjoint_left.1 hVW hx (mem_insert_self _ _)
    have hx' : x ∉ W ∪ V := by
      rw [mem_union]; rintro (h | h)
      · exact hxW h
      · exact hxV h
    rw [union_insert]
    have := gapAll_insert hx' ih'
    have hle : x - ∑ i ∈ W ∪ V, i = 0 := by
      have h1 := hV x (mem_insert_self _ _)
      have h2 : ∑ i ∈ W, i ≤ ∑ i ∈ W ∪ V, i := sum_le_sum_of_subset subset_union_left
      omega
    rw [hle, max_eq_left (Nat.zero_le _)] at this
    exact this

theorem gapAll_image_mul {W : Finset ℕ} {c g : ℕ} (hc : 0 < c) (h : GapAll (sums W) (∑ i ∈ W, i) g) :
    GapAll (sums (W.image (c * ·))) (∑ i ∈ W.image (c * ·), i) (c * g) := by
  rw [sums_image_mul hc, sum_image_mul hc]
  intro y hy
  have hq : y / c < ∑ i ∈ W, i := by
    rw [Nat.div_lt_iff_lt_mul hc]; rw [mul_comm] at hy; exact hy
  obtain ⟨z, hz, h1, h2⟩ := h (y / c) hq
  refine ⟨c * z, mem_image.2 ⟨z, hz, rfl⟩, ?_, ?_⟩
  · have := Nat.lt_mul_div_succ y hc
    have : c * (y / c + 1) ≤ c * z := Nat.mul_le_mul_left c h1
    linarith
  · have h3 : c * z ≤ c * (y / c + g) := Nat.mul_le_mul_left c h2
    have h4 : c * (y / c) ≤ y := Nat.mul_div_le y c
    rw [mul_add] at h3
    omega

/-! ### Intervals -/

/-- `S` contains every integer of `[B, top - B]`, written without truncated subtraction. -/
def IntervalIn (S : Finset ℕ) (B top : ℕ) : Prop := ∀ y, B ≤ y → y + B ≤ top → y ∈ S

/-- If the sums of `W` contain `[B, S - B]` and `x ≤ S - 2B + 1`, the sums of `W ∪ {x}` contain
`[B, S + x - B]`. -/
theorem interval_insert {W : Finset ℕ} {x B : ℕ} (hx : x ∉ W) (h : IntervalIn (sums W) B (∑ i ∈ W, i))
    (hxle : x + 2 * B ≤ (∑ i ∈ W, i) + 1) : IntervalIn (sums (insert x W)) B (∑ i ∈ insert x W, i) := by
  rw [sum_insert hx]
  intro y hy1 hy2
  rw [mem_sums_insert hx]
  by_cases h1 : y + B ≤ ∑ i ∈ W, i
  · exact Or.inl (h y hy1 h1)
  · exact Or.inr ⟨by omega, h (y - x) (by omega) (by omega)⟩

/-- Translates of an interval `[B, L - B] ⊆ S₁` by `c • S₂`, where `S₂` contains `0` and has gaps at most `g` with `c * g ≤ L - 2B + 1`, cover `[B, L - B + c * top₂]`, every point being a
sum `a + c * b` with `a ∈ S₁`, `b ∈ S₂`. -/
theorem interval_translates {S₁ S₂ : Finset ℕ} {B L top₂ c g : ℕ} (h1 : IntervalIn S₁ B L)
    (h0 : 0 ∈ S₂) (h2 : GapAll S₂ top₂ g) (hcg : c * g + 2 * B ≤ L + 1) :
    ∀ y, B ≤ y → y + B ≤ L + c * top₂ → ∃ a ∈ S₁, ∃ b ∈ S₂, a + c * b = y := by
  intro y hy1 hy2
  have hne : (S₂.filter (fun s => c * s + B ≤ y)).Nonempty := ⟨0, mem_filter.2 ⟨h0, by simpa using hy1⟩⟩
  obtain ⟨w, hw1, hw2, hwmax⟩ : ∃ w ∈ S₂, c * w + B ≤ y ∧ ∀ s ∈ S₂, c * s + B ≤ y → s ≤ w :=
    ⟨_, (mem_filter.1 (max'_mem _ hne)).1, (mem_filter.1 (max'_mem _ hne)).2,
      fun s hs hc => le_max' _ s (mem_filter.2 ⟨hs, hc⟩)⟩
  by_cases hwt : w < top₂
  · obtain ⟨z, hz, hwz, hzg⟩ := h2 w hwt
    have hz' : ¬ (c * z + B ≤ y) := by
      intro hc
      have := hwmax z hz hc
      omega
    have : c * z ≤ c * (w + g) := Nat.mul_le_mul_left c hzg
    rw [mul_add] at this
    refine ⟨y - c * w, h1 _ (by omega) (by omega), w, hw1, by omega⟩
  · have : c * top₂ ≤ c * w := Nat.mul_le_mul_left c (by omega)
    refine ⟨y - c * w, h1 _ (by omega) ?_, w, hw1, by omega⟩
    omega

end LeanProofs.OddWeird
