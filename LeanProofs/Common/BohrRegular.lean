import LeanProofs.Common.BohrSize
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds


open Finset

namespace LeanProofs.FinAnalysis

/-- Finite Vitali selection on the line, in the form used for RP Lemma 2.1(b): from a finite family of
intervals with centres `c i` and radii `ρ i > 0`, select greedily the longest remaining interval and discard
those meeting it. The selected intervals are pairwise disjoint (`ρ i + ρ j ≤ |c i - c j|`) and every interval
of the family meets a selected one that is at least as long. -/
theorem finite_vitali {ι : Type*} [DecidableEq ι] (c ρ : ι → ℝ) (t : Finset ι)
    (hρ : ∀ i ∈ t, 0 < ρ i) :
    ∃ S ⊆ t, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ i + ρ j ≤ |c i - c j|) ∧
      ∀ i ∈ t, ∃ j ∈ S, ρ i ≤ ρ j ∧ |c i - c j| < ρ i + ρ j := by
  induction t using Finset.strongInduction with
  | H t ih =>
    rcases t.eq_empty_or_nonempty with ht | ht
    · exact ⟨∅, empty_subset _, by simp, by simp [ht]⟩
    obtain ⟨j₀, hj₀t, hj₀max⟩ := t.exists_max_image ρ ht
    set t' := t.filter (fun i => ρ i + ρ j₀ ≤ |c i - c j₀|) with ht'
    have hj₀ : j₀ ∉ t' := by
      rw [ht', mem_filter]
      rintro ⟨_, h⟩
      have := hρ j₀ hj₀t
      simp at h; linarith
    have hsub : t' ⊂ t := Finset.filter_ssubset.2 ⟨j₀, hj₀t, fun h => hj₀ (mem_filter.2 ⟨hj₀t, h⟩)⟩
    obtain ⟨S', hS't', hS'd, hS'c⟩ :=
      ih t' hsub (fun i hi => hρ i (filter_subset _ _ hi))
    refine ⟨insert j₀ S', ?_, ?_, ?_⟩
    · exact insert_subset hj₀t (hS't'.trans (filter_subset _ _))
    · intro i hi j hj hij
      rw [mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij
      · have := (mem_filter.1 (hS't' hj)).2
        rw [abs_sub_comm]; linarith
      · exact (mem_filter.1 (hS't' hi)).2
      · exact hS'd i hi j hj hij
    · intro i hi
      by_cases hit : i ∈ t'
      · obtain ⟨j, hj, h1, h2⟩ := hS'c i hit
        exact ⟨j, mem_insert_of_mem hj, h1, h2⟩
      · refine ⟨j₀, mem_insert_self _ _, hj₀max i hi, ?_⟩
        rw [ht', mem_filter, not_and, not_le] at hit
        exact hit hi

/-- A segment covered by finitely many open intervals is no longer than their total length. -/
theorem sub_le_sum_of_subset_biUnion_Ioo {ι : Type*} (S : Finset ι) (c R : ι → ℝ)
    (hR : ∀ j ∈ S, 0 ≤ R j) {a b : ℝ}
    (h : Set.Icc a b ⊆ ⋃ j ∈ S, Set.Ioo (c j - R j) (c j + R j)) :
    b - a ≤ ∑ j ∈ S, 2 * R j := by
  have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) h
  have h2 := MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) S
    (fun j => Set.Ioo (c j - R j) (c j + R j))
  rw [Real.volume_Icc] at h1
  simp only [Real.volume_Ioo] at h2
  have h3 : ∑ j ∈ S, ENNReal.ofReal (c j + R j - (c j - R j)) = ENNReal.ofReal (∑ j ∈ S, 2 * R j) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => by linarith [hR j hj])]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  rw [h3] at h2
  have := h1.trans h2
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j hj => by linarith [hR j hj])).1 this

/-- Increments of a monotone function over pairwise disjoint segments inside `[A, B]` add up to at most
its increment over `[A, B]`. -/
theorem sum_sub_le_of_monotone {φ : ℝ → ℝ} (hφ : Monotone φ) {ι : Type*} [DecidableEq ι]
    (l r : ι → ℝ) (S : Finset ι) :
    ∀ (A B : ℝ), A ≤ B → (∀ i ∈ S, l i ≤ r i) → (∀ i ∈ S, A ≤ l i) → (∀ i ∈ S, r i ≤ B) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i < l j ∨ r j < l i) →
      ∑ i ∈ S, (φ (r i) - φ (l i)) ≤ φ B - φ A := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro A B hAB hlr hA hB hd
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, sum_empty]; linarith [hφ hAB]
    obtain ⟨i, hiS, himax⟩ := S.exists_max_image l hS
    have hrest : ∀ j ∈ S.erase i, r j ≤ l i := by
      intro j hj
      obtain ⟨hji, hjS⟩ := mem_erase.1 hj
      rcases hd j hjS i hiS hji with h | h
      · exact h.le
      · have := himax j hjS
        have := hlr i hiS
        linarith
    have hih := ih (S.erase i) (erase_ssubset hiS) A (l i) (hA i hiS)
      (fun j hj => hlr j (mem_of_mem_erase hj)) (fun j hj => hA j (mem_of_mem_erase hj)) hrest
      (fun j hj k hk hjk => hd j (mem_of_mem_erase hj) k (mem_of_mem_erase hk) hjk)
    rw [← add_sum_erase S _ hiS]
    have := hφ (hB i hiS)
    linarith

/-! ### Regular dilates -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `φ(y) = log |V_{e^y}|` for `V = V(Γ, r)` (RS line 179, RP line 339). -/
noncomputable def logCardDilate (Γ : Finset (AddChar G ℂ)) (r y : ℝ) : ℝ :=
  Real.log ((bohr Γ (Real.exp y * r)).card : ℝ)

theorem card_bohr_pos (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : ℝ) < (bohr Γ ρ).card := by
  exact_mod_cast (bohr_nonempty Γ hρ).card_pos

theorem monotone_logCardDilate (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : 0 < r) :
    Monotone (logCardDilate Γ r) := by
  intro y y' hyy'
  unfold logCardDilate
  apply Real.log_le_log (card_bohr_pos Γ (by positivity))
  exact_mod_cast Finset.card_le_card (bohr_mono Γ (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 hyy') hr.le))

/-- The total variation of `φ` on `[-log 2, 0]` is at most `d log 8` (from eq. (2b)). -/
theorem logCardDilate_variation (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : 0 < r) :
    logCardDilate Γ r 0 - logCardDilate Γ r (-Real.log 2) ≤ Γ.card * Real.log 8 := by
  unfold logCardDilate
  rw [Real.exp_zero, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  have h := card_bohr_le_eight_pow_mul Γ hr
  have hR : ((bohr Γ r).card : ℝ) ≤ (8 : ℝ) ^ Γ.card * ((bohr Γ (r / 2)).card : ℝ) := by
    exact_mod_cast h
  have e : (2 : ℝ)⁻¹ * r = r / 2 := by ring
  rw [e]
  have hpos := card_bohr_pos Γ (by positivity : (0 : ℝ) ≤ r / 2)
  have := Real.log_le_log (card_bohr_pos Γ hr.le) hR
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow] at this
  linarith

/-- A failure of `50`-regularity at `V_{e^y}` gives a jump of `φ` (RP line 339): a nonzero `h` with
`|h| ≤ 1/49` and `|φ(y + h) - φ(y)| ≥ 25 d |h|`. It also forces `d ≥ 1`. -/
theorem exists_jump_of_not_isRegularC {Γ : Finset (AddChar G ℂ)} {r : ℝ} (hr : 0 < r) (y : ℝ)
    (hreg : ¬ IsRegularC 50 Γ (Real.exp y * r)) :
    0 < Γ.card ∧ ∃ h : ℝ, h ≠ 0 ∧ |h| ≤ 1 / 49 ∧
      25 * (Γ.card : ℝ) * |h| ≤ |logCardDilate Γ r (y + h) - logCardDilate Γ r y| := by
  unfold IsRegularC at hreg
  push Not at hreg
  obtain ⟨u, hu, hgt⟩ := hreg
  set d : ℝ := (Γ.card : ℝ) with hddef
  set N0 : ℝ := ((bohr Γ (Real.exp y * r)).card : ℝ) with hN0
  have hN0pos : 0 < N0 := card_bohr_pos Γ (by positivity)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [add_zero, one_mul, ← hN0, div_self hN0pos.ne'] at hgt
    simp at hgt
  have hd : 0 < Γ.card := by
    rcases Nat.eq_zero_or_pos Γ.card with h | h
    · exfalso
      rw [hddef, h] at hu
      simp at hu
      exact hu0 hu
    · exact h
  have hd1 : (1 : ℝ) ≤ d := by rw [hddef]; exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hux : 50 * d * |u| ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hu; linarith
  have hu50 : |u| ≤ 1 / 50 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [abs_nonneg u]
  have hu1 : -(1 / 50) ≤ u ∧ u ≤ 1 / 50 := abs_le.1 hu50
  have h1u : 0 < 1 + u := by linarith
  refine ⟨hd, Real.log (1 + u), ?_, ?_⟩
  · exact Real.log_ne_zero_of_pos_of_ne_one h1u (by intro h; apply hu0; linarith)
  set h := Real.log (1 + u) with hhdef
  have hexp : (1 + u) * (Real.exp y * r) = Real.exp (y + h) * r := by
    rw [Real.exp_add, hhdef, Real.exp_log h1u]; ring
  rw [hexp] at hgt
  set N1 : ℝ := ((bohr Γ (Real.exp (y + h) * r)).card : ℝ) with hN1
  have hN1pos : 0 < N1 := card_bohr_pos Γ (by positivity)
  have hdiff : logCardDilate Γ r (y + h) - logCardDilate Γ r y = Real.log (N1 / N0) := by
    unfold logCardDilate
    rw [Real.log_div hN1pos.ne' hN0pos.ne']
  rw [hdiff]
  have hlow := Real.one_sub_inv_le_log_of_pos h1u
  have hupp := Real.log_le_sub_one_of_pos h1u
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · -- `u < 0`
    have hle : N1 ≤ N0 := by
      rw [hN1, hN0]
      exact_mod_cast Finset.card_le_card (bohr_mono Γ (by rw [← hexp]; nlinarith [mul_pos (Real.exp_pos y) hr]))
    have hR1 : N1 / N0 ≤ 1 := (div_le_one hN0pos).2 hle
    rw [abs_of_nonpos (by linarith : N1 / N0 - 1 ≤ 0), abs_of_neg hneg] at hgt
    have hRpos : 0 < N1 / N0 := div_pos hN1pos hN0pos
    have hlog := Real.log_le_sub_one_of_pos hRpos
    have hlogneg : Real.log (N1 / N0) ≤ 0 := Real.log_nonpos hRpos.le hR1
    rw [abs_of_nonpos hlogneg]
    have hh : h ≤ 0 := by rw [hhdef]; exact Real.log_nonpos h1u.le (by linarith)
    have hhb : -h ≤ 50 / 49 * -u := by
      have : (1 + u)⁻¹ ≤ 50 / 49 := by
        rw [inv_le_comm₀ h1u (by norm_num)]; linarith
      have e : -h ≤ (1 + u)⁻¹ - 1 := by linarith
      have e2 : (1 + u)⁻¹ - 1 = (1 + u)⁻¹ * -u := by field_simp; ring
      rw [e2] at e
      nlinarith
    rw [abs_of_nonpos hh]
    refine ⟨by nlinarith, ?_⟩
    nlinarith
  · -- `u > 0`
    have hle : N0 ≤ N1 := by
      rw [hN1, hN0]
      exact_mod_cast Finset.card_le_card (bohr_mono Γ (by rw [← hexp]; nlinarith [mul_pos (Real.exp_pos y) hr]))
    have hR1 : 1 ≤ N1 / N0 := (one_le_div hN0pos).2 hle
    rw [abs_of_nonneg (by linarith : 0 ≤ N1 / N0 - 1), abs_of_pos hpos] at hgt
    have hlogpos : 0 ≤ Real.log (N1 / N0) := Real.log_nonneg hR1
    rw [abs_of_nonneg hlogpos]
    have hh : 0 ≤ h := by rw [hhdef]; exact Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hh]
    refine ⟨by linarith, ?_⟩
    set x := 50 * d * u with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := by rw [hx]; rw [abs_of_pos hpos] at hux; exact hux
    have h1x : Real.log (1 + x) ≤ Real.log (N1 / N0) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2x : x / 2 ≤ Real.log (1 + x) := by
      have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + x)
      have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
      rw [e] at this
      have : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left hx0.le (by linarith) (by linarith)
      linarith
    have hhu : h ≤ u := by linarith
    nlinarith


theorem exists_isRegularC_fifty_one (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ s ≤ 1 ∧ IsRegularC 50 Γ (s * r) := by
  classical
  by_contra hcon
  push Not at hcon
  have hlog2 : (6931 : ℝ) / 10000 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  have hlog2' : Real.log 2 < (6932 : ℝ) / 10000 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -64 / 100 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -4 / 100 := ⟨_, rfl⟩
  have hfail : ∀ y ∈ Set.Icc a b, ¬ IsRegularC 50 Γ (Real.exp y * r) := by
    intro y hy
    apply hcon
    · have : Real.exp (-Real.log 2) ≤ Real.exp y := Real.exp_le_exp.2 (by linarith [(Set.mem_Icc.1 hy).1])
      rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at this
    · exact Real.exp_le_one_iff.2 (by linarith [(Set.mem_Icc.1 hy).2])
  have hd : 0 < Γ.card :=
    (exists_jump_of_not_isRegularC hr a (hfail a ⟨le_rfl, by rw [ha, hb]; norm_num⟩)).1
  have hJ : ∀ y : Set.Icc a b, ∃ h : ℝ, h ≠ 0 ∧ |h| ≤ 1 / 49 ∧
      25 * (Γ.card : ℝ) * |h| ≤ |logCardDilate Γ r (y + h) - logCardDilate Γ r y| :=
    fun y => (exists_jump_of_not_isRegularC hr y (hfail y y.2)).2
  choose H hH0 hHb hHj using hJ
  have hHpos : ∀ y, 0 < |H y| := fun y => abs_pos.2 (hH0 y)
  set c : Set.Icc a b → ℝ := fun y => (y : ℝ) + H y / 2 with hc
  set ρ : Set.Icc a b → ℝ := fun y => |H y| with hρ
  have hhalf : ∀ y, H y / 2 < |H y| ∧ -|H y| < H y / 2 := by
    intro y
    have h1 := le_abs_self (H y)
    have h2 := neg_abs_le (H y)
    have h3 := hHpos y
    constructor <;> linarith
  let U : Set.Icc a b → Set ℝ := fun y => Set.Ioo (c y - ρ y) (c y + ρ y)
  have hcov : Set.Icc a b ⊆ ⋃ y, U y := by
    intro x hx
    refine Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    obtain ⟨h1, h2⟩ := hhalf ⟨x, hx⟩
    simp only [U, hc, hρ, Set.mem_Ioo]
    constructor <;> linarith
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U (fun y => isOpen_Ioo) hcov
  obtain ⟨S, hSt, hSd, hSc⟩ := finite_vitali c ρ t (fun i _ => hHpos i)
  -- the length count
  have hlen : b - a ≤ ∑ j ∈ S, 2 * (3 * ρ j) := by
    refine sub_le_sum_of_subset_biUnion_Ioo S c (fun j => 3 * ρ j)
      (fun j _ => by have := hHpos j; simp only [hρ]; linarith) ?_
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
    obtain ⟨j, hj, hij, hcij⟩ := hSc i hi
    refine Set.mem_iUnion₂.2 ⟨j, hj, ?_⟩
    simp only [U, Set.mem_Ioo] at hxi
    have habs := abs_lt.1 hcij
    simp only [Set.mem_Ioo]
    constructor <;> linarith [hxi.1, hxi.2, habs.1, habs.2]
  -- the variation count
  set lo : Set.Icc a b → ℝ := fun j => min (j : ℝ) (j + H j) with hlo
  set hi' : Set.Icc a b → ℝ := fun j => max (j : ℝ) (j + H j) with hhi
  have hseg : ∀ j, c j - ρ j < lo j ∧ hi' j < c j + ρ j := by
    intro j
    obtain ⟨h1, h2⟩ := hhalf j
    simp only [hlo, hhi, hc, hρ]
    constructor
    · rw [lt_min_iff]; constructor <;> linarith
    · rw [max_lt_iff]; constructor <;> linarith
  have hmono := monotone_logCardDilate Γ hr
  have hvar := sum_sub_le_of_monotone hmono lo hi' S (-Real.log 2) 0 (by linarith)
    (fun j _ => min_le_max)
    (fun j _ => by
      have h1 := (Set.mem_Icc.1 j.2).1
      have h2 := (abs_le.1 (hHb j)).1
      show -Real.log 2 ≤ min (j : ℝ) (j + H j)
      rw [le_min_iff]
      constructor <;> linarith)
    (fun j _ => by
      have h1 := (Set.mem_Icc.1 j.2).2
      have h2 := (abs_le.1 (hHb j)).2
      show max (j : ℝ) (j + H j) ≤ 0
      rw [max_le_iff]
      constructor <;> linarith)
    (by
      intro i hiS j hjS hij
      have hd' := hSd i hiS j hjS hij
      obtain ⟨hi1, hi2⟩ := hseg i
      obtain ⟨hj1, hj2⟩ := hseg j
      rcases le_total (c i) (c j) with hcc | hcc
      · rw [abs_of_nonpos (by linarith)] at hd'
        left; linarith
      · rw [abs_of_nonneg (by linarith)] at hd'
        right; linarith)
  have hterm : ∀ j, 25 * (Γ.card : ℝ) * ρ j ≤
      logCardDilate Γ r (hi' j) - logCardDilate Γ r (lo j) := by
    intro j
    have := hHj j
    show 25 * (Γ.card : ℝ) * |H j| ≤ _
    rcases le_total 0 (H j) with h | h
    · have e1 : hi' j = j + H j := max_eq_right (by linarith)
      have e2 : lo j = j := min_eq_left (by linarith)
      rw [e1, e2]
      have hm := hmono (by linarith : (j : ℝ) ≤ j + H j)
      rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ logCardDilate Γ r (j + H j) - logCardDilate Γ r j)]
        at this
    · have e1 : hi' j = j := max_eq_left (by linarith)
      have e2 : lo j = j + H j := min_eq_right (by linarith)
      rw [e1, e2]
      have hm := hmono (by linarith : (j : ℝ) + H j ≤ j)
      have key : |logCardDilate Γ r (j + H j) - logCardDilate Γ r j| =
          logCardDilate Γ r j - logCardDilate Γ r (j + H j) := by
        rw [abs_of_nonpos (by linarith)]; ring
      linarith
  have htot := logCardDilate_variation Γ hr
  have hsum1 : ∑ j ∈ S, 25 * (Γ.card : ℝ) * ρ j ≤ (Γ.card : ℝ) * Real.log 8 :=
    ((Finset.sum_le_sum fun j _ => hterm j).trans hvar).trans htot
  have hsum2 : ∑ j ∈ S, 2 * (3 * ρ j) = 6 * ∑ j ∈ S, ρ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hsum3 : ∑ j ∈ S, 25 * (Γ.card : ℝ) * ρ j = 25 * (Γ.card : ℝ) * ∑ j ∈ S, ρ j := by
    rw [Finset.mul_sum]
  rw [hsum2] at hlen
  rw [hsum3] at hsum1
  have hdR : (0 : ℝ) < Γ.card := by exact_mod_cast hd
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [hlog8] at hsum1
  have hba : b - a = 6 / 10 := by rw [ha, hb]; norm_num
  rw [hba] at hlen
  -- `25 d (1/10) ≤ 25 d Σ ρ ≤ 3 d log 2`, so `5/2 ≤ 3 log 2 < 2.08`
  have : 25 * (Γ.card : ℝ) * (1 / 10) ≤ (Γ.card : ℝ) * (3 * Real.log 2) := by nlinarith
  nlinarith

/-- RP Lemma 2.1(b): for every `t > 0` there is `s ∈ [t/2, t]` with `V_s` `50`-regular, for any radius
`r > 0` (the paper: `0 < r ≤ 1`, `0 < t ≤ 1`; see `exists_isRegularC_fifty_dilate_of_presentation`). -/
theorem exists_isRegularC_fifty_dilate (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : 0 < t) : ∃ s : ℝ, t / 2 ≤ s ∧ s ≤ t ∧ IsRegularC 50 Γ (s * r) := by
  obtain ⟨s, hs1, hs2, hs⟩ := exists_isRegularC_fifty_one Γ (mul_pos ht hr)
  refine ⟨s * t, by nlinarith, by nlinarith, ?_⟩
  rwa [mul_assoc]

/-- `C`-regularity for a smaller constant implies it for a larger one. -/
theorem IsRegularC.mono {C C' : ℝ} (hC : 0 < C) (hCC' : C ≤ C') {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (h : IsRegularC C Γ ρ) : IsRegularC C' Γ ρ := by
  intro u hu
  rcases Nat.eq_zero_or_pos Γ.card with hd | hd
  · have : u = 0 := by rw [hd] at hu; simpa using hu
    have h0 := h u (by rw [this, hd]; simp)
    rw [hd] at h0 ⊢
    simpa using h0
  · have hdR : (0 : ℝ) < Γ.card := by exact_mod_cast hd
    have hu' : |u| ≤ 1 / (C * Γ.card) :=
      hu.trans (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hCC' hdR.le))
    exact (h u hu').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hdR.le) (abs_nonneg u))

/-- RP Lemma 2.1(b), exactly as stated: for a Bohr presentation `V = V(Γ, r)` (`|Γ| ≥ 1`, `0 < r ≤ 1`) and
`0 < t ≤ 1` there is `s ∈ [t/2, t]` with `V_s` `50`-regular. -/
theorem exists_isRegularC_fifty_dilate_of_presentation {Γ : Finset (AddChar G ℂ)} {r : ℝ}
    (hV : IsBohrPresentation Γ r) {t : ℝ} (ht : 0 < t) (_ht1 : t ≤ 1) :
    ∃ s : ℝ, t / 2 ≤ s ∧ s ≤ t ∧ IsRegularC 50 Γ (s * r) :=
  exists_isRegularC_fifty_dilate Γ hV.2.1 ht

/-- The `100`-regular form (RS line 177, "Such dilates exist for `0 < t ≤ 1`"; RP Lemma 2.1(b), "and hence
`100`-regular"): `V' ≺_t V` exists. -/
theorem exists_isRegular_dilate {Γ : Finset (AddChar G ℂ)} {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, t / 2 ≤ s ∧ s ≤ t ∧ IsRegular Γ (s * r) := by
  obtain ⟨s, h1, h2, h⟩ := exists_isRegularC_fifty_dilate Γ hr ht
  exact ⟨s, h1, h2, h.mono (by norm_num) (by norm_num)⟩

theorem exists_isRegular_dilate_of_presentation {Γ : Finset (AddChar G ℂ)} {r : ℝ}
    (hV : IsBohrPresentation Γ r) {t : ℝ} (ht : 0 < t) (_ht1 : t ≤ 1) :
    ∃ s : ℝ, t / 2 ≤ s ∧ s ≤ t ∧ IsRegular Γ (s * r) :=
  exists_isRegular_dilate hV.2.1 ht

end LeanProofs.FinAnalysis
