import LeanProofs.Common.BohrRegular


open Finset

namespace LeanProofs.Standalone.NonuniformCrootSisask

/-- `C`-regularity of a size function at radius `ρ`: `|F((1+u)ρ)/F(ρ) - 1| ≤ C d |u|` whenever
`|u| ≤ 1/(C d)`. -/
def RegC (F : ℝ → ℝ) (C d ρ : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 / (C * d) → |F ((1 + u) * ρ) / F ρ - 1| ≤ C * d * |u|

/-- `log F(e^y r)`. -/
noncomputable def logDil (F : ℝ → ℝ) (r y : ℝ) : ℝ := Real.log (F (Real.exp y * r))

section

variable {F : ℝ → ℝ} (hmono : Monotone F) (hpos : ∀ ρ, 0 ≤ ρ → 0 < F ρ)
include hmono hpos

theorem monotone_logDil {r : ℝ} (hr : 0 < r) : Monotone (logDil F r) := by
  intro y y' hyy'
  unfold logDil
  apply Real.log_le_log (hpos _ (by positivity))
  exact hmono (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hyy') hr.le)

/-- A failure of `50`-regularity at `F(e^y r)` gives a jump of `log F`: a nonzero `h` with `|h| ≤ 1/49`
and `|logDil(y + h) - logDil(y)| ≥ 25 d |h|` (as `exists_jump_of_not_isRegularC`). -/
theorem exists_jump_of_not_regC {d : ℝ} (hd1 : 1 ≤ d) {r : ℝ} (hr : 0 < r) (y : ℝ)
    (hreg : ¬ RegC F 50 d (Real.exp y * r)) :
    ∃ h : ℝ, h ≠ 0 ∧ |h| ≤ 1 / 49 ∧ 25 * d * |h| ≤ |logDil F r (y + h) - logDil F r y| := by
  unfold RegC at hreg
  push Not at hreg
  obtain ⟨u, hu, hgt⟩ := hreg
  set N0 : ℝ := F (Real.exp y * r) with hN0
  have hN0pos : 0 < N0 := hpos _ (by positivity)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [add_zero, one_mul, ← hN0, div_self hN0pos.ne'] at hgt
    simp at hgt
  have hdpos : (0 : ℝ) < d := by linarith
  have hux : 50 * d * |u| ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hu; linarith
  have hu50 : |u| ≤ 1 / 50 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [abs_nonneg u]
  have hu1 : -(1 / 50) ≤ u ∧ u ≤ 1 / 50 := abs_le.1 hu50
  have h1u : 0 < 1 + u := by linarith
  refine ⟨Real.log (1 + u), ?_, ?_⟩
  · exact Real.log_ne_zero_of_pos_of_ne_one h1u (by intro h; apply hu0; linarith)
  set h := Real.log (1 + u) with hhdef
  have hexp : (1 + u) * (Real.exp y * r) = Real.exp (y + h) * r := by
    rw [Real.exp_add, hhdef, Real.exp_log h1u]; ring
  rw [hexp] at hgt
  set N1 : ℝ := F (Real.exp (y + h) * r) with hN1
  have hN1pos : 0 < N1 := hpos _ (by positivity)
  have hdiff : logDil F r (y + h) - logDil F r y = Real.log (N1 / N0) := by
    unfold logDil
    rw [Real.log_div hN1pos.ne' hN0pos.ne']
  rw [hdiff]
  rcases lt_or_gt_of_ne hu0 with hneg | hpos'
  · -- `u < 0`
    have hle : N1 ≤ N0 := by
      rw [hN1, hN0]
      exact hmono (by rw [← hexp]; nlinarith [mul_pos (Real.exp_pos y) hr])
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
      have hlow := Real.one_sub_inv_le_log_of_pos h1u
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
      exact hmono (by rw [← hexp]; nlinarith [mul_pos (Real.exp_pos y) hr])
    have hR1 : 1 ≤ N1 / N0 := (one_le_div hN0pos).2 hle
    rw [abs_of_nonneg (by linarith : 0 ≤ N1 / N0 - 1), abs_of_pos hpos'] at hgt
    have hlogpos : 0 ≤ Real.log (N1 / N0) := Real.log_nonneg hR1
    rw [abs_of_nonneg hlogpos]
    have hh : 0 ≤ h := by rw [hhdef]; exact Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hh]
    have hupp := Real.log_le_sub_one_of_pos h1u
    refine ⟨by linarith, ?_⟩
    set x := 50 * d * u with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := by rw [hx]; rw [abs_of_pos hpos'] at hux; exact hux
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

/-- Some `s ∈ [1/2, 1]` makes `F` `50`-regular at `s r`, given the covering bound `F(r) ≤ 4^d F(r/2)`
(the proof of `exists_isRegularC_fifty_one` with `log 4` in place of `log 8`). -/
theorem exists_regC_fifty_one {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (hcov : F r ≤ (4 : ℝ) ^ d * F (r / 2)) :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ s ≤ 1 ∧ RegC F 50 d (s * r) := by
  classical
  by_contra hcon
  push Not at hcon
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 : (6931 : ℝ) / 10000 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  have hlog2' : Real.log 2 < (6932 : ℝ) / 10000 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -64 / 100 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -4 / 100 := ⟨_, rfl⟩
  have hfail : ∀ y ∈ Set.Icc a b, ¬ RegC F 50 d (Real.exp y * r) := by
    intro y hy
    apply hcon
    · have : Real.exp (-Real.log 2) ≤ Real.exp y := Real.exp_le_exp.2 (by linarith [(Set.mem_Icc.1 hy).1])
      rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at this
    · exact Real.exp_le_one_iff.2 (by linarith [(Set.mem_Icc.1 hy).2])
  have hJ : ∀ y : Set.Icc a b, ∃ h : ℝ, h ≠ 0 ∧ |h| ≤ 1 / 49 ∧
      25 * (d : ℝ) * |h| ≤ |logDil F r (y + h) - logDil F r y| :=
    fun y => exists_jump_of_not_regC hmono hpos hd1 hr y (hfail y y.2)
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
  have hcov' : Set.Icc a b ⊆ ⋃ y, U y := by
    intro x hx
    refine Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    obtain ⟨h1, h2⟩ := hhalf ⟨x, hx⟩
    simp only [U, hc, hρ, Set.mem_Ioo]
    constructor <;> linarith
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U (fun y => isOpen_Ioo) hcov'
  obtain ⟨S, hSt, hSd, hSc⟩ := LeanProofs.FinAnalysis.finite_vitali c ρ t (fun i _ => hHpos i)
  have hlen : b - a ≤ ∑ j ∈ S, 2 * (3 * ρ j) := by
    refine LeanProofs.FinAnalysis.sub_le_sum_of_subset_biUnion_Ioo S c (fun j => 3 * ρ j)
      (fun j _ => by have := hHpos j; simp only [hρ]; linarith) ?_
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
    obtain ⟨j, hj, hij, hcij⟩ := hSc i hi
    refine Set.mem_iUnion₂.2 ⟨j, hj, ?_⟩
    simp only [U, Set.mem_Ioo] at hxi
    have habs := abs_lt.1 hcij
    simp only [Set.mem_Ioo]
    constructor <;> linarith [hxi.1, hxi.2, habs.1, habs.2]
  set lo : Set.Icc a b → ℝ := fun j => min (j : ℝ) (j + H j) with hlo
  set hi' : Set.Icc a b → ℝ := fun j => max (j : ℝ) (j + H j) with hhi
  have hseg : ∀ j, c j - ρ j < lo j ∧ hi' j < c j + ρ j := by
    intro j
    obtain ⟨h1, h2⟩ := hhalf j
    simp only [hlo, hhi, hc, hρ]
    constructor
    · rw [lt_min_iff]; constructor <;> linarith
    · rw [max_lt_iff]; constructor <;> linarith
  have hmono' := monotone_logDil hmono hpos hr
  have hvar := LeanProofs.FinAnalysis.sum_sub_le_of_monotone hmono' lo hi' S (-Real.log 2) 0 (by linarith)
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
  have hterm : ∀ j, 25 * (d : ℝ) * ρ j ≤ logDil F r (hi' j) - logDil F r (lo j) := by
    intro j
    have := hHj j
    show 25 * (d : ℝ) * |H j| ≤ _
    rcases le_total 0 (H j) with h | h
    · have e1 : hi' j = j + H j := max_eq_right (by linarith)
      have e2 : lo j = j := min_eq_left (by linarith)
      rw [e1, e2]
      have hm := hmono' (by linarith : (j : ℝ) ≤ j + H j)
      rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ logDil F r (j + H j) - logDil F r j)] at this
    · have e1 : hi' j = j := max_eq_left (by linarith)
      have e2 : lo j = j + H j := min_eq_right (by linarith)
      rw [e1, e2]
      have hm := hmono' (by linarith : (j : ℝ) + H j ≤ j)
      have key : |logDil F r (j + H j) - logDil F r j| = logDil F r j - logDil F r (j + H j) := by
        rw [abs_of_nonpos (by linarith)]; ring
      linarith
  -- total variation `≤ d log 4`
  have htot : logDil F r 0 - logDil F r (-Real.log 2) ≤ (d : ℝ) * Real.log 4 := by
    unfold logDil
    rw [Real.exp_zero, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    have e : (2 : ℝ)⁻¹ * r = r / 2 := by ring
    rw [e]
    have hp := hpos (r / 2) (by positivity)
    have := Real.log_le_log (hpos r hr.le) hcov
    rw [Real.log_mul (by positivity) hp.ne', Real.log_pow] at this
    linarith
  have hsum1 : ∑ j ∈ S, 25 * (d : ℝ) * ρ j ≤ (d : ℝ) * Real.log 4 :=
    ((Finset.sum_le_sum fun j _ => hterm j).trans hvar).trans htot
  have hsum2 : ∑ j ∈ S, 2 * (3 * ρ j) = 6 * ∑ j ∈ S, ρ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hsum3 : ∑ j ∈ S, 25 * (d : ℝ) * ρ j = 25 * (d : ℝ) * ∑ j ∈ S, ρ j := by
    rw [Finset.mul_sum]
  rw [hsum2] at hlen
  rw [hsum3] at hsum1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hsum1
  have hba : b - a = 6 / 10 := by rw [ha, hb]; norm_num
  rw [hba] at hlen
  have : 25 * (d : ℝ) * (1 / 10) ≤ (d : ℝ) * (2 * Real.log 2) := by nlinarith
  nlinarith

omit hmono in
/-- `50`-regularity implies the two-sided `100`-regular form
`(1 - 100 d|κ|) F(ρ) ≤ F((1+κ)ρ) ≤ (1 + 100 d|κ|) F(ρ)` for `|κ| ≤ 1/(100 d)`. -/
theorem regC_fifty_two_sided {d : ℝ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : RegC F 50 d ρ) :
    ∀ κ : ℝ, |κ| ≤ 1 / (100 * d) →
      (1 - 100 * d * |κ|) * F ρ ≤ F ((1 + κ) * ρ) ∧ F ((1 + κ) * ρ) ≤ (1 + 100 * d * |κ|) * F ρ := by
  intro κ hκ
  have hκ' : |κ| ≤ 1 / (50 * d) :=
    hκ.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have h1 := h κ hκ'
  have hF := hpos ρ hρ
  have hle : 50 * d * |κ| ≤ 100 * d * |κ| := by nlinarith [abs_nonneg κ]
  obtain ⟨a1, a2⟩ := abs_le.1 (h1.trans hle)
  have e : F ((1 + κ) * ρ) = (F ((1 + κ) * ρ) / F ρ) * F ρ := by field_simp
  constructor
  · rw [e]; nlinarith
  · rw [e]; nlinarith

end

end LeanProofs.Standalone.NonuniformCrootSisask
