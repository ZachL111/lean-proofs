import LeanProofs.Standalone.NonuniformCrootSisask.Statements
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Theorem 5 of nonuniform-croot-sisask: exact sharpness of exponent 1

Proof of `Theorem_5`. The route follows the paper (source lines 1293-1324): the character sum of a nontrivial
character vanishes, the correlation splits into the uniform and the atomic part, the upper bound on the
deficiency is convexity of `t log t`, and the lower bound is the termwise estimate of the paper.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

section

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma cardR_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos

lemma qeps_isProbDist {ε : ℝ} (h1 : ε ≤ 1) (h0 : 0 ≤ ε) : IsProbDist (Qeps (G := G) ε) := by
  have hN := cardR_pos (G := G)
  refine ⟨fun x => ?_, ?_⟩
  · unfold Qeps
    have : 0 ≤ (1 - ε) / (Fintype.card G : ℝ) := div_nonneg (by linarith) hN.le
    split_ifs <;> linarith
  · unfold Qeps
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    field_simp
    ring

lemma fourier_qeps (ε : ℝ) (ξ : AddChar G ℂ) :
    fourier (Qeps (G := G) ε) ξ = (if ξ = 0 then (1 : ℂ) - ε else 0) + ε := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hsum : ∑ x, (starRingEnd ℂ) (ξ x) = if ξ = 0 then (Fintype.card G : ℂ) else 0 := by
    rw [← map_sum, AddChar.sum_eq_ite]
    split_ifs <;> simp
  unfold fourier Qeps
  have : ∀ x : G, (((1 - ε) / (Fintype.card G : ℝ) + if x = 0 then ε else 0 : ℝ) : ℂ) *
      (starRingEnd ℂ) (ξ x) = ((1 - ε : ℂ) / (Fintype.card G : ℂ)) * (starRingEnd ℂ) (ξ x) +
        (if x = 0 then (ε : ℂ) else 0) := by
    intro x
    split_ifs with hx
    · subst hx; simp
    · push_cast; ring
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs
  · field_simp
  · simp

lemma qeps_isSymmPSD {ε : ℝ} (h1 : ε ≤ 1) (h0 : 0 ≤ ε) : IsSymmPSD (Qeps (G := G) ε) := by
  refine ⟨fun x => ?_, fun ξ => ?_⟩
  · unfold Qeps; simp [neg_eq_zero]
  · rw [fourier_qeps]
    split_ifs
    · refine ⟨by simp, by simp⟩
    · refine ⟨by simp, by simpa using h0⟩

lemma sum_sub_left (h : G → ℝ) (x : G) : ∑ y, h (x - y) = ∑ z, h z :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)

lemma corr_qeps (ε : ℝ) (h : G → ℝ) :
    corr (Qeps (G := G) ε) h =
      (1 - ε) / (Fintype.card G : ℝ) * (∑ x, h x) ^ 2 + ε * ∑ x, h x ^ 2 := by
  unfold corr conv Qeps
  have inner : ∀ x : G, ∑ y, ((1 - ε) / (Fintype.card G : ℝ) + if y = 0 then ε else 0) * h (x - y) =
      (1 - ε) / (Fintype.card G : ℝ) * ∑ z, h z + ε * h x := by
    intro x
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_zero, sum_sub_left]
  simp only [inner, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul, sq]; ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma specProb_zero (h : G → ℝ) :
    specProb h 0 = (∑ x, h x) ^ 2 / (Fintype.card G : ℝ) := by
  unfold specProb fourier
  simp only [AddChar.zero_apply, map_one, mul_one]
  rw [← Complex.ofReal_sum, Complex.normSq_ofReal, sq]

/-- `D(Q_ε)` in closed form (for `ε ≤ 1`). -/
lemma deficiency_qeps {ε : ℝ} (h1 : ε ≤ 1) :
    deficiency (Qeps (G := G) ε) =
      ∑ x, Qeps (G := G) ε x * Real.logb 2 ((Fintype.card G : ℝ) * Qeps (G := G) ε x) := by
  unfold deficiency
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with hx
  · rfl
  · push Not at hx; rw [hx]; simp

end

theorem theorem_5 : Theorem_5 := by
  intro G _ _ _ hcard A _ h hpos _ hunit ε hε0 hε1
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hN2 : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hcard
  set N : ℝ := (Fintype.card G : ℝ) with hNdef
  have hn : 0 < Real.logb 2 N := Real.logb_pos (by norm_num) (by linarith)
  -- the deficiency upper bound by convexity of t log t
  have hup : deficiency (Qeps (G := G) ε) ≤ ε * Real.logb 2 N := by
    rw [deficiency_qeps hε1]
    have key : ∀ x : G, Qeps (G := G) ε x * Real.logb 2 (N * Qeps (G := G) ε x) ≤
        (1 / N) * (ε * ((if x = 0 then N else 0) * Real.logb 2 (if x = 0 then N else 0))) := by
      intro x
      have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (zero_le_one' ℝ))
        (Set.mem_Ici.2 (show (0:ℝ) ≤ (if x = 0 then N else 0) by split_ifs <;> linarith))
        (show 0 ≤ 1 - ε by linarith) hε0.le (by ring)
      have heq : N * Qeps (G := G) ε x = (1 - ε) • (1 : ℝ) + ε • (if x = 0 then N else 0) := by
        unfold Qeps; rw [hNdef]; split_ifs <;> (simp; try field_simp; try ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconv heq
      have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      unfold Real.logb
      rw [heq]
      have hq : Qeps (G := G) ε x = (1 / N) * ((1 - ε) * 1 + ε * (if x = 0 then N else 0)) := by
        rw [← heq]; field_simp
      rw [hq]
      have : (1 / N) * ((1 - ε) * 1 + ε * if x = 0 then N else 0) *
          (Real.log ((1 - ε) * 1 + ε * if x = 0 then N else 0) / Real.log 2) =
          (1 / N) * (((1 - ε) * 1 + ε * if x = 0 then N else 0) *
            Real.log ((1 - ε) * 1 + ε * if x = 0 then N else 0)) / Real.log 2 := by ring
      rw [this]
      have : (1 / N) * (ε * ((if x = 0 then N else 0) * (Real.log (if x = 0 then N else 0) /
          Real.log 2))) = (1 / N) * (ε * ((if x = 0 then N else 0) *
            Real.log (if x = 0 then N else 0))) / Real.log 2 := by ring
      rw [this]
      gcongr
    calc ∑ x, Qeps (G := G) ε x * Real.logb 2 (N * Qeps (G := G) ε x)
        ≤ ∑ x, (1 / N) * (ε * ((if x = 0 then N else 0) * Real.logb 2 (if x = 0 then N else 0))) :=
          Finset.sum_le_sum (fun x _ => key x)
      _ = ε * Real.logb 2 N := by
          simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            if_true]
          field_simp
  -- the deficiency lower bound, termwise
  have hlow : ε * Real.logb 2 N - h2 ε ≤ deficiency (Qeps (G := G) ε) := by
    rw [deficiency_qeps hε1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G))]
    have hrest : ∀ x ∈ Finset.univ.erase (0 : G), Qeps (G := G) ε x * Real.logb 2 (N * Qeps (G := G) ε x)
        = (1 - ε) / N * Real.logb 2 (1 - ε) := by
      intro x hx
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      unfold Qeps; rw [if_neg hx0, add_zero, ← hNdef]
      congr 2; field_simp
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul]
    have h0val : Qeps (G := G) ε 0 = ε + (1 - ε) / N := by unfold Qeps; simp; ring
    rw [h0val]
    have hNe : N * (ε + (1 - ε) / N) = 1 + (N - 1) * ε := by field_simp; ring
    rw [hNe]
    have hcast : ((Fintype.card G - 1 : ℕ) : ℝ) = N - 1 := by
      rw [Nat.cast_sub (by omega)]; simp [hNdef]
    rw [hcast]
    have hl1 : Real.logb 2 (N * ε) ≤ Real.logb 2 (1 + (N - 1) * ε) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    have hl0 : 0 ≤ Real.logb 2 (1 + (N - 1) * ε) :=
      Real.logb_nonneg (by norm_num) (by nlinarith)
    have hlneg : Real.logb 2 (1 - ε) ≤ 0 := by
      rcases eq_or_lt_of_le hε1 with he | he
      · rw [he, sub_self, Real.logb_zero]
      · exact Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    have hsplit : Real.logb 2 (N * ε) = Real.logb 2 N + Real.logb 2 ε :=
      Real.logb_mul hN.ne' hε0.ne'
    have t1 : ε * Real.logb 2 (N * ε) ≤ (ε + (1 - ε) / N) * Real.logb 2 (1 + (N - 1) * ε) := by
      have : 0 ≤ (1 - ε) / N := div_nonneg (by linarith) hN.le
      nlinarith
    have t2 : (1 - ε) * Real.logb 2 (1 - ε) ≤ (N - 1) * ((1 - ε) / N * Real.logb 2 (1 - ε)) := by
      have e : (N - 1) * ((1 - ε) / N * Real.logb 2 (1 - ε)) =
          (1 - ε) * Real.logb 2 (1 - ε) - (1 - ε) / N * Real.logb 2 (1 - ε) := by
            field_simp; try ring
      rw [e]
      have : (1 - ε) / N * Real.logb 2 (1 - ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hN.le) hlneg
      linarith
    unfold h2
    rw [hsplit] at t1
    linarith
  refine ⟨qeps_isProbDist hε1 hε0.le, qeps_isSymmPSD hε1 hε0.le, ?_, ?_, ?_, hlow, hup⟩
  · rw [corr_qeps, specProb_zero, hunit]; ring
  · have : 0 ≤ specProb h 0 := by rw [specProb_zero]; positivity
    nlinarith
  · rw [div_le_iff₀ hn]; linarith

end LeanProofs.Standalone.NonuniformCrootSisask
