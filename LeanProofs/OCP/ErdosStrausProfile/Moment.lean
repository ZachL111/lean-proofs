import LeanProofs.OCP.ErdosStrausProfile.Statements
import LeanProofs.Common.DivisorMoment

/-! Lemma 4 of erdos-straus-profile, for every power `j` (also used by erdos-straus-packets, Lemma 4), from the
shared box estimate `LeanProofs.DivisorMoment.moment_box`: the real dyadic ranges `[U, 2U)` sit inside the
natural boxes `[⌈U⌉, 2⌈U⌉)`, and `⌈U⌉ ≤ 3U` once the range contains a positive integer. -/

namespace LeanProofs.OCP.ErdosStrausProfile

open Finset LeanProofs.DivisorMoment

lemma dyadic_subset (N : ℕ) (T : ℝ) : dyadic N T ⊆ Ico ⌈T⌉₊ (⌈T⌉₊ + ⌈T⌉₊) := by
  intro t ht
  simp only [dyadic, mem_filter, mem_Icc] at ht
  obtain ⟨-, h1, h2⟩ := ht
  have hc : (⌈T⌉₊ : ℝ) ≥ T := Nat.le_ceil T
  rw [mem_Ico]
  refine ⟨Nat.ceil_le.2 h1, ?_⟩
  have : (t : ℝ) < ((⌈T⌉₊ + ⌈T⌉₊ : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

lemma ceil_le_three {N : ℕ} {T : ℝ} (hT : 0 < T) (hne : (dyadic N T).Nonempty) : (⌈T⌉₊ : ℝ) ≤ 3 * T := by
  obtain ⟨t, ht⟩ := hne
  simp only [dyadic, mem_filter, mem_Icc] at ht
  obtain ⟨⟨h1, -⟩, -, h2⟩ := ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast h1
  have := Nat.ceil_lt_add_one hT.le
  linarith

/-- Lemma 4 for every power `j`. -/
theorem lemma_4_pow (m j : ℕ) (hm : 4 ≤ m) : ∃ (C : ℝ) (A : ℕ), ∀ N : ℕ, m ≤ N → ∀ U D : ℝ, 0 < U → 0 < D →
    U ≤ N → D ≤ N →
    (∑ u ∈ dyadic N U, ∑ d ∈ dyadic N D, ((m * u ^ 2 * d + 1).divisors.card : ℝ) ^ j
        ≤ C * (U * D) * Real.log (2 * N) ^ A) ∧
    (∑ u ∈ dyadic N U, ∑ d ∈ dyadic N D, ((u + d).divisors.card : ℝ) ^ j
        ≤ C * (U * D) * Real.log (2 * N) ^ A) := by
  obtain ⟨C, A, hC, h⟩ := moment_box m j
  refine ⟨9 * C, A, ?_⟩
  intro N hN U D hU hD hUN hDN
  have hN2 : 2 ≤ N := by omega
  have hlog : 0 ≤ Real.log (2 * N) ^ A := by
    apply pow_nonneg; apply Real.log_nonneg
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hU1 : 1 ≤ ⌈U⌉₊ := Nat.one_le_ceil_iff.2 hU
  have hD1 : 1 ≤ ⌈D⌉₊ := Nat.one_le_ceil_iff.2 hD
  have hUN' : ⌈U⌉₊ ≤ N := Nat.ceil_le.2 hUN
  have hDN' : ⌈D⌉₊ ≤ N := Nat.ceil_le.2 hDN
  obtain ⟨h1, h2⟩ := h N ⌈U⌉₊ ⌈D⌉₊ hN2 hU1 hD1 hUN' hDN'
  -- comparison of the sums
  have hcmp : ∀ F : ℕ × ℕ → ℝ, (∀ p, 0 ≤ F p) →
      ∑ p ∈ box ⌈U⌉₊ ⌈D⌉₊, F p ≤ C * ((⌈U⌉₊ : ℝ) * ⌈D⌉₊) * Real.log (2 * N) ^ A →
      ∑ u ∈ dyadic N U, ∑ d ∈ dyadic N D, F (u, d) ≤ 9 * C * (U * D) * Real.log (2 * N) ^ A := by
    intro F hF hbox
    have hR : 0 ≤ 9 * C * (U * D) * Real.log (2 * N) ^ A :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg hU.le hD.le)) hlog
    rcases (dyadic N U).eq_empty_or_nonempty with hUe | hUne
    · rw [hUe, sum_empty]; exact hR
    rcases (dyadic N D).eq_empty_or_nonempty with hDe | hDne
    · simp only [hDe, sum_empty, sum_const_zero]; exact hR
    have hsub : dyadic N U ×ˢ dyadic N D ⊆ box ⌈U⌉₊ ⌈D⌉₊ :=
      product_subset_product (dyadic_subset N U) (dyadic_subset N D)
    have hU3 := ceil_le_three hU hUne
    have hD3 := ceil_le_three hD hDne
    calc ∑ u ∈ dyadic N U, ∑ d ∈ dyadic N D, F (u, d) = ∑ p ∈ dyadic N U ×ˢ dyadic N D, F p :=
          (sum_product _ _ _).symm
      _ ≤ ∑ p ∈ box ⌈U⌉₊ ⌈D⌉₊, F p := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hF p)
      _ ≤ C * ((⌈U⌉₊ : ℝ) * ⌈D⌉₊) * Real.log (2 * N) ^ A := hbox
      _ ≤ C * ((3 * U) * (3 * D)) * Real.log (2 * N) ^ A := by
          apply mul_le_mul_of_nonneg_right _ hlog
          apply mul_le_mul_of_nonneg_left _ hC
          exact mul_le_mul hU3 hD3 (Nat.cast_nonneg _) (by linarith)
      _ = 9 * C * (U * D) * Real.log (2 * N) ^ A := by ring
  refine ⟨?_, ?_⟩
  · exact hcmp (fun p => ((m * p.1 ^ 2 * p.2 + 1).divisors.card : ℝ) ^ j)
      (fun p => pow_nonneg (Nat.cast_nonneg _) _) h1
  · exact hcmp (fun p => ((p.1 + p.2).divisors.card : ℝ) ^ j)
      (fun p => pow_nonneg (Nat.cast_nonneg _) _) h2

theorem lemma_4 : Lemma_4 := fun m hm => lemma_4_pow m 3 hm

end LeanProofs.OCP.ErdosStrausProfile
