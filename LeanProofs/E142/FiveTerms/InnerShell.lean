import LeanProofs.E142.FiveTerms.Count
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# five-terms, Lemma 4: the shell (grid version)

On the box `{0, …, Q-1}^t` (the grid points of `[0, 1/4)^t` when `4Q ≤ P`) the squared norm is a sum of
independent bounded coordinates. Chebyshev (the exact second moment `sum_sq_piFinset` of `Count.lean`) puts
three quarters of the box in an interval of half-length `τ = 2√t Q²`, and the bin pigeonhole `exists_bin`
gives a bin of width `δ ≤ τ` with at least `3 Q^t δ / (32 √t Q²)` points. This is the shell `S` of the paper
(`|S| ≫ 4^{-t} δ/√t` in torus units).
-/

namespace LeanProofs.E142.FiveTerms

open Finset

theorem exists_shell (t Q : ℕ) (ht : 0 < t) (hQ : 0 < Q) {δ : ℝ} (hδ : 0 < δ)
    (hδτ : δ ≤ 2 * Real.sqrt t * (Q : ℝ) ^ 2) :
    ∃ h₀ : ℤ, 3 * (Q : ℝ) ^ t * δ ≤ 32 * Real.sqrt t * (Q : ℝ) ^ 2 *
      (((Fintype.piFinset fun _ : Fin t => Finset.range Q).filter
        (fun u => ⌊(∑ j, ((u j : ℕ) : ℝ) ^ 2) / δ⌋ = h₀)).card : ℝ) := by
  set U := Fintype.piFinset fun _ : Fin t => Finset.range Q
  have hU : (U.card : ℝ) = (Q : ℝ) ^ t := by
    simp [U, Fintype.card_piFinset]
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  set μ : ℝ := (∑ b ∈ Finset.range Q, ((b : ℕ) : ℝ) ^ 2) / Q with hμ
  set hf : ℕ → ℝ := fun b => ((b : ℕ) : ℝ) ^ 2 - μ with hhf
  have hsum0 : ∑ b ∈ Finset.range Q, hf b = 0 := by
    simp only [hhf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hμ]
    field_simp; ring
  have hb : ∀ b ∈ Finset.range Q, ((b : ℕ) : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := by
    intro b hb
    have : (b : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_range.1 hb).le
    exact pow_le_pow_left₀ (by positivity) this 2
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ (Q : ℝ) ^ 2 := by
    rw [hμ, div_le_iff₀ hQR]
    calc ∑ b ∈ Finset.range Q, ((b : ℕ) : ℝ) ^ 2 ≤ ∑ b ∈ Finset.range Q, (Q : ℝ) ^ 2 :=
          Finset.sum_le_sum hb
      _ = (Q : ℝ) ^ 2 * Q := by simp [mul_comm]
  have hsq : ∑ b ∈ Finset.range Q, hf b ^ 2 ≤ (Q : ℝ) * (Q : ℝ) ^ 4 := by
    calc ∑ b ∈ Finset.range Q, hf b ^ 2 ≤ ∑ b ∈ Finset.range Q, ((Q : ℝ) ^ 2) ^ 2 := by
          refine Finset.sum_le_sum (fun b hb' => ?_)
          have h1 := hb b hb'
          have h2 : (0 : ℝ) ≤ ((b : ℕ) : ℝ) ^ 2 := by positivity
          have : |hf b| ≤ (Q : ℝ) ^ 2 := by
            simp only [hhf]; rw [abs_le]; constructor <;> linarith
          calc hf b ^ 2 = |hf b| ^ 2 := (sq_abs _).symm
            _ ≤ ((Q : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (Q : ℝ) * (Q : ℝ) ^ 4 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  set G : (Fin t → ℕ) → ℝ := fun u => ∑ j, ((u j : ℕ) : ℝ) ^ 2 with hG
  have hGh : ∀ u, G u - t * μ = ∑ j, hf (u j) := by
    intro u; simp [hG, hhf, Finset.sum_sub_distrib]
  have hmom : ∑ u ∈ U, (G u - t * μ) ^ 2 ≤ t * (Q : ℝ) ^ t * (Q : ℝ) ^ 4 := by
    simp_rw [hGh]
    rw [sum_sq_piFinset t (Finset.range Q) hf hsum0, Finset.card_range]
    have hpow : (Q : ℝ) ^ (t - 1) * Q = (Q : ℝ) ^ t := by
      rw [← pow_succ]; congr 1; omega
    calc (t : ℝ) * (Q : ℝ) ^ (t - 1) * ∑ b ∈ Finset.range Q, hf b ^ 2
        ≤ t * (Q : ℝ) ^ (t - 1) * ((Q : ℝ) * (Q : ℝ) ^ 4) := by gcongr
      _ = t * ((Q : ℝ) ^ (t - 1) * Q) * (Q : ℝ) ^ 4 := by ring
      _ = t * (Q : ℝ) ^ t * (Q : ℝ) ^ 4 := by rw [hpow]
  set τ : ℝ := 2 * Real.sqrt t * (Q : ℝ) ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ2 : τ ^ 2 = 4 * t * (Q : ℝ) ^ 4 := by
    rw [hτ, mul_pow, mul_pow, Real.sq_sqrt htR.le]; ring
  have hdev := card_dev_le U G (t * μ) τ hτ0
  set bad := U.filter (fun u => τ ≤ |G u - t * μ|)
  set s := U.filter (fun u => ¬ τ ≤ |G u - t * μ|)
  have hbad : (bad.card : ℝ) * 4 ≤ (Q : ℝ) ^ t := by
    have h1 : (bad.card : ℝ) * (4 * t * (Q : ℝ) ^ 4) ≤ t * (Q : ℝ) ^ t * (Q : ℝ) ^ 4 := by
      rw [← hτ2]; linarith
    have h2 : (0 : ℝ) < t * (Q : ℝ) ^ 4 := by positivity
    nlinarith
  have hsb : (s.card : ℝ) + bad.card = U.card := by
    have := Finset.card_filter_add_card_filter_not (s := U) (fun u => τ ≤ |G u - t * μ|)
    rw [← this]; push_cast; ring
  have hs : 3 * (Q : ℝ) ^ t ≤ 4 * s.card := by linarith
  have hsne : s.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < s.card := by
      have : (0 : ℝ) < (Q : ℝ) ^ t := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨h₀, hh₀⟩ := exists_bin s hsne G (t * μ) τ δ hδ (fun u hu => by
    have := (Finset.mem_filter.1 hu).2
    push Not at this
    rw [abs_lt] at this
    constructor <;> linarith)
  refine ⟨h₀, ?_⟩
  have hsub : ((s.filter (fun u => ⌊G u / δ⌋ = h₀)).card : ℝ) ≤
      ((U.filter (fun u => ⌊(∑ j, ((u j : ℕ) : ℝ) ^ 2) / δ⌋ = h₀)).card : ℝ) := by
    refine Nat.cast_le.2 (Finset.card_le_card (fun u hu => ?_))
    exact (by
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu1).1, hu2⟩)
  have hk : 2 * τ / δ + 2 ≤ 4 * τ / δ := by
    rw [div_add' _ _ _ hδ.ne', div_le_div_iff_of_pos_right hδ]; linarith
  set k := ((s.filter (fun u => ⌊G u / δ⌋ = h₀)).card : ℝ)
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have e1 : (s.card : ℝ) ≤ 4 * τ / δ * k := le_trans hh₀ (by gcongr)
  rw [mul_comm (4 * τ / δ), mul_div_assoc', le_div_iff₀ hδ] at e1
  have e2 : 3 * (Q : ℝ) ^ t * δ ≤ 16 * τ * k := by nlinarith
  calc 3 * (Q : ℝ) ^ t * δ ≤ 16 * τ * k := e2
    _ = 32 * Real.sqrt t * (Q : ℝ) ^ 2 * k := by rw [hτ]; ring
    _ ≤ _ := by gcongr

end LeanProofs.E142.FiveTerms
