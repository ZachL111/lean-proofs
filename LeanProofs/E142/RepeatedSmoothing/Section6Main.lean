import LeanProofs.E142.RepeatedSmoothing.Section6StepMain
import LeanProofs.E142.RepeatedSmoothing.Section6Arith
import LeanProofs.E142.RepeatedSmoothing.Interval
import LeanProofs.E142.RepeatedSmoothing.FinalStep

/-!
# repeated-smoothing, Section 6: Theorem 1 from Proposition 6 (lines 867-993)

`densityScaleBound_of_proposition_6`: Proposition 6 implies `log N ≤ C_τ (3 + log(N/|A|))^{4+5τ}` for every
nonempty progression-free `A ⊆ {1,…,N}` and every `0 < τ < 1/10` (the passage to the interval T1h, then the
iteration T1i with the step T1a-T1g, then the final arithmetic).

`theorem_1_of_proposition_6 : Proposition_6 → Theorem_1`, with both statements exactly as in
`Statements.lean`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- **Section 6** (lines 966-993): Proposition 6 gives the density-scale bound with exponent `4 + 5τ`. -/
theorem densityScaleBound_of_proposition_6 (hP6 : Proposition_6) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ < 1 / 10) : LeanProofs.DensityScaleBound (4 + 5 * τ) := by
  obtain ⟨L₀, K, K', hK, hK', hstep⟩ := section6_step hP6 hτ hτ'
  obtain ⟨C₁, hC₁, hbound⟩ := iteration_bound_le hK hK' hτ hτ'
  set L₁ := max L₀ 3 with hL₁
  have hL₁3 : 3 ≤ L₁ := le_max_right _ _
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  set c₄ := max (L₁ / 3) (1 + Real.log 6) with hc₄
  have hc₄0 : 0 < c₄ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨C₁ * c₄ ^ (4 + 5 * τ), by positivity, ?_⟩
  intro N E hE hEne hfree
  -- sizes
  have hEN : E.card ≤ N := by
    have := card_le_card hE; simpa using this
  have hEc : (0 : ℝ) < E.card := by exact_mod_cast hEne.card_pos
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_iff_ne_zero.2 (card_pos.2 hEne).ne') hEN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hENr : (E.card : ℝ) ≤ N := by exact_mod_cast hEN
  -- the passage to the interval (T1h)
  set A₀ : Finset (ZMod (2 * N + 1)) := E.image (fun n : ℕ => (n : ZMod (2 * N + 1))) with hA₀
  have hA₀card : A₀.card = E.card := card_image_zmod hE
  have hA₀ne : A₀.Nonempty := hEne.image _
  have hfree' : ThreeAPFree (A₀ : Set (ZMod (2 * N + 1))) := by
    rw [hA₀, coe_image]; exact threeAPFree_image_zmod hE hfree
  have hM : (Fintype.card (ZMod (2 * N + 1)) : ℝ) = 2 * N + 1 := by rw [ZMod.card]; push_cast; ring
  set α₀ : ℝ := (E.card : ℝ) / (2 * N + 1) with hα₀
  have hα₀0 : 0 < α₀ := by positivity
  have hα₀1 : α₀ ≤ 1 := by rw [hα₀, div_le_one (by positivity)]; linarith
  set L := max L₁ (3 + Real.log (2 / α₀)) with hL
  have hL3 : 3 ≤ L := le_trans hL₁3 (le_max_left _ _)
  have hLL₀ : L₀ ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hLα : 3 + Real.log (2 / α₀) ≤ L := le_max_right _ _
  -- the iteration (T1i)
  have hiter := iteration_bound hK hK' hL3 (hstep L hLL₀ (ZMod (2 * N + 1)) (odd_card_zmod N)) hA₀ne hfree'
    (by rw [hA₀card, hM]; exact hLα)
  rw [hA₀card, hM] at hiter
  have hlog1 : Real.log (1 / α₀) ≤ L := by
    have : Real.log (1 / α₀) ≤ Real.log (2 / α₀) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hα₀0.le)
    linarith
  have hb := hbound L α₀ hL3 hα₀0 hlog1
  have hlogM : Real.log (2 * N + 1) ≤ C₁ * L ^ (4 + 5 * τ) := hiter.trans hb
  -- `L ≤ c₄ (3 + log(N/|E|))`
  set Y := 3 + Real.log ((N : ℝ) / E.card) with hY
  have hlogNE : 0 ≤ Real.log ((N : ℝ) / E.card) := Real.log_nonneg (by rw [le_div_iff₀ hEc]; linarith)
  have hY3 : 3 ≤ Y := by linarith
  have h2α : Real.log (2 / α₀) ≤ Real.log 6 + Real.log ((N : ℝ) / E.card) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [hα₀, div_div_eq_mul_div, div_le_iff₀ hEc]
    have : (6 : ℝ) * (N / E.card) * E.card = 6 * N := by field_simp
    rw [this]; linarith
  have hLY : L ≤ c₄ * Y := by
    apply max_le
    · calc L₁ = L₁ / 3 * 3 := by ring
        _ ≤ L₁ / 3 * Y := mul_le_mul_of_nonneg_left hY3 (by linarith)
        _ ≤ c₄ * Y := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · calc 3 + Real.log (2 / α₀) ≤ 3 + Real.log 6 + Real.log ((N : ℝ) / E.card) := by linarith
        _ ≤ (1 + Real.log 6) * Y := by rw [hY]; nlinarith
        _ ≤ c₄ * Y := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hpow : L ^ (4 + 5 * τ) ≤ c₄ ^ (4 + 5 * τ) * Y ^ (4 + 5 * τ) := by
    rw [← Real.mul_rpow hc₄0.le (by linarith)]
    exact Real.rpow_le_rpow (by linarith) hLY (by linarith)
  have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * N + 1) := Real.log_le_log (by linarith) (by linarith)
  calc Real.log (N : ℝ) ≤ C₁ * L ^ (4 + 5 * τ) := hlogN.trans hlogM
    _ ≤ C₁ * (c₄ ^ (4 + 5 * τ) * Y ^ (4 + 5 * τ)) := mul_le_mul_of_nonneg_left hpow hC₁.le
    _ = _ := by ring

/-- **Theorem 1 from Proposition 6** (Section 6 of the paper, lines 867-993). `Proposition_6` and `Theorem_1`
are the statements of `Statements.lean`. -/
theorem theorem_1_of_proposition_6 : Proposition_6 → Theorem_1 := fun h =>
  theorem_1_of_scale fun _ hτ hτ' => densityScaleBound_of_proposition_6 h hτ hτ'

end LeanProofs.E142.RepeatedSmoothing
