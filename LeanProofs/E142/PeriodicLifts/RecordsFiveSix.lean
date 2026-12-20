import LeanProofs.E142.PeriodicLifts.TheoremSixTenth
import LeanProofs.E142.PeriodicLifts.Compose
import LeanProofs.E142.PeriodicLifts.Sanity
import LeanProofs.E142.PeriodicLifts.ThinSet

/-!
# periodic-lifts, Theorem 1 at lengths five and six

The assembly of the paper (Section 8) at `k = 5, 6`: `ρ_1 = 2/3` (Theorem 6, `D = 1`, `r = 2`, `K = 5`),
`ρ_2 = 1/4` (Theorem 6, `D = 2`, `r = 1`, `K = 5`), `γ = 1` (a singleton), and Proposition 3.
The other lengths need Lemma 8 (`ρ_1` at `k ≥ 7`), Sections 5.2 and 6, and Proposition 11, not yet proved.

Also `terminalBound_of_thin`: Lemma 9 gives the terminal bound `r_{k,D}(H) ≥ H^{1-γ-o(1)}` used by
Proposition 3 (with Proposition 10 this supplies `γ` at `k = 7, 11, 12, 13, 14, 15`).
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs LeanProofs.E142.Table

/-- A singleton gives `γ = 1`. -/
theorem terminalBound_one (k D : ℕ) : TerminalBound k D 1 := by
  intro ε hε
  refine ⟨1, fun H hH => ?_⟩
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h2 : (H : ℝ) ^ (1 - 1 - ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH' (by linarith)
  have h3 : (1 : ℝ) ≤ rkD k D H := by exact_mod_cast one_le_rkD hH
  linarith

/-- Lemma 9's conclusion gives the terminal bound. -/
theorem terminalBound_of_thin {k D : ℕ} {γ : ℝ} (hD : 1 ≤ D) (hk : 2 ≤ k) (h : ThinHyp k D γ) :
    TerminalBound k D γ := by
  obtain ⟨c, hc, hbd⟩ := lemma_9 k D γ hD hk h
  intro ε hε
  -- `H^{-ε} ≤ c` for `H ≥ (1/c)^{1/ε}`
  refine ⟨⌈(1 / c) ^ (1 / ε)⌉₊ + 1, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := by omega
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH1
  have hHc : (1 / c) ^ (1 / ε) < H := by
    have := Nat.le_ceil ((1 / c) ^ (1 / ε))
    have h2 : ((⌈(1 / c) ^ (1 / ε)⌉₊ + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hH
    push_cast at h2; linarith
  have hpow : (H : ℝ) ^ (-ε) ≤ c := by
    have h1 : (1 / c) < (H : ℝ) ^ ε := by
      have := Real.rpow_lt_rpow (by positivity) hHc (show 0 < ε from hε)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at this
    rw [Real.rpow_neg hH'.le]
    rw [one_div] at h1
    have hpos : 0 < (H : ℝ) ^ ε := by positivity
    rw [inv_le_comm₀ hpos hc]; exact h1.le
  calc (H : ℝ) ^ (1 - γ - ε) = (H : ℝ) ^ (-ε) * (H : ℝ) ^ (1 - γ) := by
        rw [← Real.rpow_add hH']; ring_nf
    _ ≤ c * (H : ℝ) ^ (1 - γ) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ rkD k D H := hbd H hH1

theorem record_five_six {k : ℕ} (hk5 : 5 ≤ k) (hk6 : k ≤ 6) : Record k 3 (Ck 5) := by
  have hn : Nat.clog 2 k = 3 := by interval_cases k <;> decide
  have h := proposition_3 k (fun j => if j = 0 then 2 / 3 else 1 / 4) 1 (fun j hj => ?_) one_pos le_rfl
    (terminalBound_one _ _)
  · rw [hn, rankinCoeff_eq_Ck_five] at h; exact h
  · rw [hn] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · refine ⟨by norm_num, by norm_num, Mr 1 2, ?_⟩
      have := theorem_6_main (D := 1) (r := 2) (k := k) le_rfl (by norm_num)
        (by rw [show KDr 1 2 = 5 by decide]; exact hk5)
      norm_num at this ⊢; exact this
    · refine ⟨by norm_num, by norm_num, Mr 2 1, ?_⟩
      have := theorem_6_main (D := 2) (r := 1) (k := k) (by norm_num) le_rfl
        (by rw [show KDr 2 1 = 5 by decide]; exact hk5)
      norm_num at this ⊢; exact this

/-- Theorem 1 at `k = 5`. -/
theorem theorem_1_five : Record 5 3 (Ck 5) := record_five_six le_rfl (by norm_num)

/-- Theorem 1 at `k = 6` (`C_6 = C_5` in Table 1). -/
theorem theorem_1_six : Record 6 3 (Ck 6) := record_five_six (by norm_num) le_rfl

end LeanProofs.E142.PeriodicLifts
