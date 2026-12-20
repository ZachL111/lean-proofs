import LeanProofs.Common.IncrRPLocalContractionReach
import LeanProofs.Common.IncrRSShellEq9
import LeanProofs.Common.IncrRSLemma4Step
import LeanProofs.Common.WeightedSift
import LeanProofs.Common.BohrRegular


/-!
# The local contraction claim: one sift at the shell of a state (RP lines 561-566, and Step 2)

`shell_sift`: at a valid state with `v ≥ 1 + log 2`, the dyadic shell of (sec2-shell-pick)-(sec2-shell-props)
(with `η_0 = 1/2`, `B_0 = 1`; RS `equation_9`, same display) and Lemma 2.3 (`weighted_sift`) at any moment
`p ≥ 1` give two one-step successors (the `X`- and `Y`-branches of Step 2, as steps of line 531) with any budgets
above the costs (sec2-sift-costs), such that, with `d_1 = a - ℓ`, `d_2 = log H - ℓ`:
* `d_1 ≤ t + K`, `d_1 + d_2 ≤ t + K' log(2 + t)` (from (sec2-shell-props));
* costs `≤ log 8 + m + p d_1` and `≤ log 8 + m + p d_2` (`A_p ≤ m + log 2`, (sec2-moment-bounds));
* `t_X + t_Y ≤ d_1 + d_2 + 2(m + log 2)/p + log 16` ((sec2-branch-sum), `Δ_p ≤ (m + log 2)/p`).

The repeated-smoothing lemmas `equation_9`, `shell_start`, `pair_energy` are imported (same displays in RP).
-/

open scoped BigOperators

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.WSift

theorem lcEnergy_exp {G : Type*} [AddCommGroup G] [Fintype G] {s : LCState G}
    (hpos : 0 < s.β * l2sq (conv s.f s.q)) : Real.exp (lcEnergy s) = s.β * l2sq (conv s.f s.q) := by
  unfold lcEnergy; exact Real.exp_log hpos

/-- One sift at the shell (lines 561-566 and Step 2, lines 498-511). -/
theorem shell_sift : ∃ Kc Kw : ℝ, 0 ≤ Kw ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (U : ℝ) (s : LCState G), 10 ≤ U → s.Valid U → (s.j : ℝ) ≤ U →
    0 < s.β * l2sq (conv s.f s.q) → 1 + Real.log 2 ≤ lcEnergy s → ∀ p : ℕ, 1 ≤ p →
    ∃ (d₁ d₂ cX cY : ℝ), 0 ≤ d₁ ∧ 0 ≤ d₂ ∧ d₁ ≤ lcGap s + Kc ∧
      d₁ + d₂ ≤ lcGap s + Kw * Real.log (2 + lcGap s) ∧
      cX ≤ Real.log 8 + s.m + p * d₁ ∧ cY ≤ Real.log 8 + s.m + p * d₂ ∧ 1 ≤ cX ∧ 1 ≤ cY ∧
      ∀ MX MY : ℝ, cX ≤ MX → cY ≤ MY →
      ∃ eX eY : LCState G, LCStep U s eX ∧ LCStep U s eY ∧ eX.m = MX ∧ eY.m = MY ∧
        eY.a = s.a ∧ eX.a = s.a - d₁ - d₂ ∧
        lcGap eX + lcGap eY ≤ d₁ + d₂ + 2 * ((s.m + Real.log 2) / p) + Real.log 16 := by
  obtain ⟨c, hc, K, K', hK', h9⟩ := LeanProofs.IncrRS.equation_9 (1 / 2) (by norm_num)
  refine ⟨K, K', hK'.le, ?_⟩
  intro G _ _ hodd U s hU hs hj hpos hv p hp
  classical
  obtain ⟨hpres, hreg, hq, hpc, hm, hβ, hβ1, hf, hfa⟩ := hs
  have hs' : s.Valid U := ⟨hpres, hreg, hq, hpc, hm, hβ, hβ1, hf, hfa⟩
  set g := conv s.f s.q with hg
  set v := lcEnergy s with hvdef
  have hev : Real.exp v = s.β * l2sq g := lcEnergy_exp hpos
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hstart := LeanProofs.IncrRS.shell_start (hf.conv hq) hev hv
  obtain ⟨i, -, hba, hbH, -, hhD, hbE, hw1, hw2, hvb, hwle⟩ :=
    h9 1 le_rfl G hodd s.β s.a v s.f s.q hβ hf hfa hq hev hv0 hstart
  set ℓ := 1 + (i : ℝ) * Real.log 2 with hℓ
  set S := LeanProofs.IncrRS.shell s.β ℓ g with hS
  set H := s.β / beta S with hH
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hmu0 : ∀ x, mu S x = 0 := fun x => by rw [hne]; simp [mu]
    have : s.β * 𝔼 x, g x * mu S x = 0 := by simp [hmu0]
    have := Real.exp_pos ℓ
    linarith
  have hbS := beta_pos hSne
  have hH0 : 0 < H := div_pos hβ hbS
  have hd : 1 ≤ s.Γ.card := Finset.card_pos.2 hpres.1
  have hU1 : (1:ℝ) ≤ U := by linarith
  have hω0 := omega_pos' hd hU1
  obtain ⟨σ, hσ1, hσ2, hσreg⟩ := exists_isRegular_dilate (Γ := s.Γ) hpres.2.1 hω0
  have hσ0 : 0 ≤ σ := le_trans (by linarith) hσ1
  -- Lemma 2.3 at the shell
  have hh : IsSubdensity (mu S) := (isDensity_mu hSne).isSubdensity
  have hha : ∀ x, s.β * mu S x ≤ Real.exp (Real.log H) := by
    intro x; rw [Real.exp_log hH0]
    calc s.β * mu S x ≤ s.β * (beta S)⁻¹ := mul_le_mul_of_nonneg_left (mu_le S x) hβ.le
      _ = H := by rw [hH, div_eq_mul_inv]
  obtain ⟨X, Y, hX, hY, hXc, hYc, -, -, hcX1, hcY1, hpair⟩ :=
    weighted_sift hpres.2.1.le hq hpc hβ hf hh hfa hha hbE hσ0 hσ2 hp
  -- eq. (6)
  have hJ := siftJ_nonneg (β := s.β) hβ.le hf.1 (mu_nonneg S)
  have hqw := le_two_exp_mul_siftWeight hpres hreg hpc hU1 hj hσ1 hσ2
  have hw0 : ∀ z, 0 ≤ siftWeight s.Γ s.ρ U s.j σ z := fun z => corr_nonneg (mu_nonneg _) (mu_nonneg _) z
  have hw1' : 𝔼 z, siftWeight s.Γ s.ρ U s.j σ z = 1 := by
    rw [siftWeight, expect_corr, expect_mu (bohr_nonempty _ (mul_nonneg hσ0 hpres.2.1.le)),
      expect_mu (hostPlus_nonempty hpres.2.1.le), one_mul]
  have hbq : Real.exp ℓ ≤ 𝔼 z, s.q z * siftJ s.β s.f (mu S) z := by
    rw [expect_mul_siftJ]; exact hbE
  obtain ⟨-, -, -, -, hAle, hΔle⟩ := eq6_core hw0 hw1' hJ hq hqw hbq hm
  set A := siftA (siftWeight s.Γ s.ρ U s.j σ) (siftJ s.β s.f (mu S)) ℓ p with hA
  set Δ := siftDelta (siftWeight s.Γ s.ρ U s.j σ) (siftJ s.β s.f (mu S)) ℓ p with hΔ
  -- the deficits
  set d₁ := s.a - ℓ with hd₁
  set d₂ := Real.log H - ℓ with hd₂
  have hd₁0 : 0 ≤ d₁ := by simp only [hd₁]; linarith
  have hd₂0 : 0 ≤ d₂ := by
    have := Real.log_le_log (Real.exp_pos ℓ) hbH
    rw [Real.log_exp] at this; simp only [hd₂]; linarith
  have hgap : lcGap s = s.a - v := rfl
  refine ⟨d₁, d₂, Real.log 4 + A + p * (s.a - ℓ), Real.log 4 + A + p * (Real.log H - ℓ), hd₁0, hd₂0,
    ?_, ?_, ?_, ?_, hcX1, hcY1, ?_⟩
  · rw [hgap]; simp only [hd₁]; linarith
  · rw [hgap]
    have hmin : min ℓ (s.a - v) ≤ s.a - v := min_le_right _ _
    have hℓ0 : 0 < ℓ := by simp only [hℓ]; positivity
    have hlog : Real.log (2 + min ℓ (s.a - v)) ≤ Real.log (2 + (s.a - v)) := by
      apply Real.log_le_log _ (by linarith)
      have : 0 < min ℓ (s.a - v) ∨ min ℓ (s.a - v) ≤ 0 := lt_or_ge 0 _
      rcases le_or_gt 0 (s.a - v) with h | h
      · have := le_min hℓ0.le h; linarith
      · -- `a - v < 0` is impossible: `v ≤ a`
        have := hs'.energy_le (le_trans hd₁0 (by simp only [hd₁]; linarith [hℓ0]))
        linarith
    have := mul_le_mul_of_nonneg_left hlog hK'.le
    simp only [hd₁, hd₂]
    linarith
  · have : Real.log 4 + Real.log 2 = Real.log 8 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := hAle p
    linarith
  · have : Real.log 4 + Real.log 2 = Real.log 8 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := hAle p
    linarith
  · intro MX MY hMX hMY
    -- the two successors
    set D := H * Real.exp (-ℓ) with hD
    have hD0 : 0 < D := by positivity
    have hβX : s.β * Real.exp (-2 * (Real.log (s.β / beta S) - ℓ)) = s.β / D ^ 2 := by
      rw [show -2 * (Real.log (s.β / beta S) - ℓ) = -(2 * Real.log D) by
        rw [hD, Real.log_mul hH0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring]
      rw [Real.exp_neg, show 2 * Real.log D = ((2:ℕ):ℝ) * Real.log D by norm_num, Real.exp_nat_mul,
        Real.exp_log hD0]
      field_simp
    let eX : LCState G := ⟨s.Γ, σ * s.ρ, 0, mu S, X, s.β * Real.exp (-2 * (Real.log (s.β / beta S) - ℓ)),
      s.a - (s.a - ℓ) - (Real.log (s.β / beta S) - ℓ), MX⟩
    let eY : LCState G := ⟨s.Γ, s.ρ, s.j + 1, s.f, Y, s.β, s.a, MY⟩
    have hlevel : ∀ x ∈ S, Real.exp ℓ ≤ s.β * conv s.f s.q x := by
      intro x hx
      simp only [hS, LeanProofs.IncrRS.shell, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      exact hx.1
    refine ⟨eX, eY, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · refine ⟨S, ℓ, hSne, hlevel, Or.inr ⟨rfl, rfl, rfl⟩, hX, le_trans hcX1 hMX, rfl, Or.inl
        ⟨σ, hσ1, hσ2, hσreg, rfl, rfl, ?_⟩⟩
      exact LeanProofs.IncrRS.l4_hasPointCost_mono hXc hMX
    · refine ⟨S, ℓ, hSne, hlevel, Or.inl ⟨rfl, rfl, rfl⟩, hY, le_trans hcY1 hMY, rfl, Or.inr
        ⟨rfl, rfl, ?_⟩⟩
      exact LeanProofs.IncrRS.l4_hasPointCost_mono hYc hMY
    · show s.a - (s.a - ℓ) - (Real.log (s.β / beta S) - ℓ) = s.a - d₁ - d₂
      rfl
    · -- (sec2-branch-sum)
      obtain ⟨-, -, hpe⟩ := LeanProofs.IncrRS.pair_energy hβ hD0 hpair
      have hΔ' := hΔle p hp
      have hlogD : Real.log D = Real.log H - ℓ := by
        rw [hD, Real.log_mul hH0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hgX : lcGap eX = (s.a - (s.a - ℓ) - (Real.log (s.β / beta S) - ℓ)) -
          Real.log (s.β / D ^ 2 * l2sq (conv (mu S) X)) := by
        show s.a - (s.a - ℓ) - (Real.log (s.β / beta S) - ℓ) -
          Real.log (s.β * Real.exp (-2 * (Real.log (s.β / beta S) - ℓ)) * l2sq (conv (mu S) X)) = _
        rw [hβX]
      have hgY : lcGap eY = s.a - Real.log (s.β * l2sq (conv s.f Y)) := rfl
      rw [hgX, hgY]
      rw [hlogD] at hpe
      simp only [hd₁, hd₂, hH] at hpe ⊢
      linarith

end LeanProofs.IncrRP
