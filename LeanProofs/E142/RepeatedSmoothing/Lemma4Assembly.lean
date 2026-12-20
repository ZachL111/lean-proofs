import LeanProofs.E142.RepeatedSmoothing.Statements
import LeanProofs.E142.RepeatedSmoothing.ShellEq9
import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarFinal
import LeanProofs.E142.RepeatedSmoothing.Lemma4StepCore
import LeanProofs.E142.RepeatedSmoothing.Lemma4Exits

/-!
# repeated-smoothing, Lemma 4 (high energy): the assembly

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 362-565.

`lemma_4 : Lemma_4`. The constants, in the order of the statement:
* `C9 = max K 0`, `Cw = K'` from `equation_9` at `η₀ = 1/2` (absolute);
* `ξ, T, v_s, K_s, L_s` from `lemma4_scalar` (depending on `κ, η, τ, C₁` only);
* `v_high = max v_s 3` (the shell selection needs `e^v ≥ 2e` at every state, and `v ≥ (1-η/2) v_in`);
* `L₀ = max L_s 3`; `K₄ = 6500 e^T K_s`; `K₄' = radConst (41600000000 e^T) K_s C₁`.

For a given input, `l4_induct` follows a run of the scalar model with the real objects attached:
`hsc` is `lemma4_scalar` at the shadow of the input, `hstep` is `equation_9` (through `shell_start`,
`shell_weight_le_one`) followed by `step_core`, and the two exits are `exit1_concl`, `exit2_concl` with the
radius arithmetic of `radius_exit1`, `radius_exit2`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis LeanProofs.IterScalar

theorem l4_pos_of_log_pos {x : ℝ} (hx : 0 ≤ x) (h : 0 < Real.log x) : 0 < x := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero] at h; exact absurd h (lt_irrefl _)
  · exact h0

/-- **Lemma 4 of repeated-smoothing (high energy).** -/
theorem lemma_4 : Lemma_4 := by
  intro κ η τ C₁ hκ0 hκ1 hη0 hη1 hτ0 hτ1 hC₁
  obtain ⟨c9, hc9, K9, K9', hK9', h9⟩ := equation_9 (1 / 2) (by norm_num)
  obtain ⟨ξ, T, vh, Ks, Ls, hξ, hT1, hKs, hLs, hscal⟩ :=
    lemma4_scalar (max K9 0) K9' (le_max_right _ _) hK9'.le κ η τ C₁ hκ0 hκ1 hη0 hη1 hτ0 hτ1 hC₁
  have hexpT : 0 < Real.exp T := Real.exp_pos T
  refine ⟨max vh 3, max Ls 3, 6500 * Real.exp T * Ks, radConst (41600000000 * Real.exp T) Ks C₁,
    by positivity, radConst_pos hKs.le, ?_⟩
  intro L hL G _ _ hodd β a f hβ0 hβ1 hf hcap haL Γ ρ hpres hreg q m ι hq hcost hι hm2 hm6 hκv hvh
  have hLs' : Ls ≤ L := le_trans (le_max_left _ _) hL
  have hL3 : (3 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL1 : 1 ≤ L := by linarith
  have hLe : Real.exp 1 ≤ L := by have := Real.exp_one_lt_d9; linarith
  obtain ⟨hC, hrun⟩ := hscal L hLs'
  have hv3 : 3 ≤ Real.log (β * l2sq (conv f q)) := le_trans (le_max_right _ _) hvh
  have hvh' : vh ≤ Real.log (β * l2sq (conv f q)) := le_trans (le_max_left _ _) hvh
  have hE0 : 0 < β * l2sq (conv f q) :=
    l4_pos_of_log_pos (mul_nonneg hβ0.le (l2sq_nonneg _)) (by linarith)
  have hva : Real.log (β * l2sq (conv f q)) ≤ a := l4_log_energy_le_cap hf hcap hq hE0
  have ha1 : 1 ≤ a := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm2
  have hd : 0 < Γ.card := hpres.1.card_pos
  have hρ0 : 0 < ρ := hpres.2.1
  have hInv0 : AInv L Γ (fun θ => β * l2sq (conv f θ)) ρ ⟨β, a, f, ρ, q, m, ι, 0⟩ :=
    { β_pos := hβ0
      β_le := hβ1
      subd := hf
      cap := hcap
      pres := hpres
      reg := hreg
      dens := hq
      cost := hcost
      inv11 := fun θ _ => le_rfl
      ρ_le := le_rfl
      ρ_ge := by show ρ * (omega Γ.card L / 2) ^ 0 ≤ ρ; simp }
  have hrun0 := hrun (AState.shadow (⟨β, a, f, ρ, q, m, ι, 0⟩ : AState G)) haL hm2 hm6 hκv hva hvh'
  have hbase : (7 / 8 : ℝ) * 3 ≤ (1 - η / 2) * Real.log (β * l2sq (conv f q)) :=
    mul_le_mul (by linarith) hv3 (by norm_num) (by linarith)
  refine l4_induct (P := ⟨max K9 0, K9', η, ξ, T, 1 + τ, (Real.log L)⁻¹ ^ 2⟩)
    (Inv := AInv L Γ (fun θ => β * l2sq (conv f θ)) ρ)
    (Good := fun s =>
      (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ s.v ∧ 1 ≤ s.m ∧
      s.m ≤ Ks * (m * a ^ (1 + τ) * L ^ τ) ∧ (s.idx : ℝ) ≤ L ∧ (s.host : ℝ) ≤ Ks * Real.log L ∧
      (s.t ≤ T → (1 - η) * Real.log (β * l2sq (conv f q)) ≤ s.v - Real.log 2) ∧
      (s.a / 2 ≤ s.v → s.m ≤ η * s.a / 100 →
        (1 - η) * Real.log (β * l2sq (conv f q)) ≤ s.v - 2 * s.m - Real.log 4))
    (Kn := Ks * Real.log L) (s0 := AState.shadow (⟨β, a, f, ρ, q, m, ι, 0⟩ : AState G))
    hC ?_ ?_ ?_ ?_ ⟨β, a, f, ρ, q, m, ι, 0⟩ hInv0 rfl
  · -- the scalar half
    intro n1 n2 s1 s r1 hsw r2
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9', c10, c11⟩ := hrun0 n1 n2 s1 s r1 hsw r2
    have e7 : (s.idx : ℝ) ≤ (ι : ℝ) + L / 2 := c7
    have e8 : (s.host : ℝ) ≤ ((0 : ℕ) : ℝ) + Ks * Real.log L := c8
    have e2 : (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ s.v := c2
    refine ⟨c1, ⟨e2, c5, c6, by linarith, by simpa using e8, c9', c10⟩, c5, by linarith,
      fun hT hne d hcase => (c11 hT hne d).2 hcase⟩
  · -- one step: eq. (9), then `step_core`
    intro S hS hgood _
    obtain ⟨g1, g2, g3, g4, _, _, _⟩ := hgood
    have hv2 : 1 + Real.log 2 ≤ S.v := by
      have := l4_log_two_le_one
      have e : (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ S.v := g1
      linarith
    have hpos : 0 < S.β * l2sq (conv S.f S.q) :=
      l4_pos_of_log_pos (mul_nonneg hS.β_pos.le (l2sq_nonneg _))
        (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); unfold AState.v at hv2; linarith)
    have hexpv : Real.exp S.v = S.β * l2sq (conv S.f S.q) := Real.exp_log hpos
    have hsub : IsSubdensity (conv S.f S.q) := hS.subd.conv hS.dens
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    obtain ⟨i, hsel, hba, hbH, _, hhD, hpair, hlo, hhi, hvb, hwle⟩ :=
      h9 1 le_rfl G hodd S.β S.a S.v S.f S.q hS.β_pos hS.subd hS.cap hS.dens hexpv (by linarith)
        (shell_start hsub hexpv hv2)
    have hb1 : (1 : ℝ) ≤ 1 + i * Real.log 2 := by
      have : 0 ≤ (i : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hlog2
      linarith
    have hηpos : 0 < c9 / (1 + |1 + i * Real.log 2 - S.v|) ^ 2 := by positivity
    have hη1' : c9 / (1 + |1 + i * Real.log 2 - S.v|) ^ 2 ≤ 1 :=
      shell_weight_le_one hS.β_pos.le hsub.1 hexpv hsel
    have hw16 : Real.log 16 ≤ Real.log (256 / (c9 / (1 + |1 + i * Real.log 2 - S.v|) ^ 2)) := by
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ hηpos]; linarith
    exact step_core hodd hS hL1 g2 g4 hb1 hba hbH hhD hpair hlo hhi
      (hvb.trans (by linarith [le_max_left K9 0])) hw16 hwle
  · -- the first exit
    intro S hS hgood ht
    obtain ⟨g1, g2, g3, g4, g5, g6, _⟩ := hgood
    have e1 : (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ S.v := g1
    have hpos : 0 < S.β * l2sq (conv S.f S.q) :=
      l4_pos_of_log_pos (mul_nonneg hS.β_pos.le (l2sq_nonneg _)) (by unfold AState.v at e1; linarith)
    obtain ⟨Γ', ρ', hV', hreg', hρ', hen, hcard, hrad⟩ :=
      exit1_concl hS hL1 g2 g4 (by linarith : (0 : ℝ) ≤ T) hpos ht (g6 ht)
    refine ⟨Γ', ρ', hV', hreg', hρ', hen, ?_, ?_⟩
    · have e3 : S.m ≤ Ks * (m * a ^ (1 + τ) * L ^ τ) := g3
      have := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 6500 * Real.exp T)
      linarith
    · exact radius_exit1 hd hLe hρ0 (by positivity) hKs hC₁ hm0 hm6 ha1 haL hτ0 (by linarith)
        (by linarith [show (1 : ℝ) ≤ S.m from g2]) g3 g5 hrad
  · -- the second exit
    intro S hS hgood h1 h2
    obtain ⟨g1, g2, g3, g4, g5, _, g7⟩ := hgood
    have e1 : (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ S.v := g1
    have hpos : 0 < S.β * l2sq (conv S.f S.q) :=
      l4_pos_of_log_pos (mul_nonneg hS.β_pos.le (l2sq_nonneg _)) (by unfold AState.v at e1; linarith)
    obtain ⟨ρ', hV', hreg', hρ', hen, hrad⟩ := exit2_concl hS hL1 g4 hpos (g7 h1 h2)
    refine ⟨Γ, ρ', hV', hreg', hρ', hen, ?_, ?_⟩
    · have h0 : 0 ≤ m * a ^ (1 + τ) * L ^ τ :=
        mul_nonneg (mul_nonneg hm0.le (Real.rpow_nonneg (by linarith) _))
          (Real.rpow_nonneg (by linarith) _)
      have : 0 ≤ 6500 * Real.exp T * Ks * (m * a ^ (1 + τ) * L ^ τ) :=
        mul_nonneg (by positivity) h0
      linarith
    · exact radius_exit2 hd hLe hρ0 hKs.le g5 hrad

end LeanProofs.E142.RepeatedSmoothing
