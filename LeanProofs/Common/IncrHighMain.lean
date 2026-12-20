import LeanProofs.Common.IncrHighInduct
import LeanProofs.Common.IncrHighScalarFinal
import LeanProofs.Common.IncrRSShellEq9
import LeanProofs.Common.IncrRSLemma4StepCore

/-!
# Lemma 2.4 of `replica-permutation` and `coupled-skipping` (high-energy smoothing): the assembly

Paper: erdos-142 commit 1d79401, `replica-permutation/main.tex`, lines 465-664 (`coupled-skipping/main.tex`
has the same text).

`high_energy_of_claim`: the main assertion (sec2-high-energy) of Lemma 2.4, from the local contraction claim
of Step 3. Its statement is, word for word, the body of `Lemma_2_4_main` of both papers. The constants, in
the order of the statement:

* `C9 = max K 0`, `Cw = K'` from the shell display (sec2-shell-props) at `η₀ = 1/2` (`equation_9`; absolute);
* `K, c, G₀, T₀` from the local contraction claim at `B` (the model uses `min(c, 1/2)`);
* `ξ, T, v_s, K_s, U_s` from `rp_scalar` (depending on `κ, η, τ, C₁, B`);
* `v_high = max(v_s, 3)` (the shell selection needs `e^v ≥ 2e` at every state);
* `C = max(6500 e^T K_s, radConst (41600000000 e^T) K_s C₁)`; `U₀ = U_s ≥ 10`.

For a given input `rp_induct` follows a run of the scalar model with the real objects attached: Step 2 is
`step_core` at the shell of `equation_9`, a group is `group_step` (the claim), the exits are `exit1_axes` and
`exit2_concl` with the radius arithmetic of `radius_exit1`, `radius_exit2`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Incr

open LeanProofs.FinAnalysis LeanProofs.IterScalar
open LeanProofs.IncrRS LeanProofs.IncrRP

theorem pos_of_log_pos {x : ℝ} (hx : 0 ≤ x) (h : 0 < Real.log x) : 0 < x := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero] at h; exact absurd h (lt_irrefl _)
  · exact h0

set_option maxHeartbeats 1000000 in
/-- **The main assertion of Lemma 2.4** (eq. (sec2-high-energy)), from the local contraction claim. -/
theorem high_energy_of_claim (hclaim : LocalContractionClaim) :
    ∀ κ η τ C₁ B : ℝ, 0 < κ → κ < 1 / 4 → 0 < η → η < 1 / 4 → 0 < τ → τ < 1 / 4 → 1 ≤ C₁ →
      0 < B → B < 1 →
    ∃ vHigh Cst U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U →
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (β a : ℝ) (f : G → ℝ), IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → 0 < β → β ≤ 1 →
      a ≤ C₁ * U →
    ∀ (Γ : Finset (AddChar G ℂ)) (r : ℝ), IsBohrPresentation Γ r → IsRegular Γ r →
    ∀ (q : G → ℝ) (m : ℝ) (j : ℕ), IsDensity q → HasPointCost q Γ r U m j → 1 ≤ m →
      (j : ℝ) ≤ U / 2 → U ≤ m → m ≤ U ^ 6 →
      κ * a ≤ Real.log (β * l2sq (conv f q)) → vHigh ≤ Real.log (β * l2sq (conv f q)) →
    ∃ (Γnew : Finset (AddChar G ℂ)) (r' : ℝ),
      IsBohrPresentation (Γ ∪ Γnew) r' ∧ IsRegular (Γ ∪ Γnew) r' ∧ r' ≤ r ∧
      Real.exp ((1 - η) * Real.log (β * l2sq (conv f q))) ≤
        β * l2sq (conv f (mu (bohr (Γ ∪ Γnew) r'))) ∧
      (Γnew.card : ℝ) ≤ Cst * m * a ^ B * U ^ τ ∧
      Real.log (r / r') ≤ Cst * Real.log U * Real.log (2 * (Γ.card : ℝ) * U) := by
  intro κ η τ C₁ B hκ0 hκ1 hη0 hη1 hτ0 hτ1 hC₁ hB0 hB1
  obtain ⟨c9, hc9, K9, K9', hK9', h9⟩ := equation_9 (1 / 2) (by norm_num)
  obtain ⟨K, c, G₀, T₀, hK1, hc, hG₀, hT₀, hKG₀, hcl⟩ := hclaim B hB0 hB1
  have hc'0 : 0 < min c (1 / 2) := lt_min hc (by norm_num)
  have hc'1 : min c (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ξ, T, vh, Ks, Us, hξ, hT1, hKs, hUs, hscal⟩ :=
    rp_scalar (max K9 0) K9' (le_max_right _ _) hK9'.le κ η τ C₁ B hκ0 hκ1 hη0 hη1 hτ0 hτ1 hC₁ hB0 hB1
      K (min c (1 / 2)) G₀ T₀ hK1 hc'0 hc'1 hG₀ hT₀ hKG₀
  have hexpT : 0 < Real.exp T := Real.exp_pos T
  refine ⟨max vh 3,
    max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁), Us, ?_⟩
  intro U hU G _ _ hodd β a f hf hcap hβ0 hβ1 haU Γ ρ hpres hreg q m ι hq hcost hm1 hι hmU hm6 hκv hvh
  have hU10 : 10 ≤ U := hUs.trans hU
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hUe : Real.exp 1 ≤ U := by have := Real.exp_one_lt_d9; linarith
  obtain ⟨hCC, hRC, hKU, hrun⟩ := hscal U hU
  have hv3 : 3 ≤ Real.log (β * l2sq (conv f q)) := le_trans (le_max_right _ _) hvh
  have hvh' : vh ≤ Real.log (β * l2sq (conv f q)) := le_trans (le_max_left _ _) hvh
  have hE0 : 0 < β * l2sq (conv f q) :=
    pos_of_log_pos (mul_nonneg hβ0.le (l2sq_nonneg _)) (by linarith)
  have hva : Real.log (β * l2sq (conv f q)) ≤ a := l4_log_energy_le_cap hf hcap hq hE0
  have ha1 : 1 ≤ a := by linarith
  have hm0 : 0 < m := by linarith
  have hd : 0 < Γ.card := hpres.1.card_pos
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hd
  have hρ0 : 0 < ρ := hpres.2.1
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hlogdU : 0 ≤ Real.log (2 * (Γ.card : ℝ) * U) := Real.log_nonneg (by nlinarith)
  have hX0 : 0 ≤ m * a ^ B * U ^ τ :=
    mul_nonneg (mul_nonneg hm0.le (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hU0.le _)
  have hXle : m * a ^ B * U ^ τ ≤ m * a ^ (1 + τ) * U ^ τ := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hU0.le _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) hm0.le
  have hGpos : 0 < (Real.log U)⁻¹ ^ 2 := hRC.G_pos
  have hKG : (K : ℝ) * (Real.log U)⁻¹ ^ 2 < 1 := by
    have h1 : (Real.log U)⁻¹ ^ 2 ≤ G₀ := hRC.G_le
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    linarith
  have hInv0 : AInv U Γ (fun θ => β * l2sq (conv f θ)) ρ ⟨β, a, f, ρ, q, m, ι, 0⟩ :=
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
      ρ_ge := by show ρ * (omega Γ.card U / 2) ^ 0 ≤ ρ; simp }
  have hrun0 := hrun (AState.shadow (⟨β, a, f, ρ, q, m, ι, 0⟩ : AState G)) haU hmU hm6 hκv hva hvh'
  have hbase : (7 / 8 : ℝ) * 3 ≤ (1 - η / 2) * Real.log (β * l2sq (conv f q)) :=
    mul_le_mul (by linarith) hv3 (by norm_num) (by linarith)
  refine rp_induct (PC := ⟨max K9 0, K9', η, ξ, T, 1 + τ, (Real.log U)⁻¹ ^ 2⟩)
    (P := ⟨B, K, min c (1 / 2), G₀, T₀, T, η, (Real.log U)⁻¹ ^ 2⟩) hξ hT1 rfl rfl
    (Inv := AInv U Γ (fun θ => β * l2sq (conv f θ)) ρ)
    (Good := fun s =>
      (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ s.v ∧ 1 ≤ s.m ∧
      s.m ≤ Ks * (m * a ^ B * U ^ τ) ∧ (s.idx : ℝ) + K ≤ U ∧ (s.host : ℝ) ≤ Ks * Real.log U ∧
      (s.t ≤ T → (1 - η) * Real.log (β * l2sq (conv f q)) ≤ s.v - Real.log 2) ∧
      (s.a / 2 ≤ s.v → s.m ≤ η * s.a / 100 →
        (1 - η) * Real.log (β * l2sq (conv f q)) ≤ s.v - 2 * s.m - Real.log 4) ∧ 0 < s.a)
    (Pre := fun s => T < s.t ∧ s.t < (Real.log U)⁻¹ ^ 2 * s.a ∧ η * s.a / 100 < s.m ∧ T₀ < s.t ∧
      s.t ≤ G₀ * s.m)
    (Kn := Ks * Real.log U) (s0 := AState.shadow (⟨β, a, f, ρ, q, m, ι, 0⟩ : AState G))
    ?_ ?_ ?_ ?_ ?_ ⟨β, a, f, ρ, q, m, ι, 0⟩ hInv0 rfl
  · -- the scalar half
    intro n1 n2 s1 s r1 hsw r2
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9', c10, c11⟩ := hrun0 n1 n2 s1 s r1 hsw r2
    have e7 : (s.idx : ℝ) + K ≤ (ι : ℝ) + U / 2 := c7
    have e8 : (s.host : ℝ) ≤ ((0 : ℕ) : ℝ) + Ks * Real.log U := c8
    have e2 : (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ s.v := c2
    have hsa : 0 < s.a := by linarith
    exact ⟨c1, ⟨e2, c5, c6, by linarith, by simpa using e8, c9', c10, hsa⟩, c5,
      fun hT hne hcase => ⟨hT, c11 hT hne hcase⟩⟩
  · -- one step of Step 2: the shell, then `step_core`
    intro S hS hgood _
    obtain ⟨g1, g2, g3, g4, _, _, _, _⟩ := hgood
    have hidx : (S.idx : ℝ) ≤ U := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have e : (S.idx : ℝ) + K ≤ U := g4
      linarith
    have hv2 : 1 + Real.log 2 ≤ S.v := by
      have := l4_log_two_le_one
      have e : (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ S.v := g1
      linarith
    have hpos : 0 < S.β * l2sq (conv S.f S.q) :=
      pos_of_log_pos (mul_nonneg hS.β_pos.le (l2sq_nonneg _))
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
    exact step_core hodd hS hU1 g2 hidx hb1 hba hbH hhD hpair hlo hhi
      (hvb.trans (by linarith [le_max_left K9 0])) hw16 hwle
  · -- one group: the local contraction claim
    intro S hS hgood hpre
    obtain ⟨g1, g2, g3, g4, _, _, _, g8⟩ := hgood
    obtain ⟨p1, p2, p3, p4, p5⟩ := hpre
    exact group_step hU1 hB0 (min_le_left _ _) hGpos hKG hRC.G_le (by linarith)
      (hcl U _ hU10 hKU G hodd) hS g2 g4 g8 p1 p2 p3 p4 p5
  · -- the small-gap exit
    intro S hS hgood ht
    obtain ⟨g1, g2, g3, g4, g5, g6, _, _⟩ := hgood
    have hidx : (S.idx : ℝ) ≤ U := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have e : (S.idx : ℝ) + K ≤ U := g4
      linarith
    have e1 : (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ S.v := g1
    have hpos : 0 < S.β * l2sq (conv S.f S.q) :=
      pos_of_log_pos (mul_nonneg hS.β_pos.le (l2sq_nonneg _)) (by unfold AState.v at e1; linarith)
    obtain ⟨Γnew, ρ', hV', hreg', hρ', hen, hcard, hrad⟩ :=
      exit1_axes hS hU1 g2 hidx (by linarith : (0 : ℝ) ≤ T) hpos ht (g6 ht)
    have e3 : S.m ≤ Ks * (m * a ^ B * U ^ τ) := g3
    refine ⟨Γnew, ρ', hV', hreg', hρ', hen, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 6500 * Real.exp T)
      have h2 : 6500 * Real.exp T * (Ks * (m * a ^ B * U ^ τ))
          ≤ max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁)
            * (m * a ^ B * U ^ τ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
      have h3 : max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁) * m * a ^ B
          * U ^ τ = max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁)
            * (m * a ^ B * U ^ τ) := by ring
      rw [h3]; linarith
    · have h1 := radius_exit1 hd hUe hρ0 (by positivity : (0 : ℝ) < 41600000000 * Real.exp T) hKs hC₁
        hm0 hm6 ha1 haU hτ0 (by linarith) (by linarith [show (1 : ℝ) ≤ S.m from g2])
        (e3.trans (mul_le_mul_of_nonneg_left hXle hKs.le)) g5 hrad
      have h2 : radConst (41600000000 * Real.exp T) Ks C₁
          * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U))
          ≤ max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁)
            * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hlogU hlogdU)
      rw [mul_assoc]; linarith
  · -- the low-cost exit
    intro S hS hgood h1 h2
    obtain ⟨g1, g2, g3, g4, g5, _, g7, _⟩ := hgood
    have hidx : (S.idx : ℝ) ≤ U := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have e : (S.idx : ℝ) + K ≤ U := g4
      linarith
    have e1 : (1 - η / 2) * Real.log (β * l2sq (conv f q)) ≤ S.v := g1
    have hpos : 0 < S.β * l2sq (conv S.f S.q) :=
      pos_of_log_pos (mul_nonneg hS.β_pos.le (l2sq_nonneg _)) (by unfold AState.v at e1; linarith)
    obtain ⟨ρ', hV', hreg', hρ', hen, hrad⟩ := exit2_concl hS hU1 hidx hpos (g7 h1 h2)
    refine ⟨∅, ρ', ?_, ?_, hρ', ?_, ?_, ?_⟩
    · rw [Finset.union_empty]; exact hV'
    · rw [Finset.union_empty]; exact hreg'
    · rw [Finset.union_empty]; exact hen
    · have hC0 : 0 ≤ max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁) :=
        le_trans (by positivity) (le_max_left _ _)
      have h3 : max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁) * m * a ^ B
          * U ^ τ = max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁)
            * (m * a ^ B * U ^ τ) := by ring
      rw [h3]
      simpa using mul_nonneg hC0 hX0
    · have h3 := radius_exit2 (A := 41600000000 * Real.exp T) (C₁ := C₁) hd hUe hρ0 hKs.le g5 hrad
      have h4 : radConst (41600000000 * Real.exp T) Ks C₁
          * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U))
          ≤ max (6500 * Real.exp T * Ks) (radConst (41600000000 * Real.exp T) Ks C₁)
            * (Real.log U * Real.log (2 * (Γ.card : ℝ) * U)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hlogU hlogdU)
      rw [mul_assoc]; linarith

end LeanProofs.Incr
