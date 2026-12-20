import LeanProofs.E142.RepeatedSmoothing.Lemma4Step

/-!
# repeated-smoothing, Lemma 4: one step (node L4c), assembled

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 410-445.

`step_core`: at a real state satisfying the invariant, with a shell `S` satisfying the inequalities of (9)
(`b ≥ 1` is `B₀ = 1`), there is the scalar data `SiftData` of the model whose energies `v_X(p)`, `v_Y(p)` are
the log energies of the outputs of Lemma 3 at moment `p`, and for every `p ≥ 1` and every budget at least
the cost (7) each alternative of table (12) is again a real state satisfying the invariant, whose shadow is
the model's `stX` / `stY`. This is what `l4_induct` asks of the analysis:

* the fields of `SiftData` from eq. (9) (hypotheses), eq. (6) (`eq6_core`, `le_two_exp_mul_siftWeight`),
  line 319 (`siftA_cost_ge`), the caps of table (12) (`cap_X`), and the pairing (13) (`pair_energy` from
  `lemma_3`);
* invariant (11) through table (12) (`inv11_X`); the new host `V_*` is a regular dilate with relative radius
  in `[ω/2, ω]`, so the rank is unchanged and the radius loses at most the factor `2/ω`;
* the index is `0` at the new host (`X`) and `ι + 1` at the old one (`Y`), as Lemma 3 gives.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem step_core (hodd : Odd (Fintype.card G)) {L : ℝ} {Γ : Finset (AddChar G ℂ)}
    {E₀ : (G → ℝ) → ℝ} {ρ₀ : ℝ} {S : AState G} (hS : AInv L Γ E₀ ρ₀ S) (hL : 1 ≤ L) (hm : 1 ≤ S.m)
    (hidx : (S.idx : ℝ) ≤ L) {C9 Cw b w : ℝ} {Sh : Finset G} (hb1 : 1 ≤ b) (hba : b ≤ S.a)
    (hbH : Real.exp b ≤ S.β / beta Sh)
    (hhD : ∀ x, mu Sh x ≤ S.β / beta Sh * Real.exp (-b) * conv S.f S.q x)
    (hpair : Real.exp b ≤ S.β * 𝔼 x, conv S.f S.q x * mu Sh x)
    (hlo : S.v - w ≤ 2 * b - Real.log (S.β / beta Sh))
    (hhi : 2 * b - Real.log (S.β / beta Sh) ≤ S.v)
    (hvb : S.v ≤ b + C9) (hw16 : Real.log 16 ≤ w)
    (hwle : w ≤ Cw * Real.log (2 + min b (S.a - S.v))) :
    ∃ d : SiftData C9 Cw S.shadow, ∀ p : ℕ, 1 ≤ p →
      (∀ m', d.mX p ≤ m' → ∃ S' : AState G, AInv L Γ E₀ ρ₀ S' ∧ S'.shadow = d.stX p m') ∧
      (∀ m', d.mY p ≤ m' → ∃ S' : AState G, AInv L Γ E₀ ρ₀ S' ∧ S'.shadow = d.stY p m') := by
  classical
  have hβ := hS.β_pos
  have hSh : Sh.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, beta_empty, div_zero] at hbH
    exact absurd hbH (not_le.2 (Real.exp_pos b))
  have hbeta := beta_pos hSh
  have hH : 0 < S.β / beta Sh := by positivity
  have hD : 0 < S.β / beta Sh * Real.exp (-b) := by positivity
  have hD1 : 1 ≤ S.β / beta Sh * Real.exp (-b) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos b)]; linarith
  have hbU : b ≤ Real.log (S.β / beta Sh) := (Real.le_log_iff_exp_le hH).2 hbH
  have hlogD : Real.log (S.β / beta Sh * Real.exp (-b)) = Real.log (S.β / beta Sh) - b := by
    rw [Real.log_mul hH.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hh : IsDensity (mu Sh) := isDensity_mu hSh
  have hhcap : ∀ x, S.β * mu Sh x ≤ Real.exp (Real.log (S.β / beta Sh)) := by
    intro x
    rw [Real.exp_log hH, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mu_le Sh x) hβ.le
  have hcapX : ∀ x, S.β / (S.β / beta Sh * Real.exp (-b)) ^ 2 * mu Sh x
      ≤ Real.exp (2 * b - Real.log (S.β / beta Sh)) := fun x => cap_X hβ hSh x
  -- the dilate `V_*`
  have hd : 0 < Γ.card := hS.pres.1.card_pos
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hd
  have hρ := hS.pres.2.1
  have hω : 0 < omega Γ.card L := omega_pos hd (by linarith)
  have hω1 : omega Γ.card L ≤ 1 := by
    unfold omega
    apply inv_le_one_of_one_le₀
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    nlinarith
  obtain ⟨s, hs1, hs2, hsreg⟩ := exists_isRegular_dilate (Γ := Γ) hρ hω
  have hs0 : 0 < s := by linarith
  -- eq. (6)
  have hSne : (bohr Γ (s * S.ρ)).Nonempty := bohr_nonempty Γ (by positivity)
  have hw0 : ∀ z, 0 ≤ siftWeight Γ S.ρ L S.idx s z := corr_nonneg (mu_nonneg _) (mu_nonneg _)
  have hw1 : 𝔼 z, siftWeight Γ S.ρ L S.idx s z = 1 := by
    rw [siftWeight, expect_corr, expect_mu hSne, expect_mu (hostPlus_nonempty hρ.le), one_mul]
  have hqw := le_two_exp_mul_siftWeight hS.pres hS.reg hS.cost hL hidx hs1 hs2
  have hJ0 : ∀ z, 0 ≤ siftJ S.β S.f (mu Sh) z := siftJ_nonneg hβ.le hS.subd.1 hh.1
  have hb' : Real.exp b ≤ 𝔼 z, S.q z * siftJ S.β S.f (mu Sh) z := by
    rw [expect_mul_siftJ]; exact hpair
  obtain ⟨_, hMpos, hA0, hconc, hAle, _⟩ := eq6_core hw0 hw1 hJ0 hS.dens hqw hb' hm
  -- Lemma 3 at every moment
  have hL3 := fun (p : ℕ) (hp : 1 ≤ p) =>
    lemma_3 G hodd L Γ S.ρ hS.pres hS.reg S.q S.m S.idx hS.dens hS.cost hm hidx S.β S.a
      (Real.log (S.β / beta Sh)) b S.f (mu Sh) hβ hS.β_le hS.subd hh.isSubdensity hS.cap hhcap hpair
      s hs1 hs2 hsreg p hp
  choose X Y hXd hYd hXc hYc _ _ _ _ hXY using hL3
  have hen := fun (p : ℕ) (hp : 1 ≤ p) => pair_energy hβ hD (hXY p hp)
  obtain ⟨vX, hvX⟩ : ∃ vX : ℕ → ℝ, ∀ (p : ℕ) (hp : 1 ≤ p), vX p =
      Real.log (S.β / (S.β / beta Sh * Real.exp (-b)) ^ 2 * l2sq (conv (mu Sh) (X p hp))) :=
    ⟨fun p => if hp : 1 ≤ p then
      Real.log (S.β / (S.β / beta Sh * Real.exp (-b)) ^ 2 * l2sq (conv (mu Sh) (X p hp))) else 0,
      fun p hp => dif_pos hp⟩
  obtain ⟨vY, hvY⟩ : ∃ vY : ℕ → ℝ, ∀ (p : ℕ) (hp : 1 ≤ p), vY p =
      Real.log (S.β * l2sq (conv S.f (Y p hp))) :=
    ⟨fun p => if hp : 1 ≤ p then Real.log (S.β * l2sq (conv S.f (Y p hp))) else 0,
      fun p hp => dif_pos hp⟩
  let d : SiftData C9 Cw S.shadow :=
    { b := b
      U := Real.log (S.β / beta Sh)
      w := w
      A := siftA (siftWeight Γ S.ρ L S.idx s) (siftJ S.β S.f (mu Sh)) b
      vX := vX
      vY := vY
      one_le_b := hb1
      b_le_a := hba
      b_le_U := hbU
      shell_lo := hlo
      shell_hi := hhi
      v_le_b := hvb
      log16_le_w := hw16
      w_le := hwle
      A_zero := hA0
      A_concave := fun p => by
        have := hconc (p + 1) (by omega)
        simpa [siftDelta] using this
      A_le := fun p _ => hAle p
      cost_ge := fun p => siftA_cost_ge hw0 hw1 hJ0 (siftJ_le_left hS.cap hh.isSubdensity)
        (siftJ_le_right hhcap hS.subd) p (hMpos p)
      vX_le := fun p hp => by
        rw [hvX p hp]
        exact l4_log_energy_le_cap hh.isSubdensity hcapX (hXd p hp) (hen p hp).2.1
      vY_le := fun p hp => by
        rw [hvY p hp]
        exact l4_log_energy_le_cap hS.subd hS.cap (hYd p hp) (hen p hp).1
      pair := fun p hp => by
        rw [hvX p hp, hvY p hp]
        have := (hen p hp).2.2
        rw [hlogD] at this
        simp only [siftDelta] at this
        linarith }
  refine ⟨d, fun p hp => ⟨fun m' hm' => ?_, fun m' hm' => ?_⟩⟩
  · -- the `X` alternative of table (12)
    refine ⟨⟨S.β / (S.β / beta Sh * Real.exp (-b)) ^ 2, 2 * b - Real.log (S.β / beta Sh), mu Sh,
      s * S.ρ, X p hp, m', 0, S.host + 1⟩, ?_, ?_⟩
    · exact
        { β_pos := by show 0 < S.β / (S.β / beta Sh * Real.exp (-b)) ^ 2; positivity
          β_le := (div_le_self hβ.le (one_le_pow₀ hD1)).trans hS.β_le
          subd := hh.isSubdensity
          cap := hcapX
          pres := ⟨hS.pres.1, by show 0 < s * S.ρ; positivity,
            mul_le_one₀ (hs2.trans hω1) hρ.le hS.pres.2.2⟩
          reg := hsreg
          dens := hXd p hp
          cost := l4_hasPointCost_mono (hXc p hp) hm'
          inv11 := fun θ hθ => (inv11_X hβ.le hD hS.dens hh.1 hθ.1 hhD).trans (hS.inv11 θ hθ)
          ρ_le := by
            show s * S.ρ ≤ ρ₀
            have h1 : s * S.ρ ≤ 1 * S.ρ := mul_le_mul_of_nonneg_right (hs2.trans hω1) hρ.le
            linarith [hS.ρ_le]
          ρ_ge := by
            show ρ₀ * (omega Γ.card L / 2) ^ (S.host + 1) ≤ s * S.ρ
            have h1 := hS.ρ_ge
            have h2 : ρ₀ * (omega Γ.card L / 2) ^ S.host * (omega Γ.card L / 2)
                ≤ S.ρ * (omega Γ.card L / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
            have h3 : S.ρ * (omega Γ.card L / 2) ≤ S.ρ * s := mul_le_mul_of_nonneg_left hs1 hρ.le
            rw [pow_succ]; linarith }
    · show (⟨2 * b - Real.log (S.β / beta Sh),
        Real.log (S.β / (S.β / beta Sh * Real.exp (-b)) ^ 2 * l2sq (conv (mu Sh) (X p hp))), m', 0,
        S.host + 1⟩ : L4State) = d.stX p m'
      rw [← hvX p hp]; rfl
  · -- the `Y` alternative of table (12)
    refine ⟨⟨S.β, S.a, S.f, S.ρ, Y p hp, m', S.idx + 1, S.host⟩, ?_, ?_⟩
    · exact
        { β_pos := hβ
          β_le := hS.β_le
          subd := hS.subd
          cap := hS.cap
          pres := hS.pres
          reg := hS.reg
          dens := hYd p hp
          cost := l4_hasPointCost_mono (hYc p hp) hm'
          inv11 := hS.inv11
          ρ_le := hS.ρ_le
          ρ_ge := hS.ρ_ge }
    · show (⟨S.a, Real.log (S.β * l2sq (conv S.f (Y p hp))), m', S.idx + 1, S.host⟩ : L4State)
        = d.stY p m'
      rw [← hvY p hp]; rfl

end LeanProofs.E142.RepeatedSmoothing
