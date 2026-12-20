import LeanProofs.E142.RepeatedSmoothing.Lemma4Exit2
import LeanProofs.E142.RepeatedSmoothing.Lemma4State

/-!
# repeated-smoothing, Lemma 4: what the two exits give for the input, and the radius arithmetic

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 392-408 and 561-564.

* `exit1_concl`, `exit2_concl`: the two exits at a real state satisfying the invariant, transported to the
  input by invariant (11) ("Again (11) suffices", line 408; "The final exit gives (10) by (11)", line 563).
* `l4_log_budget_le`: `log m ≤ log K + 2 log C₁ + 9 log L` from `m ≤ K m_in a_in^{1+τ} L^τ`.
* `l4_log_radius_le`, `l4_log_radius_final`: "Each change of host costs at most a factor `2/ω` in inverse radius"
  (line 562), as a bound for `log(r(V)/r(C))` by a multiple of `log L log(2dL)`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The first exit, for the input. -/
theorem exit1_concl {L : ℝ} {Γ : Finset (AddChar G ℂ)} {βin : ℝ} {fin : G → ℝ} {ρ₀ : ℝ} {S : AState G}
    (hS : AInv L Γ (fun θ => βin * l2sq (conv fin θ)) ρ₀ S) (hL : 1 ≤ L) (hm : 1 ≤ S.m)
    (hidx : (S.idx : ℝ) ≤ L) {T Vin : ℝ} (hT : 0 ≤ T) (hpos : 0 < S.β * l2sq (conv S.f S.q))
    (ht : S.shadow.t ≤ T) (hV : Vin ≤ S.v - Real.log 2) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ), IsBohrPresentation Γ' ρ' ∧ IsRegular Γ' ρ' ∧ ρ' ≤ ρ₀ ∧
      Real.exp Vin ≤ βin * l2sq (conv fin (mu (bohr Γ' ρ'))) ∧
      (Γ'.card : ℝ) ≤ Γ.card + 6500 * Real.exp T * S.m ∧
      ρ₀ * (omega Γ.card L / 2) ^ S.host / (41600000000 * Real.exp T * ((Γ.card : ℝ) ^ 2 * S.m)) ≤ ρ' := by
  obtain ⟨Γ', ρ', _, hcard, hV', hreg', hlo, hhi, hen⟩ :=
    exit1 hS.pres hS.reg hS.dens hS.cost hm hL hidx hS.β_pos hS.subd hS.cap hT hpos ht
  have hd : (0 : ℝ) < Γ.card := by exact_mod_cast hS.pres.1.card_pos
  refine ⟨Γ', ρ', hV', hreg', hhi.trans hS.ρ_le, ?_, hcard, ?_⟩
  · have h1 := hS.inv11 (mu (bohr Γ' ρ')) (isDensity_mu (bohr_nonempty Γ' hV'.2.1.le))
    have h2 : Real.exp Vin ≤ S.β * l2sq (conv S.f S.q) / 2 := by
      calc Real.exp Vin ≤ Real.exp (S.v - Real.log 2) := Real.exp_le_exp.2 hV
        _ = S.β * l2sq (conv S.f S.q) / 2 := by
            rw [Real.exp_sub, Real.exp_log (by norm_num), AState.v, Real.exp_log hpos]
    exact h2.trans (hen.trans h1)
  · refine le_trans ?_ hlo
    exact div_le_div_of_nonneg_right hS.ρ_ge (by positivity)

/-- The second exit, for the input. The frequency set is unchanged. -/
theorem exit2_concl {L : ℝ} {Γ : Finset (AddChar G ℂ)} {βin : ℝ} {fin : G → ℝ} {ρ₀ : ℝ} {S : AState G}
    (hS : AInv L Γ (fun θ => βin * l2sq (conv fin θ)) ρ₀ S) (hL : 1 ≤ L) (hidx : (S.idx : ℝ) ≤ L)
    {Vin : ℝ} (hpos : 0 < S.β * l2sq (conv S.f S.q)) (hV : Vin ≤ S.v - 2 * S.m - Real.log 4) :
    ∃ ρ' : ℝ, IsBohrPresentation Γ ρ' ∧ IsRegular Γ ρ' ∧ ρ' ≤ ρ₀ ∧
      Real.exp Vin ≤ βin * l2sq (conv fin (mu (bohr Γ ρ'))) ∧
      ρ₀ * (omega Γ.card L / 2) ^ S.host / (1000 * (Γ.card : ℝ)) ≤ ρ' := by
  obtain ⟨s, hs1, hs2, hsreg, hspres, hen⟩ :=
    exit2 hS.pres hS.reg hS.dens hS.cost hL hidx hS.β_pos.le hS.subd.1
  have hd : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hS.pres.1.card_pos
  have hρ := hS.pres.2.1
  have hs0 : 0 ≤ s := le_trans (by positivity) hs1
  have hs1' : s ≤ 1 := by
    refine hs2.trans ?_
    rw [div_le_one (by positivity)]; linarith
  refine ⟨s * S.ρ, hspres, hsreg, ?_, ?_, ?_⟩
  · have : s * S.ρ ≤ 1 * S.ρ := mul_le_mul_of_nonneg_right hs1' hρ.le
    linarith [hS.ρ_le]
  · have h1 := hS.inv11 (mu (bohr Γ (s * S.ρ))) (isDensity_mu (bohr_nonempty Γ hspres.2.1.le))
    refine le_trans ?_ h1
    have e : Real.exp (S.v - 2 * S.m - Real.log 4) =
        S.β * l2sq (conv S.f S.q) / (4 * Real.exp (2 * S.m)) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num), AState.v, Real.exp_log hpos]
      field_simp
    calc Real.exp Vin ≤ Real.exp (S.v - 2 * S.m - Real.log 4) := Real.exp_le_exp.2 hV
      _ = S.β * l2sq (conv S.f S.q) / (4 * Real.exp (2 * S.m)) := e
      _ ≤ S.β * l2sq (conv S.f (mu (bohr Γ (s * S.ρ)))) := by
          rw [div_le_iff₀ (by positivity)]; linarith
  · have h1 : ρ₀ * (omega Γ.card L / 2) ^ S.host / (1000 * (Γ.card : ℝ)) ≤ S.ρ / (1000 * (Γ.card : ℝ)) :=
      div_le_div_of_nonneg_right hS.ρ_ge (by positivity)
    have h2 : S.ρ / (1000 * (Γ.card : ℝ)) = 1 / (1000 * (Γ.card : ℝ)) * S.ρ := by ring
    have h3 : 1 / (1000 * (Γ.card : ℝ)) * S.ρ ≤ s * S.ρ := mul_le_mul_of_nonneg_right hs1 hρ.le
    linarith

/-- `log m ≤ log K + 2 log C₁ + 9 log L` when `m ≤ K m_in a_in^{1+τ} L^τ`, `m_in ≤ L⁶`, `1 ≤ a_in ≤ C₁L`. -/
theorem l4_log_budget_le {Ks C₁ L m a τ M : ℝ} (hKs : 0 < Ks) (hC₁ : 1 ≤ C₁) (hL : 1 ≤ L) (hm0 : 0 < m)
    (hm : m ≤ L ^ 6) (ha1 : 1 ≤ a) (ha : a ≤ C₁ * L) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hM0 : 0 < M)
    (hM : M ≤ Ks * (m * a ^ (1 + τ) * L ^ τ)) :
    Real.log M ≤ Real.log Ks + 2 * Real.log C₁ + 9 * Real.log L := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have hap : 0 < a ^ (1 + τ) := Real.rpow_pos_of_pos ha0 _
  have hLp : 0 < L ^ τ := Real.rpow_pos_of_pos hL0 _
  have h1 := Real.log_le_log hM0 hM
  rw [Real.log_mul hKs.ne' (by positivity), Real.log_mul (by positivity) hLp.ne',
    Real.log_mul hm0.ne' hap.ne', Real.log_rpow ha0, Real.log_rpow hL0] at h1
  have h2 : Real.log m ≤ 6 * Real.log L := by
    have := Real.log_le_log hm0 hm
    rw [Real.log_pow] at this; exact_mod_cast this
  have h3 : Real.log a ≤ Real.log C₁ + Real.log L := by
    have := Real.log_le_log ha0 ha
    rwa [Real.log_mul (by linarith) hL0.ne'] at this
  have h4 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have h5 : 0 ≤ Real.log L := Real.log_nonneg hL
  have h7 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ) h4
  have h8 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ) h5
  nlinarith

/-- A host of radius at least `ρ_in (ω/2)^h / B` has `log(ρ_in/ρ') ≤ log B + h (log 10⁴ + 2 log(2dL))`. -/
theorem l4_log_radius_le {ρin ρ' B L : ℝ} {d h : ℕ} (hd : 0 < d) (hL : 1 ≤ L) (hρin : 0 < ρin)
    (hB : 0 < B) (hρ' : ρin * (omega d L / 2) ^ h / B ≤ ρ') :
    Real.log (ρin / ρ') ≤
      Real.log B + h * (Real.log (10 ^ 4) + 2 * Real.log (2 * (d : ℝ) * L)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL0 : 0 < L := by linarith
  have hW0 : (0 : ℝ) < 2 * (10 ^ 4 * (d : ℝ) * L ^ 2) := by positivity
  have hω : omega d L / 2 = (2 * (10 ^ 4 * (d : ℝ) * L ^ 2))⁻¹ := by
    unfold omega; rw [mul_inv]; ring
  rw [hω, inv_pow] at hρ'
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'
  have h1 : ρin / ρ' ≤ B * (2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ^ h := by
    rw [div_le_iff₀ hρ'0]
    have e : ρin = ρin * ((2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ^ h)⁻¹ / B *
        (B * (2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ^ h) := by field_simp
    calc ρin = ρin * ((2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ^ h)⁻¹ / B *
          (B * (2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ^ h) := e
      _ ≤ ρ' * (B * (2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ^ h) :=
          mul_le_mul_of_nonneg_right hρ' (by positivity)
      _ = B * (2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ^ h * ρ' := by ring
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul hB.ne' (by positivity), Real.log_pow] at h2
  have h3 : Real.log (2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ≤
      Real.log (10 ^ 4) + 2 * Real.log (2 * (d : ℝ) * L) := by
    have e : 2 * (10 ^ 4 * (d : ℝ) * L ^ 2) = 10 ^ 4 * (2 * (d : ℝ) * L) * L := by ring
    rw [e, Real.log_mul (by positivity) hL0.ne', Real.log_mul (by positivity) (by positivity)]
    have : Real.log L ≤ Real.log (2 * (d : ℝ) * L) := Real.log_le_log hL0 (by nlinarith)
    linarith
  have h4 : (h : ℝ) * Real.log (2 * (10 ^ 4 * (d : ℝ) * L ^ 2)) ≤
      h * (Real.log (10 ^ 4) + 2 * Real.log (2 * (d : ℝ) * L)) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  exact h2.trans (add_le_add_right h4 _)

/-- The radius bound of (10): with at most `K log L` host changes and `log B ≤ c₀ log L log(2dL)`,
`log(ρ_in/ρ') ≤ (c₀ + K(log 10⁴ + 2)) log L log(2dL)`. Needs `L ≥ e`. -/
theorem l4_log_radius_final {ρin ρ' B L Ks c₀ : ℝ} {d h : ℕ} (hd : 0 < d) (hL : Real.exp 1 ≤ L)
    (hρin : 0 < ρin) (hB : 0 < B) (hρ' : ρin * (omega d L / 2) ^ h / B ≤ ρ') (hKs : 0 ≤ Ks)
    (hh : (h : ℝ) ≤ Ks * Real.log L)
    (hlogB : Real.log B ≤ c₀ * (Real.log L * Real.log (2 * (d : ℝ) * L))) :
    Real.log (ρin / ρ') ≤
      (c₀ + Ks * (Real.log (10 ^ 4) + 2)) * (Real.log L * Real.log (2 * (d : ℝ) * L)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : 1 ≤ L := le_trans (by have := Real.add_one_le_exp 1; linarith) hL
  have hL0 : 0 < L := by linarith
  have hℓ : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hL
  have hΛ : Real.log L ≤ Real.log (2 * (d : ℝ) * L) := Real.log_le_log hL0 (by nlinarith)
  have hc1 : 0 ≤ Real.log (10 ^ 4) := Real.log_nonneg (by norm_num)
  have h0 := l4_log_radius_le hd hL1 hρin hB hρ'
  generalize Real.log (ρin / ρ') = lr at *
  generalize Real.log B = lB at *
  generalize Real.log (2 * (d : ℝ) * L) = Λ at *
  generalize Real.log L = ℓ at *
  generalize Real.log (10 ^ 4) = c1 at *
  have hΛ1 : 1 ≤ Λ := by linarith
  have h1 : (h : ℝ) * (c1 + 2 * Λ) ≤ Ks * ℓ * (c1 + 2 * Λ) :=
    mul_le_mul_of_nonneg_right hh (by linarith)
  have h2 : c1 + 2 * Λ ≤ (c1 + 2) * Λ := by
    nlinarith [mul_nonneg hc1 (by linarith : (0 : ℝ) ≤ Λ - 1)]
  have h3 : Ks * ℓ * (c1 + 2 * Λ) ≤ Ks * ℓ * ((c1 + 2) * Λ) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hKs (by linarith))
  have e : (c₀ + Ks * (c1 + 2)) * (ℓ * Λ) = c₀ * (ℓ * Λ) + Ks * ℓ * ((c1 + 2) * Λ) := by ring
  rw [e]
  linarith

/-- The constant `K₄'` of the radius bound of (10). `A` is the constant of the radius in the first exit,
`Ks` the constant of the scalar half, `C₁` the fixed parameter. -/
noncomputable def radConst (A Ks C₁ : ℝ) : ℝ :=
  |Real.log A + Real.log Ks + 2 * Real.log C₁| + 11 + Real.log 1000 + 1 +
    Ks * (Real.log (10 ^ 4) + 2)

theorem radConst_pos {A Ks C₁ : ℝ} (hKs : 0 ≤ Ks) : 0 < radConst A Ks C₁ := by
  have h1 : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log (10 ^ 4) := Real.log_nonneg (by norm_num)
  have h3 := abs_nonneg (Real.log A + Real.log Ks + 2 * Real.log C₁)
  have h4 : 0 ≤ Ks * (Real.log (10 ^ 4) + 2) := mul_nonneg hKs (by linarith)
  unfold radConst; linarith

/-- The radius bound of (10) at the first exit. -/
theorem radius_exit1 {A Ks C₁ L m a τ M ρin ρ' : ℝ} {d h : ℕ} (hd : 0 < d) (hLe : Real.exp 1 ≤ L)
    (hρin : 0 < ρin) (hA : 0 < A) (hKs : 0 < Ks) (hC₁ : 1 ≤ C₁) (hm0 : 0 < m) (hm : m ≤ L ^ 6)
    (ha1 : 1 ≤ a) (ha : a ≤ C₁ * L) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hM0 : 0 < M)
    (hM : M ≤ Ks * (m * a ^ (1 + τ) * L ^ τ)) (hh : (h : ℝ) ≤ Ks * Real.log L)
    (hρ' : ρin * (omega d L / 2) ^ h / (A * ((d : ℝ) ^ 2 * M)) ≤ ρ') :
    Real.log (ρin / ρ') ≤ radConst A Ks C₁ * (Real.log L * Real.log (2 * (d : ℝ) * L)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : 1 ≤ L := le_trans (by have := Real.add_one_le_exp 1; linarith) hLe
  have hL0 : 0 < L := by linarith
  have hℓ : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have hΛ : Real.log L ≤ Real.log (2 * (d : ℝ) * L) := Real.log_le_log hL0 (by nlinarith)
  have hlogd : Real.log (d : ℝ) ≤ Real.log (2 * (d : ℝ) * L) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlogM := l4_log_budget_le hKs hC₁ hL1 hm0 hm ha1 ha hτ0 hτ1 hM0 hM
  have hB : 0 < A * ((d : ℝ) ^ 2 * M) := by positivity
  have hlogB : Real.log (A * ((d : ℝ) ^ 2 * M)) =
      Real.log A + (2 * Real.log (d : ℝ) + Real.log M) := by
    rw [Real.log_mul hA.ne' (by positivity), Real.log_mul (by positivity) hM0.ne', Real.log_pow]
    norm_num
  have h1000 : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
  have habs := le_abs_self (Real.log A + Real.log Ks + 2 * Real.log C₁)
  have habs0 := abs_nonneg (Real.log A + Real.log Ks + 2 * Real.log C₁)
  have hfin := l4_log_radius_final (c₀ := |Real.log A + Real.log Ks + 2 * Real.log C₁| + 11) hd hLe hρin
    hB hρ' hKs.le hh (by
      rw [hlogB]
      generalize |Real.log A + Real.log Ks + 2 * Real.log C₁| = X at *
      generalize Real.log (2 * (d : ℝ) * L) = Λ at *
      generalize Real.log L = ℓ at *
      generalize Real.log (d : ℝ) = ld at *
      generalize Real.log M = lM at *
      have hp : 1 ≤ ℓ * Λ := by nlinarith
      have h_a : X ≤ X * (ℓ * Λ) := by nlinarith
      have h_b : Λ ≤ ℓ * Λ := by nlinarith
      have h_c : ℓ ≤ ℓ * Λ := by nlinarith
      have e : (X + 11) * (ℓ * Λ) = X * (ℓ * Λ) + 11 * (ℓ * Λ) := by ring
      rw [e]; linarith)
  unfold radConst
  generalize |Real.log A + Real.log Ks + 2 * Real.log C₁| = X at *
  generalize Real.log (ρin / ρ') = lr at *
  generalize Real.log (2 * (d : ℝ) * L) = Λ at *
  generalize Real.log L = ℓ at *
  generalize Real.log (10 ^ 4) = c1 at *
  generalize Real.log 1000 = l3 at *
  have hp : 0 ≤ ℓ * Λ := by nlinarith
  have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ l3 + 1) hp
  have e : (X + 11 + l3 + 1 + Ks * (c1 + 2)) * (ℓ * Λ)
      = (X + 11 + Ks * (c1 + 2)) * (ℓ * Λ) + (l3 + 1) * (ℓ * Λ) := by ring
  rw [e]; linarith

/-- The radius bound of (10) at the second exit. -/
theorem radius_exit2 {A Ks C₁ L ρin ρ' : ℝ} {d h : ℕ} (hd : 0 < d) (hLe : Real.exp 1 ≤ L)
    (hρin : 0 < ρin) (hKs : 0 ≤ Ks) (hh : (h : ℝ) ≤ Ks * Real.log L)
    (hρ' : ρin * (omega d L / 2) ^ h / (1000 * (d : ℝ)) ≤ ρ') :
    Real.log (ρin / ρ') ≤ radConst A Ks C₁ * (Real.log L * Real.log (2 * (d : ℝ) * L)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : 1 ≤ L := le_trans (by have := Real.add_one_le_exp 1; linarith) hLe
  have hL0 : 0 < L := by linarith
  have hℓ : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have hΛ : Real.log L ≤ Real.log (2 * (d : ℝ) * L) := Real.log_le_log hL0 (by nlinarith)
  have hlogd : Real.log (d : ℝ) ≤ Real.log (2 * (d : ℝ) * L) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hB : (0 : ℝ) < 1000 * (d : ℝ) := by positivity
  have hlogB : Real.log (1000 * (d : ℝ)) = Real.log 1000 + Real.log (d : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have h1000 : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
  have habs0 := abs_nonneg (Real.log A + Real.log Ks + 2 * Real.log C₁)
  have hfin := l4_log_radius_final (c₀ := Real.log 1000 + 1) hd hLe hρin hB hρ' hKs hh (by
      rw [hlogB]
      generalize Real.log (2 * (d : ℝ) * L) = Λ at *
      generalize Real.log L = ℓ at *
      generalize Real.log (d : ℝ) = ld at *
      generalize Real.log 1000 = l3 at *
      have hp : 1 ≤ ℓ * Λ := by nlinarith
      have h_a : l3 ≤ l3 * (ℓ * Λ) := by nlinarith
      have h_b : Λ ≤ ℓ * Λ := by nlinarith
      have e : (l3 + 1) * (ℓ * Λ) = l3 * (ℓ * Λ) + ℓ * Λ := by ring
      rw [e]; linarith)
  unfold radConst
  generalize |Real.log A + Real.log Ks + 2 * Real.log C₁| = X at *
  generalize Real.log (ρin / ρ') = lr at *
  generalize Real.log (2 * (d : ℝ) * L) = Λ at *
  generalize Real.log L = ℓ at *
  generalize Real.log (10 ^ 4) = c1 at *
  generalize Real.log 1000 = l3 at *
  have hp : 0 ≤ ℓ * Λ := by nlinarith
  have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ X + 11) hp
  have e : (X + 11 + l3 + 1 + Ks * (c1 + 2)) * (ℓ * Λ)
      = (l3 + 1 + Ks * (c1 + 2)) * (ℓ * Λ) + (X + 11) * (ℓ * Λ) := by ring
  rw [e]; linarith

end LeanProofs.E142.RepeatedSmoothing
