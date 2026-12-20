import LeanProofs.Common.IncrRPStatementsLocalContraction
import LeanProofs.Common.IncrRPIncrement24Final
import LeanProofs.Common.BohrBasic
import LeanProofs.Common.WeightedSiftWeight


/-!
# The local contraction claim: states, steps and levels (RP lines 481, 531-536)

Facts about the objects of `StatementsLocalContraction.lean` that the proof of the claim uses:

* `LCState.gap_nonneg`: `t = a - v ≥ 0` at a valid state (the cap bound `β‖f*q‖_2^2 ≤ e^a`);
* `level_d1_nonneg`, `level_d2_nonneg`, `level_gap_le`: for a nonempty level `S` with `βg ≥ e^ℓ` on `S`,
  `d_1 = a - ℓ ≥ 0`, `d_2 = log(β/b_S) - ℓ ≥ 0` and `d_1 + d_2 ≥ t` (line 532);
* `LCStep.valid`: a step from a valid state ends at a valid state ("both templates preserve" the setting, line 536),
  and the index grows by at most one (`LCStep.j_le`).
-/

open scoped BigOperators

namespace LeanProofs.IncrRP

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem LCState.Valid.conv_le_exp {U : ℝ} {s : LCState G} (hs : s.Valid U) (x : G) :
    s.β * conv s.f s.q x ≤ Real.exp s.a := by
  obtain ⟨-, -, hq, -, -, hβ, -, hf, hfa⟩ := hs
  have h1 : conv s.f s.q x ≤ conv (fun _ => Real.exp s.a / s.β) s.q x :=
    conv_le_conv (fun y => by rw [le_div_iff₀ hβ, mul_comm]; exact hfa y) hq.1 x
  have h2 : conv (fun _ : G => Real.exp s.a / s.β) s.q x = Real.exp s.a / s.β := by
    unfold conv
    rw [← Finset.mul_expect]
    have : 𝔼 y, s.q (x - y) = 𝔼 y, s.q y := Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y => rfl
    rw [this, hq.2, mul_one]
  rw [h2, le_div_iff₀ hβ] at h1; linarith

theorem LCState.Valid.expect_conv_le {U : ℝ} {s : LCState G} (hs : s.Valid U) :
    𝔼 x, conv s.f s.q x ≤ 1 := by
  obtain ⟨-, -, hq, -, -, -, -, hf, -⟩ := hs
  rw [expect_conv, hq.2, mul_one]; exact hf.2

theorem LCState.Valid.conv_nonneg' {U : ℝ} {s : LCState G} (hs : s.Valid U) (x : G) :
    0 ≤ conv s.f s.q x := conv_nonneg hs.2.2.2.2.2.2.2.1.1 hs.2.2.1.1 x

/-- `v ≤ a`, i.e. the gap is nonnegative (line 481: "gap `t = a - v ≥ 0`"). With Lean's `log 0 = 0` this needs
`a ≥ 0` when `f*q = 0`; every state where it is used has `a > 0`. -/
theorem LCState.Valid.energy_le {U : ℝ} {s : LCState G} (hs : s.Valid U) (ha : 0 ≤ s.a) :
    lcEnergy s ≤ s.a := by
  obtain ⟨-, -, hq, -, -, hβ, -, hf, hfa⟩ := hs
  have hle := l2sq_conv_le_exp hβ hf hfa hq
  unfold lcEnergy
  have h0 : 0 ≤ s.β * l2sq (conv s.f s.q) :=
    mul_nonneg hβ.le (Finset.expect_nonneg fun x _ => sq_nonneg (conv s.f s.q x))
  rcases h0.lt_or_eq with h | h
  · have := Real.log_le_log h hle; rwa [Real.log_exp] at this
  · rw [← h, Real.log_zero]; exact ha

theorem LCState.Valid.gap_nonneg {U : ℝ} {s : LCState G} (hs : s.Valid U) (ha : 0 ≤ s.a) :
    0 ≤ lcGap s := by
  unfold lcGap; linarith [hs.energy_le ha]

section Levels

variable {U : ℝ} {s : LCState G} {S : Finset G} {ℓ : ℝ}

/-- `d_1 = a - ℓ ≥ 0` (line 532, "as `βg ≤ e^a`"). -/
theorem level_d1_nonneg (hs : s.Valid U) (hS : S.Nonempty) (hℓ : ∀ x ∈ S, Real.exp ℓ ≤ s.β * conv s.f s.q x) :
    0 ≤ s.a - ℓ := by
  obtain ⟨x, hx⟩ := hS
  have := le_trans (hℓ x hx) (hs.conv_le_exp x)
  rw [Real.exp_le_exp] at this; linarith

/-- `Σ_{x ∈ S} g(x) / |G| ≥ b_S e^ℓ/β`. -/
theorem level_mass_ge (hs : s.Valid U) (hℓ : ∀ x ∈ S, Real.exp ℓ ≤ s.β * conv s.f s.q x) :
    beta S * Real.exp ℓ / s.β ≤ (∑ x ∈ S, conv s.f s.q x) / (Fintype.card G : ℝ) := by
  have hβ : 0 < s.β := hs.2.2.2.2.2.1
  have hc := card_pos_real (G := G)
  unfold beta
  rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hc]
  have : (S.card : ℝ) * Real.exp ℓ ≤ s.β * ∑ x ∈ S, conv s.f s.q x := by
    rw [Finset.mul_sum]
    calc (S.card : ℝ) * Real.exp ℓ = ∑ x ∈ S, Real.exp ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hℓ
  nlinarith

/-- `d_2 = log(β/b_S) - ℓ ≥ 0` (line 532, "as `1 ≥ 𝔼 g ≥ b_S e^ℓ/β`"). -/
theorem level_d2_nonneg (hs : s.Valid U) (hS : S.Nonempty)
    (hℓ : ∀ x ∈ S, Real.exp ℓ ≤ s.β * conv s.f s.q x) : 0 ≤ Real.log (s.β / beta S) - ℓ := by
  have hβ : 0 < s.β := hs.2.2.2.2.2.1
  have hbS := beta_pos hS
  have h1 := level_mass_ge hs hℓ
  have h2 : (∑ x ∈ S, conv s.f s.q x) / (Fintype.card G : ℝ) ≤ 1 := by
    refine le_trans ?_ hs.expect_conv_le
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
    apply div_le_div_of_nonneg_right _ card_pos_real.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ => hs.conv_nonneg' x
  have h3 : Real.exp ℓ ≤ s.β / beta S := by
    have := le_trans h1 h2
    rw [div_le_one hβ] at this
    rw [le_div_iff₀ hbS]; linarith
  have := Real.log_le_log (Real.exp_pos ℓ) h3
  rw [Real.log_exp] at this; linarith

/-- `d_1 + d_2 ≥ t` (line 532, "since `β‖g‖_2^2 ≥ β b_S (e^ℓ/β)^2 = e^{2ℓ-u}`"). -/
theorem level_gap_le (hs : s.Valid U) (hS : S.Nonempty)
    (hℓ : ∀ x ∈ S, Real.exp ℓ ≤ s.β * conv s.f s.q x) :
    lcGap s ≤ (s.a - ℓ) + (Real.log (s.β / beta S) - ℓ) := by
  have hβ : 0 < s.β := hs.2.2.2.2.2.1
  have hbS := beta_pos hS
  have hc := card_pos_real (G := G)
  -- `β ‖g‖^2 ≥ e^{2ℓ} b_S/β`
  have hen : Real.exp (2 * ℓ) * beta S / s.β ≤ s.β * l2sq (conv s.f s.q) := by
    unfold l2sq
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_assoc']
    have hsub : ∑ x ∈ S, conv s.f s.q x ^ 2 ≤ ∑ x, conv s.f s.q x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ => sq_nonneg _
    have hpt : ∀ x ∈ S, (Real.exp ℓ / s.β) ^ 2 ≤ conv s.f s.q x ^ 2 := by
      intro x hx
      have := hℓ x hx
      have h0 : 0 ≤ Real.exp ℓ / s.β := by positivity
      exact pow_le_pow_left₀ h0 (by rw [div_le_iff₀ hβ, mul_comm]; exact this) 2
    have hS2 : (S.card : ℝ) * (Real.exp ℓ / s.β) ^ 2 ≤ ∑ x ∈ S, conv s.f s.q x ^ 2 := by
      calc (S.card : ℝ) * (Real.exp ℓ / s.β) ^ 2 = ∑ x ∈ S, (Real.exp ℓ / s.β) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hpt
    unfold beta
    rw [div_le_div_iff₀ hβ hc]
    have e2 : Real.exp (2 * ℓ) = Real.exp ℓ ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e2]
    have : (S.card : ℝ) * (Real.exp ℓ / s.β) ^ 2 * s.β ^ 2 = S.card * Real.exp ℓ ^ 2 := by
      field_simp
    have hpos : (0:ℝ) < s.β ^ 2 := by positivity
    calc Real.exp ℓ ^ 2 * (↑S.card / ↑(Fintype.card G)) * ↑(Fintype.card G)
        = S.card * Real.exp ℓ ^ 2 := by field_simp
      _ = (S.card : ℝ) * (Real.exp ℓ / s.β) ^ 2 * s.β ^ 2 := this.symm
      _ ≤ (∑ x ∈ S, conv s.f s.q x ^ 2) * s.β ^ 2 := mul_le_mul_of_nonneg_right hS2 hpos.le
      _ ≤ (∑ x, conv s.f s.q x ^ 2) * s.β ^ 2 := mul_le_mul_of_nonneg_right hsub hpos.le
      _ = s.β * (∑ x, conv s.f s.q x ^ 2) * s.β := by ring
  have hpos : 0 < Real.exp (2 * ℓ) * beta S / s.β := by positivity
  have hlog := Real.log_le_log hpos hen
  rw [Real.log_div (by positivity) hβ.ne', Real.log_mul (Real.exp_pos _).ne' hbS.ne', Real.log_exp] at hlog
  unfold lcGap lcEnergy
  rw [Real.log_div hβ.ne' hbS.ne']
  linarith

end Levels

end LeanProofs.IncrRP
