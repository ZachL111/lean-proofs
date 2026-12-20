import LeanProofs.Common.BohrBasic

/-!
# Shift continuity of regular Bohr sets: equation (3) of `repeated-smoothing`

RS lines 190-194, RP Lemma 2.1(c) (`lem:sec2-bohr-prelim`, lines 329-350):
`expect_abs_mu_shift_sub_le`: for regular `V = V(Γ, ρ)`, `z ∈ V_u`, `0 < u ≤ 1/(100 d)`,
`‖μ_V(· + z) - μ_V‖_1 = 𝔼_x |μ_V(x + z) - μ_V(x)| ≤ 200 d u`.
The proof is the paper's: both `V` and `V - z` lie in `V_{1+u}`, so the symmetric difference has at most
`2(|V_{1+u}| - |V|)` points, and regularity bounds `|V_{1+u}|/|V| - 1` by `100 d u`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### Shift continuity, eq. (3) -/

/-- Eq. (3) of RS and RP Lemma 2.1(c): if `V = V(Γ, ρ)` is regular and `z ∈ V_u` with
`0 < u ≤ 1/(100 d)`, then `‖μ_V(· + z) - μ_V‖_1 ≤ 200 d u`, where `‖f‖_1 = 𝔼 |f|`. Here only `ρ ≥ 0` is
assumed (the paper: `0 < ρ ≤ 1`, `d ≥ 1`; `d ≥ 1` is forced by `0 < u ≤ 1/(100 d)` with Lean's `1/0 = 0`). -/
theorem expect_abs_mu_shift_sub_le {Γ : Finset (AddChar G ℂ)} {ρ u : ℝ} (hρ : 0 ≤ ρ)
    (hreg : IsRegular Γ ρ) (hu : 0 < u) (hud : u ≤ 1 / (100 * (Γ.card : ℝ)))
    {z : G} (hz : z ∈ bohr Γ (u * ρ)) :
    𝔼 x, |mu (bohr Γ ρ) (x + z) - mu (bohr Γ ρ) x| ≤ 200 * (Γ.card : ℝ) * u := by
  classical
  set V := bohr Γ ρ with hV
  set W := bohr Γ ((1 + u) * ρ) with hW
  have hVne : V.Nonempty := bohr_nonempty Γ hρ
  have hβ : 0 < beta V := beta_pos hVne
  have hVW : ∀ x ∈ V, x ∈ W := fun x hx => bohr_mono Γ (by nlinarith) hx
  have hVzW : ∀ x, x + z ∈ V → x ∈ W := by
    intro x hx
    have h := sub_mem_bohr hx hz
    rw [add_sub_cancel_right] at h
    rw [hW]
    convert h using 2; ring
  set g : G → ℝ := fun x => if x ∈ W then (beta V)⁻¹ else 0 with hg
  have hpt : ∀ x, |mu V (x + z) - mu V x| ≤ 2 * g x - mu V (x + z) - mu V x := by
    intro x
    have hb : 0 ≤ (beta V)⁻¹ := inv_nonneg.2 hβ.le
    simp only [mu_apply, hg]
    by_cases h1 : x + z ∈ V <;> by_cases h2 : x ∈ V
    · simp [h1, h2, hVW x h2]; linarith
    · simp [h1, h2, hVzW x h1, abs_of_nonneg hb]; linarith
    · simp [h1, h2, hVW x h2, abs_of_nonneg hb]; linarith
    · simp only [h1, h2, if_false, sub_zero, abs_zero]
      split_ifs <;> linarith
  have hEshift : 𝔼 x, mu V (x + z) = 1 := by
    rw [← expect_mu hVne]
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun x => rfl
  have hEg : 𝔼 x, g x = (W.card : ℝ) / (V.card : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    have h1 : ∑ x, g x = (W.card : ℝ) * (beta V)⁻¹ := by
      simp only [hg]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    unfold beta
    have hc : (V.card : ℝ) ≠ 0 := by exact_mod_cast hVne.card_pos.ne'
    have hM : (Fintype.card G : ℝ) ≠ 0 := card_pos_real.ne'
    field_simp
  have hsum : 𝔼 x, |mu V (x + z) - mu V x| ≤ 2 * ((W.card : ℝ) / (V.card : ℝ)) - 1 - 1 := by
    calc 𝔼 x, |mu V (x + z) - mu V x| ≤ 𝔼 x, (2 * g x - mu V (x + z) - mu V x) :=
          Finset.expect_le_expect fun x _ => hpt x
      _ = 2 * 𝔼 x, g x - 𝔼 x, mu V (x + z) - 𝔼 x, mu V x := by
          rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Finset.mul_expect]
      _ = _ := by rw [hEg, hEshift, expect_mu hVne]
  have hr := hreg u (by rw [abs_of_pos hu]; exact hud)
  rw [abs_of_pos hu] at hr
  have := (abs_le.1 hr).2
  linarith

/-- Eq. (3) for a Bohr presentation, as stated in RP Lemma 2.1(c). -/
theorem IsBohrPresentation.expect_abs_mu_shift_sub_le {Γ : Finset (AddChar G ℂ)} {ρ u : ℝ}
    (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) (hu : 0 < u)
    (hud : u ≤ 1 / (100 * (Γ.card : ℝ))) {z : G} (hz : z ∈ bohr Γ (u * ρ)) :
    𝔼 x, |mu (bohr Γ ρ) (x + z) - mu (bohr Γ ρ) x| ≤ 200 * (Γ.card : ℝ) * u :=
  LeanProofs.FinAnalysis.expect_abs_mu_shift_sub_le hV.2.1.le hreg hu hud hz

omit [AddCommGroup G] in
/-- `‖f‖_1 = 𝔼 |f|` for the paper's normalised norm `lpNorm`. -/
theorem lpNorm_one_eq (f : G → ℝ) : lpNorm 1 f = 𝔼 x, |f x| := by
  unfold lpNorm
  simp only [Real.rpow_one, inv_one]

/-- Eq. (3) with the norm written as `lpNorm 1`. -/
theorem lpNorm_one_mu_shift_sub_le {Γ : Finset (AddChar G ℂ)} {ρ u : ℝ} (hρ : 0 ≤ ρ)
    (hreg : IsRegular Γ ρ) (hu : 0 < u) (hud : u ≤ 1 / (100 * (Γ.card : ℝ)))
    {z : G} (hz : z ∈ bohr Γ (u * ρ)) :
    lpNorm 1 (fun x => mu (bohr Γ ρ) (x + z) - mu (bohr Γ ρ) x) ≤ 200 * (Γ.card : ℝ) * u := by
  rw [lpNorm_one_eq]
  exact expect_abs_mu_shift_sub_le hρ hreg hu hud hz

/-- Regularity in multiplicative form: for `|u| ≤ 1/(100 d)`,
`(1 - 100 d |u|) |V| ≤ |V_{1+u}| ≤ (1 + 100 d |u|) |V|`. -/
theorem card_bohr_one_add_mem_Icc {Γ : Finset (AddChar G ℂ)} {ρ u : ℝ} (hρ : 0 ≤ ρ)
    (hreg : IsRegular Γ ρ) (hu : |u| ≤ 1 / (100 * (Γ.card : ℝ))) :
    (1 - 100 * (Γ.card : ℝ) * |u|) * (bohr Γ ρ).card ≤ (bohr Γ ((1 + u) * ρ)).card ∧
      ((bohr Γ ((1 + u) * ρ)).card : ℝ) ≤ (1 + 100 * (Γ.card : ℝ) * |u|) * (bohr Γ ρ).card := by
  have hV : (0 : ℝ) < (bohr Γ ρ).card := by exact_mod_cast (bohr_nonempty Γ hρ).card_pos
  have h := abs_le.1 (hreg u hu)
  rw [div_sub_one hV.ne', le_div_iff₀ hV, div_le_iff₀ hV] at h
  constructor <;> nlinarith [h.1, h.2]

/-- `|V_{1+u}| ≤ 2 |V|` for regular `V` and `0 ≤ u ≤ 1/(100 d)` (used in RS line 212 and for
`|V_+| ≤ 2|V|`, RS line 261). -/
theorem card_bohr_one_add_le_two {Γ : Finset (AddChar G ℂ)} {ρ u : ℝ} (hρ : 0 ≤ ρ)
    (hreg : IsRegular Γ ρ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / (100 * (Γ.card : ℝ))) :
    ((bohr Γ ((1 + u) * ρ)).card : ℝ) ≤ 2 * (bohr Γ ρ).card := by
  have hu' : |u| ≤ 1 / (100 * (Γ.card : ℝ)) := by rwa [abs_of_nonneg hu0]
  have h := (card_bohr_one_add_mem_Icc hρ hreg hu').2
  have hV : (0 : ℝ) ≤ (bohr Γ ρ).card := Nat.cast_nonneg _
  have h1 : 100 * (Γ.card : ℝ) * |u| ≤ 1 := by
    rcases Nat.eq_zero_or_pos Γ.card with hd | hd
    · rw [hd]; simp
    · have hdR : (0 : ℝ) < Γ.card := by exact_mod_cast hd
      rw [le_div_iff₀ (by positivity)] at hu'
      linarith
  nlinarith

end LeanProofs.FinAnalysis
