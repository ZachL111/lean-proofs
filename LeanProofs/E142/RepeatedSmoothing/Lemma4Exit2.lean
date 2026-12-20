import LeanProofs.Common.BohrRegular
import LeanProofs.E142.RepeatedSmoothing.SiftWeight
import LeanProofs.E142.RepeatedSmoothing.Lemma4Exit1

/-!
# repeated-smoothing, Lemma 4: the second exit (node L4b)

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 400-408. "Choose `C ≺_{1/(500d)} V`.
On the support of `q`, the function `μ_{V_{1+1/(100d)}} * μ_C` has value `1/β_{V_{1+1/(100d)}}`, so `q` is
bounded above by `2e^m` times this convolution. Positivity and `L²` contraction therefore give
`β‖f*μ_C‖₂² ≥ e^{v-2m}/4`."

The analysis does not use the conditions `v ≥ a/2`, `m ≤ ηa/100` under which the exit is taken; they only
make the loss `2m + log 4` affordable (`l4_exit_energy`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `μ_S * μ_T (x) = 1/β_T` when `x - S ⊆ T`. -/
theorem l4_conv_mu_of_sub_mem {S T : Finset G} (hS : S.Nonempty) (x : G) (h : ∀ y ∈ S, x - y ∈ T) :
    conv (mu S) (mu T) x = (beta T)⁻¹ := by
  classical
  unfold conv
  have e : ∀ y, mu S y * mu T (x - y) = mu S y * (beta T)⁻¹ := by
    intro y
    by_cases hy : y ∈ S
    · rw [mu_apply T, if_pos (h y hy)]
    · rw [mu_apply S, if_neg hy, zero_mul, zero_mul]
  rw [Finset.expect_congr rfl (fun y _ => e y), ← Finset.expect_mul, expect_mu hS, one_mul]

/-- `q ≤ 2e^m μ_C * μ_{V_{1+1/(100d)}}` for `C = V_s`, `s ≤ 1/(500d)` (lines 402-404). -/
theorem l4_le_two_exp_mul_conv_mu {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hV : IsBohrPresentation Γ ρ)
    (hreg : IsRegular Γ ρ) {q : G → ℝ} {m L : ℝ} {ι : ℕ} (_hq : IsDensity q)
    (hcost : HasPointCost q Γ ρ L m ι) (hL : 1 ≤ L) (hι : (ι : ℝ) ≤ L) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / (500 * (Γ.card : ℝ))) (x : G) :
    q x ≤ 2 * Real.exp m *
      conv (mu (bohr Γ (s * ρ))) (mu (bohr Γ ((1 + 1 / (100 * (Γ.card : ℝ))) * ρ))) x := by
  have hd : 0 < Γ.card := hV.1.card_pos
  have hd' : (0 : ℝ) < Γ.card := by exact_mod_cast hd
  have hρ := hV.2.1
  by_cases hx : q x = 0
  · rw [hx]
    exact mul_nonneg (by positivity) (conv_nonneg (mu_nonneg _) (mu_nonneg _) x)
  have hC : (bohr Γ (s * ρ)).Nonempty := bohr_nonempty Γ (by positivity)
  have hmem : ∀ y ∈ bohr Γ (s * ρ), x - y ∈ bohr Γ ((1 + 1 / (100 * (Γ.card : ℝ))) * ρ) := by
    intro y hy
    refine bohr_mono Γ ?_ (sub_mem_bohr (hcost.1 x hx) hy)
    have h1 := l4_idx_mul_omega_le hd hL hι
    have h2 : 1 / (10 ^ 4 * (Γ.card : ℝ)) + 1 / (500 * (Γ.card : ℝ)) ≤ 1 / (100 * (Γ.card : ℝ)) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hd' hd']
    have h3 : (1 + (ι : ℝ) * omega Γ.card L) * ρ + s * ρ
        = (1 + ((ι : ℝ) * omega Γ.card L + s)) * ρ := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) hρ.le
  rw [l4_conv_mu_of_sub_mem hC x hmem]
  have hcardV : (0 : ℝ) < (bohr Γ ρ).card := by
    exact_mod_cast (bohr_nonempty Γ hρ.le).card_pos
  have hM : (0 : ℝ) < Fintype.card G := card_pos_real
  have h2 := card_bohr_dilate_le_two (u := 1 / (100 * (Γ.card : ℝ))) hρ.le hreg (by positivity) le_rfl
  have hcardV' : (0 : ℝ) < (bohr Γ ((1 + 1 / (100 * (Γ.card : ℝ))) * ρ)).card := by
    exact_mod_cast (bohr_nonempty Γ (by positivity)).card_pos
  have h1 : q x ≤ Real.exp m / ((bohr Γ ρ).card : ℝ) * Fintype.card G := by
    have := hcost.2 x
    rwa [div_le_iff₀ hM] at this
  refine h1.trans ?_
  unfold beta
  rw [inv_div, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hcardV hcardV']
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos m).le hM.le)
  nlinarith

/-- **The second exit** (lines 400-408): a regular dilate `C = V_s` with `1/(1000d) ≤ s ≤ 1/(500d)`
(that is, `C ≺_{1/(500d)} V`) satisfies `β‖f*q‖₂² ≤ 4e^{2m} β‖f*μ_C‖₂²`. No rank is added. -/
theorem exit2 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ)
    {q : G → ℝ} {m L : ℝ} {ι : ℕ} (hq : IsDensity q) (hcost : HasPointCost q Γ ρ L m ι) (hL : 1 ≤ L)
    (hι : (ι : ℝ) ≤ L) {β : ℝ} {f : G → ℝ} (hβ : 0 ≤ β) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : ℝ, 1 / (1000 * (Γ.card : ℝ)) ≤ s ∧ s ≤ 1 / (500 * (Γ.card : ℝ)) ∧ IsRegular Γ (s * ρ) ∧
      IsBohrPresentation Γ (s * ρ) ∧
      β * l2sq (conv f q) ≤ 4 * Real.exp (2 * m) * (β * l2sq (conv f (mu (bohr Γ (s * ρ))))) := by
  have hd : 0 < Γ.card := hV.1.card_pos
  have hd' : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hd
  have hρ := hV.2.1
  obtain ⟨s, hs1, hs2, hsreg⟩ := exists_isRegular_dilate (Γ := Γ) hρ
    (by positivity : (0 : ℝ) < 1 / (500 * (Γ.card : ℝ)))
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have hs1' : s ≤ 1 := by
    refine hs2.trans ?_
    rw [div_le_one (by positivity)]; linarith
  refine ⟨s, ?_, hs2, hsreg, ⟨hV.1, by positivity, ?_⟩, ?_⟩
  · refine le_trans (le_of_eq ?_) hs1
    field_simp; norm_num
  · nlinarith [hV.2.2]
  · have h1 := l4_l2sq_conv_le_of_le_right (c := 2 * Real.exp m) hf hq.1
      (l4_le_two_exp_mul_conv_mu hV hreg hq hcost hL hι hs0.le hs2)
    have h2 : conv f (conv (mu (bohr Γ (s * ρ))) (mu (bohr Γ ((1 + 1 / (100 * (Γ.card : ℝ))) * ρ))))
        = conv (conv f (mu (bohr Γ (s * ρ)))) (mu (bohr Γ ((1 + 1 / (100 * (Γ.card : ℝ))) * ρ))) :=
      funext fun x => (conv_assoc _ _ _ x).symm
    have h3 := l4_l2sq_conv_le (conv f (mu (bohr Γ (s * ρ))))
      (isDensity_mu (bohr_nonempty Γ (by positivity : 0 ≤ (1 + 1 / (100 * (Γ.card : ℝ))) * ρ)))
    rw [h2] at h1
    have h4 : (2 * Real.exp m) ^ 2 = 4 * Real.exp (2 * m) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    rw [h4] at h1
    have h5 := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hβ
    linarith

end LeanProofs.E142.RepeatedSmoothing
