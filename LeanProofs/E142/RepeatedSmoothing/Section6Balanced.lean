import LeanProofs.E142.RepeatedSmoothing.Section6Basic
import LeanProofs.E142.RepeatedSmoothing.SiftBasic

/-!
# repeated-smoothing, Section 6, node T1c: the balanced function and eq. (27) (lines 900-909)

"Put `B_end^+ = (B_end)_{1+c_loc/d}`, `F_P = μ_P - μ_{B_end^+}`, `D = β(μ_P∘μ_P)`, `κ_vol = β/β_{B_end^+} ≥ 1-σ`.
For `x ∈ (B_end)_{c_loc/d}` both cross terms in the convolution and the correlation of `F_P` are
`1/β_{B_end^+}` before subtraction. The self-convolution of `μ_{B_end^+}` lies between `β/β_{B_end^+}^2` and
`1/β_{B_end^+}` there by containment of `B_end ± x` in `B_end^+`. Thus
`βF_P*F_P ≤ βμ_P*μ_P - κ_vol`, `D + (1-κ_vol)^2 ≤ 1 + βF_P∘F_P ≤ D + 1 - κ_vol`."
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem conv_sub_sub (f g : G → ℝ) (x : G) :
    conv (fun y => f y - g y) (fun y => f y - g y) x =
      conv f f x - conv f g x - conv g f x + conv g g x := by
  unfold conv
  rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun y _ => ?_
  ring

theorem corr_sub_sub (f g : G → ℝ) (x : G) :
    corr (fun y => f y - g y) (fun y => f y - g y) x =
      corr f f x - corr f g x - corr g f x + corr g g x := by
  unfold corr
  rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun y _ => ?_
  ring

/-- `μ_S * μ_T (x) = 1/β_T` when `x - y ∈ T` for all `y ∈ S`. -/
theorem conv_mu_of_sub_mem {S T : Finset G} (hS : S.Nonempty) (x : G) (hx : ∀ y ∈ S, x - y ∈ T) :
    conv (mu S) (mu T) x = (beta T)⁻¹ := by
  classical
  unfold conv
  have : ∀ y, mu S y * mu T (x - y) = mu S y * (beta T)⁻¹ := by
    intro y
    by_cases hy : y ∈ S
    · rw [mu_apply T, if_pos (hx y hy)]
    · rw [mu_apply S, if_neg hy, zero_mul, zero_mul]
  simp_rw [this]
  rw [← Finset.expect_mul, expect_mu hS, one_mul]

theorem conv_le_inv_beta (f : G → ℝ) (hf : IsDensity f) (T : Finset G) (x : G) :
    conv f (mu T) x ≤ (beta T)⁻¹ := by
  unfold conv
  calc 𝔼 y, f y * mu T (x - y) ≤ 𝔼 y, f y * (beta T)⁻¹ :=
        Finset.expect_le_expect fun y _ => mul_le_mul_of_nonneg_left (mu_le T _) (hf.1 y)
    _ = (beta T)⁻¹ := by rw [← Finset.expect_mul, hf.2, one_mul]

theorem corr_le_inv_beta (f : G → ℝ) (hf : IsDensity f) (T : Finset G) (x : G) :
    corr f (mu T) x ≤ (beta T)⁻¹ := by
  unfold corr
  calc 𝔼 y, f y * mu T (y + x) ≤ 𝔼 y, f y * (beta T)⁻¹ :=
        Finset.expect_le_expect fun y _ => mul_le_mul_of_nonneg_left (mu_le T _) (hf.1 y)
    _ = (beta T)⁻¹ := by rw [← Finset.expect_mul, hf.2, one_mul]

/-- Lower bound of the self-terms: `μ_T' * μ_T'(x) ≥ β_T/β_{T'}^2` when `T ⊆ T'` and `x - T ⊆ T'`. -/
theorem conv_mu_self_ge {T Tp : Finset G} (hTT : T ⊆ Tp) (x : G) (hx : ∀ y ∈ T, x - y ∈ Tp) :
    beta T / beta Tp ^ 2 ≤ conv (mu Tp) (mu Tp) x := by
  classical
  unfold conv
  have h1 : ∀ y, (beta Tp)⁻¹ ^ 2 * (if y ∈ T then (1:ℝ) else 0) ≤ mu Tp y * mu Tp (x - y) := by
    intro y
    by_cases hy : y ∈ T
    · rw [mu_apply Tp, mu_apply Tp, if_pos (hTT hy), if_pos (hx y hy), if_pos hy]; ring_nf; rfl
    · rw [if_neg hy, mul_zero]; exact mul_nonneg (mu_nonneg _ _) (mu_nonneg _ _)
  calc beta T / beta Tp ^ 2 = 𝔼 y, (beta Tp)⁻¹ ^ 2 * (if y ∈ T then (1:ℝ) else 0) := by
        rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
        have e : (univ.filter fun y => y ∈ T) = T := by ext; simp
        rw [e]; unfold beta; field_simp
    _ ≤ _ := Finset.expect_le_expect fun y _ => h1 y

theorem corr_mu_self_ge {T Tp : Finset G} (hTT : T ⊆ Tp) (x : G) (hx : ∀ y ∈ T, y + x ∈ Tp) :
    beta T / beta Tp ^ 2 ≤ corr (mu Tp) (mu Tp) x := by
  classical
  unfold corr
  have h1 : ∀ y, (beta Tp)⁻¹ ^ 2 * (if y ∈ T then (1:ℝ) else 0) ≤ mu Tp y * mu Tp (y + x) := by
    intro y
    by_cases hy : y ∈ T
    · rw [mu_apply Tp, mu_apply Tp, if_pos (hTT hy), if_pos (hx y hy), if_pos hy]; ring_nf; rfl
    · rw [if_neg hy, mul_zero]; exact mul_nonneg (mu_nonneg _ _) (mu_nonneg _ _)
  calc beta T / beta Tp ^ 2 = 𝔼 y, (beta Tp)⁻¹ ^ 2 * (if y ∈ T then (1:ℝ) else 0) := by
        rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
        have e : (univ.filter fun y => y ∈ T) = T := by ext; simp
        rw [e]; unfold beta; field_simp
    _ ≤ _ := Finset.expect_le_expect fun y _ => h1 y

/-- **Node T1c, eq. (27)**, in the form with the set-theoretic hypotheses the paper uses ("containment of
`B_end ± x` in `B_end^+`"): `P ⊆ T` nonempty, `T ⊆ T⁺`, and `y ± x ∈ T⁺`, `x - y ∈ T⁺` for all `y ∈ T`.
With `β = β_T`, `κ = β_T/β_{T⁺}`, `F = μ_P - μ_{T⁺}`, `D = β(μ_P∘μ_P)`. -/
theorem eq27_of_mem {P T Tp : Finset G} (hPne : P.Nonempty) (hPT : P ⊆ T) (hTT : T ⊆ Tp) (x : G)
    (h1 : ∀ y ∈ T, y + x ∈ Tp) (h2 : ∀ y ∈ T, y - x ∈ Tp) (h3 : ∀ y ∈ T, x - y ∈ Tp) :
    beta T * conv (fun y => mu P y - mu Tp y) (fun y => mu P y - mu Tp y) x ≤
        beta T * conv (mu P) (mu P) x - beta T / beta Tp ∧
      beta T * corr (mu P) (mu P) x + (1 - beta T / beta Tp) ^ 2 ≤
        1 + beta T * corr (fun y => mu P y - mu Tp y) (fun y => mu P y - mu Tp y) x ∧
      1 + beta T * corr (fun y => mu P y - mu Tp y) (fun y => mu P y - mu Tp y) x ≤
        beta T * corr (mu P) (mu P) x + 1 - beta T / beta Tp := by
  have hTne : T.Nonempty := hPne.mono hPT
  have hTpne : Tp.Nonempty := hTne.mono hTT
  have hb : 0 < beta Tp := beta_pos hTpne
  have hbT : 0 < beta T := beta_pos hTne
  have hdP := isDensity_mu hPne
  have hdTp := isDensity_mu hTpne
  -- the four cross terms
  have c1 : conv (mu P) (mu Tp) x = (beta Tp)⁻¹ := conv_mu_of_sub_mem hPne x fun y hy => h3 y (hPT hy)
  have c2 : conv (mu Tp) (mu P) x = (beta Tp)⁻¹ := by rw [conv_comm]; exact c1
  have k1 : corr (mu P) (mu Tp) x = (beta Tp)⁻¹ :=
    corr_mu_of_add_mem hPne x fun y hy => h1 y (hPT hy)
  have k2 : corr (mu Tp) (mu P) x = (beta Tp)⁻¹ := by
    have e : corr (mu Tp) (mu P) x = corr (mu P) (mu Tp) (-x) := by
      unfold corr
      exact Fintype.expect_equiv (Equiv.addRight x) _ _ fun y => by
        simp only [Equiv.coe_addRight]; rw [mul_comm]; congr 2; abel
    rw [e]
    exact corr_mu_of_add_mem hPne (-x) fun y hy => by rw [← sub_eq_add_neg]; exact h2 y (hPT hy)
  -- the self terms
  have s1 : conv (mu Tp) (mu Tp) x ≤ (beta Tp)⁻¹ := conv_le_inv_beta _ hdTp Tp x
  have k3 : corr (mu Tp) (mu Tp) x ≤ (beta Tp)⁻¹ := corr_le_inv_beta _ hdTp Tp x
  have k4 : beta T / beta Tp ^ 2 ≤ corr (mu Tp) (mu Tp) x := corr_mu_self_ge hTT x h1
  rw [conv_sub_sub, corr_sub_sub, c1, c2, k1, k2]
  have e1 : beta T / beta Tp = beta T * (beta Tp)⁻¹ := div_eq_mul_inv _ _
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left s1 hbT.le
    rw [e1]; nlinarith
  · have := mul_le_mul_of_nonneg_left k4 hbT.le
    have e2 : beta T * (beta T / beta Tp ^ 2) = (beta T / beta Tp) ^ 2 := by field_simp
    rw [e2] at this
    rw [e1] at this ⊢
    nlinarith
  · have := mul_le_mul_of_nonneg_left k3 hbT.le
    rw [e1]; nlinarith

/-- `κ_vol = β/β_{B_end^+} ≥ 1 - σ` (line 902): regularity of `B_end = V(Γ, ρ)` with `u = c_loc/d`. -/
theorem kappa_ge {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hΓ : Γ.Nonempty) (hρ : 0 < ρ) (hreg : IsRegular Γ ρ) :
    1 - sig ≤ beta (bohr Γ ρ) / beta (bohr Γ ((1 + cloc / Γ.card) * ρ)) := by
  have hd0 : (0 : ℝ) < Γ.card := by exact_mod_cast hΓ.card_pos
  have hu : |cloc / (Γ.card : ℝ)| ≤ 1 / (100 * (Γ.card : ℝ)) := by
    rw [abs_of_pos (div_pos cloc_pos hd0), div_le_div_iff₀ hd0 (by positivity)]
    have := cloc_le; nlinarith
  have h := (card_bohr_one_add_mem_Icc hρ.le hreg hu).2
  rw [abs_of_pos (div_pos cloc_pos hd0)] at h
  have e : 100 * (Γ.card : ℝ) * (cloc / Γ.card) = sig := by rw [sig_eq]; field_simp
  rw [e] at h
  have hc : (0 : ℝ) < (bohr Γ ρ).card := by exact_mod_cast card_bohr_pos' Γ hρ.le
  have hcp : (0 : ℝ) < (bohr Γ ((1 + cloc / Γ.card) * ρ)).card := by
    exact_mod_cast card_bohr_pos' Γ (mul_nonneg (add_pos one_pos (div_pos cloc_pos hd0)).le hρ.le)
  unfold beta
  rw [div_div_div_cancel_right₀ card_pos_real.ne', le_div_iff₀ hcp]
  have hs := sig_pos
  have h1 : 0 ≤ 1 - sig := by have := sig_le; linarith
  have h2 := mul_le_mul_of_nonneg_left h h1
  have h3 : (1 - sig) * ((1 + sig) * ((bohr Γ ρ).card : ℝ)) ≤ (bohr Γ ρ).card := by
    nlinarith [sq_nonneg sig]
  linarith

/-- **Node T1c, eq. (27)**, for the Bohr sets of the paper: `B_end = V(Γ, ρ)`,
`B_end^+ = V(Γ, (1+c_loc/d)ρ)`, at every `x ∈ (B_end)_{c_loc/d}`. -/
theorem eq27 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hΓ : Γ.Nonempty) (hρ : 0 < ρ) {P : Finset G}
    (hPne : P.Nonempty) (hP : P ⊆ bohr Γ ρ) {x : G} (hx : x ∈ bohr Γ (cloc / Γ.card * ρ)) :
    let Tp := bohr Γ ((1 + cloc / Γ.card) * ρ)
    let F := fun y => mu P y - mu Tp y
    beta (bohr Γ ρ) * conv F F x ≤ beta (bohr Γ ρ) * conv (mu P) (mu P) x - beta (bohr Γ ρ) / beta Tp ∧
      beta (bohr Γ ρ) * corr (mu P) (mu P) x + (1 - beta (bohr Γ ρ) / beta Tp) ^ 2 ≤
        1 + beta (bohr Γ ρ) * corr F F x ∧
      1 + beta (bohr Γ ρ) * corr F F x ≤
        beta (bohr Γ ρ) * corr (mu P) (mu P) x + 1 - beta (bohr Γ ρ) / beta Tp := by
  have hd0 : (0 : ℝ) < Γ.card := by exact_mod_cast hΓ.card_pos
  have hc : 0 ≤ cloc / (Γ.card : ℝ) := (div_pos cloc_pos hd0).le
  have e : (1 + cloc / Γ.card) * ρ = ρ + cloc / Γ.card * ρ := by ring
  refine eq27_of_mem hPne hP (bohr_mono Γ (by nlinarith)) x ?_ ?_ ?_
  · intro y hy; rw [e]; exact add_mem_bohr hy hx
  · intro y hy; rw [e]; exact sub_mem_bohr hy hx
  · intro y hy; rw [e, add_comm]; exact sub_mem_bohr hx hy

end LeanProofs.E142.RepeatedSmoothing
