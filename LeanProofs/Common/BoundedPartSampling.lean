import LeanProofs.Common.SamplingMoment
import LeanProofs.Common.LpNormLemmas
import LeanProofs.Common.ConvAssoc

/-!
# Bounded part of the second moment, steps L5a and L5b

`repeated-smoothing` Lemma 5 (RS lines 581-611) and `replica-permutation` / `coupled-skipping` Lemma 2.5
(RP lines 677-683): the truncation `φ = min(βg/T, 1)`, `Φ(z) = 𝔼_x g(x) φ(x+z) = (g ∘ φ)(z)`, the four
elementary bounds (L5a), and the sampling bound (L5b)
`E_y ‖P_y - P‖_{2n}^{2n} ≤ 4 (2en/ℓ)^n 𝔼 φ` for `ℓ` independent draws from a density `q`, where
`P_y(x) = ℓ⁻¹ ∑ φ(x + y_i)` and `P(x) = 𝔼_y q(y) φ(x+y)`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The truncation `φ = min(βg/T, 1)` (RS line 581, RP line 677). -/
noncomputable def capFn (β T : ℝ) (g : G → ℝ) (x : G) : ℝ := min (β * g x / T) 1

/-- `P(x) = 𝔼_y q(y) φ(x + y)`, the expectation of `φ(x + y)` for `y` drawn from the density `q`. -/
noncomputable def sampleMean (q φ : G → ℝ) (x : G) : ℝ := 𝔼 y, q y * φ (x + y)

/-- `P_y(x) = ℓ⁻¹ ∑_i φ(x + y_i)` for a tuple `y` of `ℓ` draws. -/
noncomputable def sampleAvg {ℓ : ℕ} (φ : G → ℝ) (y : Fin ℓ → G) (x : G) : ℝ :=
  (ℓ : ℝ)⁻¹ * ∑ i, φ (x + y i)

/-- The probability of the tuple `y` under `ℓ` independent draws from the law of the density `q`
(point probabilities `q(x)/M`). -/
noncomputable def drawProb {ℓ : ℕ} (q : G → ℝ) (y : Fin ℓ → G) : ℝ :=
  ∏ i, q (y i) / (Fintype.card G : ℝ)

theorem capFn_nonneg {β T : ℝ} {g : G → ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ capFn β T g x :=
  le_min (div_nonneg (mul_nonneg hβ (hg x)) hT.le) zero_le_one

theorem capFn_le_one (β T : ℝ) (g : G → ℝ) (x : G) : capFn β T g x ≤ 1 := min_le_right _ _

theorem capFn_le (β T : ℝ) (g : G → ℝ) (x : G) : capFn β T g x ≤ β * g x / T := min_le_left _ _

theorem drawProb_nonneg {ℓ : ℕ} {q : G → ℝ} (hq : ∀ x, 0 ≤ q x) (y : Fin ℓ → G) : 0 ≤ drawProb q y :=
  Finset.prod_nonneg (fun i _ => div_nonneg (hq _) card_pos_real.le)

theorem sum_div_card_of_isDensity {q : G → ℝ} (hq : IsDensity q) :
    ∑ x, q x / (Fintype.card G : ℝ) = 1 := by
  rw [← expect_eq_sum_div_card', hq.2]

theorem sum_drawProb {ℓ : ℕ} {q : G → ℝ} (hq : IsDensity q) : ∑ y : Fin ℓ → G, drawProb q y = 1 :=
  sum_prod_weight (sum_div_card_of_isDensity hq)

/-! ### L5a: the four elementary bounds (RS lines 581-584, RP lines 677-680) -/

/-- L5a. For `g ≥ 0` with `𝔼 g ≤ 1` (in the papers `g = f * q` with `f` a (sub)density), `Q = β‖g‖_2^2`,
`T > 0` and `𝔼 g (βg) 1_{βg ≥ T} < η₀ Q`: `(1-η₀)Q < T` (so `Q ≤ T/(1-η₀)`), `Φ(0) > (1-η₀)Q/T`,
`𝔼 φ ≤ β/T` and `‖φ‖_2^2 ≤ βQ/T^2`. -/
theorem l5a_bounds {g : G → ℝ} {β T η₀ : ℝ} (hβ : 0 < β) (hT : 0 < T) (hg : ∀ x, 0 ≤ g x)
    (hg1 : 𝔼 x, g x ≤ 1)
    (htail : 𝔼 x, g x * (β * g x) * (if T ≤ β * g x then (1 : ℝ) else 0) < η₀ * (β * l2sq g)) :
    (1 - η₀) * (β * l2sq g) < T ∧
    (1 - η₀) * (β * l2sq g) / T < corr g (capFn β T g) 0 ∧
    𝔼 x, capFn β T g x ≤ β / T ∧
    l2sq (capFn β T g) ≤ β * (β * l2sq g) / T ^ 2 := by
  set I : G → ℝ := fun x => if T ≤ β * g x then (1 : ℝ) else 0 with hI
  have hQ : β * l2sq g = 𝔼 x, g x * (β * g x) := by
    unfold l2sq; rw [Finset.mul_expect]
    exact Finset.expect_congr rfl (fun x _ => by ring)
  have hφ0 := capFn_nonneg hβ.le hT hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpt : ∀ x, g x * (β * g x) ≤ g x * (β * g x) * I x + T * g x := by
      intro x
      simp only [hI]
      split_ifs with h
      · nlinarith [hg x, hT]
      · push_neg at h; nlinarith [hg x]
    have h1 : 𝔼 x, g x * (β * g x) ≤ 𝔼 x, g x * (β * g x) * I x + T * 𝔼 x, g x := by
      rw [Finset.mul_expect, ← Finset.expect_add_distrib]
      exact Finset.expect_le_expect (fun x _ => hpt x)
    rw [← hQ] at h1
    nlinarith
  · have hpt : ∀ x, (g x * (β * g x) - g x * (β * g x) * I x) / T ≤ g x * capFn β T g x := by
      intro x
      simp only [hI]
      split_ifs with h
      · simp only [mul_one, sub_self, zero_div]; exact mul_nonneg (hg x) (hφ0 x)
      · push_neg at h
        have hc : capFn β T g x = β * g x / T := by
          unfold capFn; rw [min_eq_left]; rw [div_le_one hT]; exact h.le
        rw [hc, mul_zero, sub_zero]; ring_nf; exact le_rfl
    have h1 : (𝔼 x, g x * (β * g x) - 𝔼 x, g x * (β * g x) * I x) / T ≤ corr g (capFn β T g) 0 := by
      unfold corr
      rw [← Finset.expect_sub_distrib, Finset.expect_div]
      refine Finset.expect_le_expect (fun x _ => ?_)
      rw [add_zero]; exact hpt x
    rw [← hQ] at h1
    refine lt_of_lt_of_le ?_ h1
    exact div_lt_div_of_pos_right (by linarith) hT
  · calc 𝔼 x, capFn β T g x ≤ 𝔼 x, β * g x / T := Finset.expect_le_expect (fun x _ => capFn_le _ _ _ x)
      _ = β * (𝔼 x, g x) / T := by rw [← Finset.expect_div, ← Finset.mul_expect]
      _ ≤ β * 1 / T := by gcongr
      _ = β / T := by ring
  · unfold l2sq
    calc 𝔼 x, capFn β T g x ^ 2 ≤ 𝔼 x, (β * g x / T) ^ 2 :=
          Finset.expect_le_expect (fun x _ => pow_le_pow_left₀ (hφ0 x) (capFn_le _ _ _ x) 2)
      _ = β * (β * 𝔼 x, g x ^ 2) / T ^ 2 := by
          rw [Finset.mul_expect, Finset.mul_expect, Finset.expect_div]
          exact Finset.expect_congr rfl (fun x _ => by ring)

/-! ### L5b: the sampling bound (RS lines 601-611, RP lines 681-683) -/

theorem sampleMean_eq_sum {q φ : G → ℝ} (x : G) :
    sampleMean q φ x = ∑ y, q y / (Fintype.card G : ℝ) * φ (x + y) := by
  unfold sampleMean; rw [expect_eq_sum_div_card']
  exact Finset.sum_congr rfl (fun y _ => by ring)

theorem expect_sampleMean {q φ : G → ℝ} (hq : IsDensity q) : 𝔼 x, sampleMean q φ x = 𝔼 x, φ x := by
  unfold sampleMean
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect]
  simp_rw [expect_comp_add (fun x => φ x)]
  rw [← Finset.expect_mul, hq.2, one_mul]

/-- **L5b, the sampling bound.** For `0 ≤ φ ≤ 1`, a density `q` and `ℓ, n ≥ 1`:
`∑_y Pr(y) ‖P_y - P‖_{2n}^{2n} ≤ 4 (2en/ℓ)^n 𝔼 φ`, written with the even moment
`𝔼_x (P_y(x) - P(x))^{2n} = ‖P_y - P‖_{2n}^{2n}`. -/
theorem sampling_bound {q φ : G → ℝ} (hq : IsDensity q) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    ∑ y : Fin ℓ → G, drawProb q y * 𝔼 x, (sampleAvg φ y x - sampleMean q φ x) ^ (2 * n) ≤
      4 * (2 * Real.exp 1 * n / ℓ) ^ n * 𝔼 x, φ x := by
  have hπ := sum_div_card_of_isDensity hq
  have hπ0 : ∀ y, 0 ≤ q y / (Fintype.card G : ℝ) := fun y => div_nonneg (hq.1 y) card_pos_real.le
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have key : ∀ x, ∑ y : Fin ℓ → G, drawProb q y * (sampleAvg φ y x - sampleMean q φ x) ^ (2 * n) ≤
      4 * (2 * Real.exp 1 * n / ℓ) ^ n * sampleMean q φ x := by
    intro x
    have hdiff : ∀ y : Fin ℓ → G, sampleAvg φ y x - sampleMean q φ x =
        (ℓ : ℝ)⁻¹ * (∑ i, φ (x + y i) - ℓ * ∑ z, q z / (Fintype.card G : ℝ) * φ (x + z)) := by
      intro y
      rw [sampleAvg, sampleMean_eq_sum, mul_sub, ← mul_assoc, inv_mul_cancel₀ hℓ0.ne', one_mul]
    have hm := sample_moment_le (ℓ := ℓ) (π := fun z => q z / (Fintype.card G : ℝ))
      (a := fun z => φ (x + z)) hπ0 hπ (fun z => hφ0 _) (fun z => hφ1 _) hn
    simp_rw [hdiff, mul_pow]
    calc ∑ y : Fin ℓ → G, drawProb q y * ((ℓ : ℝ)⁻¹ ^ (2 * n) *
          (∑ i, φ (x + y i) - ℓ * ∑ z, q z / (Fintype.card G : ℝ) * φ (x + z)) ^ (2 * n))
        = ∑ y : Fin ℓ → G, (ℓ : ℝ)⁻¹ ^ (2 * n) * ((∏ i, q (y i) / (Fintype.card G : ℝ)) *
          (∑ i, φ (x + y i) - ℓ * ∑ z, q z / (Fintype.card G : ℝ) * φ (x + z)) ^ (2 * n)) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          simp only [drawProb]; ring
      _ = (ℓ : ℝ)⁻¹ ^ (2 * n) * ∑ y : Fin ℓ → G, (∏ i, q (y i) / (Fintype.card G : ℝ)) *
          (∑ i, φ (x + y i) - ℓ * ∑ z, q z / (Fintype.card G : ℝ) * φ (x + z)) ^ (2 * n) := by
          rw [← Finset.mul_sum]
      _ ≤ (ℓ : ℝ)⁻¹ ^ (2 * n) * (4 * (2 * Real.exp 1 * n) ^ n * (ℓ : ℝ) ^ n *
            ∑ z, q z / (Fintype.card G : ℝ) * φ (x + z)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 4 * (2 * Real.exp 1 * n / ℓ) ^ n * sampleMean q φ x := by
          rw [sampleMean_eq_sum, div_pow, pow_mul, inv_pow, inv_pow]
          field_simp
          ring
  calc ∑ y : Fin ℓ → G, drawProb q y * 𝔼 x, (sampleAvg φ y x - sampleMean q φ x) ^ (2 * n)
      = 𝔼 x, ∑ y : Fin ℓ → G, drawProb q y * (sampleAvg φ y x - sampleMean q φ x) ^ (2 * n) := by
        rw [Finset.expect_sum_comm]
        exact Finset.sum_congr rfl (fun y _ => by rw [Finset.mul_expect])
    _ ≤ 𝔼 x, 4 * (2 * Real.exp 1 * n / ℓ) ^ n * sampleMean q φ x :=
        Finset.expect_le_expect (fun x _ => key x)
    _ = 4 * (2 * Real.exp 1 * n / ℓ) ^ n * 𝔼 x, φ x := by
        rw [← Finset.mul_expect, expect_sampleMean hq]

/-- L5b in the paper's form `E_y ‖P_y - P‖_p^p ≤ (C_av √(p/ℓ))^p 𝔼 φ` for even `p = 2n`, with
`C_av = 2 √e`. -/
theorem sampling_bound_paper {q φ : G → ℝ} (hq : IsDensity q) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x, φ x ≤ 1) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    ∑ y : Fin ℓ → G, drawProb q y *
        lpNorm ((2 * n : ℕ) : ℝ) (fun x => sampleAvg φ y x - sampleMean q φ x) ^ (2 * n) ≤
      (2 * Real.sqrt (Real.exp 1) * Real.sqrt ((2 * n : ℕ) / ℓ)) ^ (2 * n) * 𝔼 x, φ x := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hEφ : 0 ≤ 𝔼 x, φ x := Finset.expect_nonneg (fun x _ => hφ0 x)
  have hnorm : ∀ y : Fin ℓ → G,
      lpNorm ((2 * n : ℕ) : ℝ) (fun x => sampleAvg φ y x - sampleMean q φ x) ^ (2 * n) =
        𝔼 x, (sampleAvg φ y x - sampleMean q φ x) ^ (2 * n) := by
    intro y
    rw [lpNorm_even_eq, ← Real.rpow_natCast, ← Real.rpow_mul
      (Finset.expect_nonneg (fun x _ => Even.pow_nonneg (even_two_mul n) _))]
    have hp : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
      have : 0 < 2 * n := by omega
      exact_mod_cast this
    rw [inv_mul_cancel₀ hp.ne', Real.rpow_one]
  simp_rw [hnorm]
  refine (sampling_bound hq hφ0 hφ1 hℓ hn).trans ?_
  apply mul_le_mul_of_nonneg_right _ hEφ
  have hc : (2 * Real.sqrt (Real.exp 1) * Real.sqrt ((2 * n : ℕ) / ℓ)) ^ (2 * n) =
      4 ^ n * (2 * Real.exp 1 * n / ℓ) ^ n := by
    have h1 : (2 * Real.sqrt (Real.exp 1) * Real.sqrt ((2 * n : ℕ) / ℓ)) ^ 2 =
        4 * (2 * Real.exp 1 * n / ℓ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le, Real.sq_sqrt (by positivity)]
      push_cast; ring
    rw [pow_mul, h1, mul_pow]
  rw [hc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc (4 : ℝ) = 4 ^ 1 := by norm_num
    _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn

/-! ### `Φ` through `f` and `P` (RS line 619, RP line 693) -/

/-- `Φ(t) = (g ∘ φ)(t) = 𝔼_x f(x) P(x + t)` for `g = f * q`. -/
theorem corr_conv_eq (f q φ : G → ℝ) (t : G) :
    corr (conv f q) φ t = 𝔼 x, f x * sampleMean q φ (x + t) := by
  unfold corr conv sampleMean
  simp_rw [Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [← expect_comp_add _ x]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [add_sub_cancel_right, show y + x + t = x + t + y by abel]
  ring

end LeanProofs.FinAnalysis
