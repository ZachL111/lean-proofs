import LeanProofs.Common.BoundedPartCore

/-!
# Bounded part of the second moment: the statement with its constants

`bounded_part`: `replica-permutation` Lemma 2.5 (= `coupled-skipping` Lemma 2.5) in a form that also gives
`repeated-smoothing` Lemma 5: `f` a subdensity, the output Bohr set has frequency set `Γ ∪ Γ₁` with
`|Γ₁| ≤ K m(1+a)` and radius in `[r/(2dU)^K, r]`, and `β‖f * μ_C * q‖_2^2 ≥ (1-2η₀)^2 Q`. One constant
`K = K(B₀, η₀)` serves both bounds (both are monotone in `K`, since `2dU ≥ 2`).

Choices (all depend on `B₀, η₀` only, except `n, ℓ`, which depend on `a`): `T = e^{B₀}`,
`ξ = η₀/(4T)`, `ν = ξ(1-η₀)/2`, `k ≥ 1` with `4^{-k} < ξ(1-η₀)/4`, `n = ⌈a/2⌉ + 1` (`p = 2n`),
`θ = ξ/(2ke)`, `ℓ = ⌈16 e n/θ²⌉`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

universe u

theorem one_le_of_one_le_pow_six {U : ℝ} (hU0 : 0 < U) (h : 1 ≤ U ^ 6) : 1 ≤ U := by
  by_contra hc
  push Not at hc
  have : U ^ 6 < 1 := pow_lt_one₀ hU0.le hc (by norm_num)
  linarith

/-- The rank arithmetic. -/
theorem rank_arith {A m a mU ℓ : ℝ} (hA : 0 ≤ A) (hm : 1 ≤ m) (ha : 0 < a) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ A * (1 + a)) (hmU : mU ≤ 2 + ℓ * (1 + m)) : mU ≤ (2 + 2 * A) * (m * (1 + a)) := by
  have h1 : ℓ * (1 + m) ≤ A * (1 + a) * (2 * m) := by
    calc ℓ * (1 + m) ≤ A * (1 + a) * (1 + m) := mul_le_mul_of_nonneg_right hℓ (by linarith)
      _ ≤ A * (1 + a) * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 1 ≤ m * (1 + a) := by nlinarith
  nlinarith

/-- The radius arithmetic: from the radius bound of Lemma 2 on `V_◇ ≺_ω V` to `r/(2dU)^K`. -/
theorem radius_arith {ρ ρ' ν C d U mU : ℝ} {N₀ : ℕ} (hρ : 0 < ρ) (hν : 0 < ν) (hC : 0 < C)
    (hd : 1 ≤ d) (hU : 1 ≤ U) (hmU0 : 0 < mU) (hmU : mU ≤ C * (2 * U ^ 7))
    (hN₀ : 2 * 10 ^ 4 * 41600000 * 4 * (2 * C) / ν ≤ 2 ^ N₀)
    (hρ' : ρ * ((10 ^ 4 * d * U ^ 2)⁻¹ / 2) * ν / (41600000 * d ^ 2 * ((1 / 2 : ℝ)⁻¹ ^ 2 * mU)) ≤ ρ') :
    ρ / (2 * d * U) ^ (((9 + N₀ : ℕ)) : ℝ) ≤ ρ' := by
  set K₀ : ℝ := 2 * 10 ^ 4 * 41600000 * 4 * (2 * C) with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  have hd0 : 0 < d := by linarith
  have hU0 : 0 < U := by linarith
  -- the lower bound for the radius
  have hlow : ρ * ν / (K₀ * (d ^ 3 * U ^ 9)) ≤ ρ' := by
    refine le_trans ?_ hρ'
    have e : ρ * ((10 ^ 4 * d * U ^ 2)⁻¹ / 2) * ν / (41600000 * d ^ 2 * ((1 / 2 : ℝ)⁻¹ ^ 2 * mU)) =
        ρ * ν / (2 * 10 ^ 4 * 41600000 * 4 * (d ^ 3 * U ^ 2 * mU)) := by
      field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [hK₀]
    have : d ^ 3 * U ^ 2 * mU ≤ d ^ 3 * U ^ 2 * (C * (2 * U ^ 7)) :=
      mul_le_mul_of_nonneg_left hmU (by positivity)
    calc 2 * 10 ^ 4 * 41600000 * 4 * (d ^ 3 * U ^ 2 * mU)
        ≤ 2 * 10 ^ 4 * 41600000 * 4 * (d ^ 3 * U ^ 2 * (C * (2 * U ^ 7))) := by gcongr
      _ = 2 * 10 ^ 4 * 41600000 * 4 * (2 * C) * (d ^ 3 * U ^ 9) := by ring
  -- the power of `2dU`
  set D : ℝ := 2 * d * U with hD
  have hD2 : 2 ≤ D := by rw [hD]; nlinarith
  have hDpow : D ^ (((9 + N₀ : ℕ)) : ℝ) = D ^ 9 * D ^ N₀ := by
    rw [Real.rpow_natCast, pow_add]
  have hDN : (2 : ℝ) ^ N₀ ≤ D ^ N₀ := pow_le_pow_left₀ (by norm_num) hD2 N₀
  have hD9 : d ^ 3 * U ^ 9 ≤ D ^ 9 := by
    have h1 : d ^ 3 ≤ d ^ 9 := pow_le_pow_right₀ hd (by norm_num)
    have h2 : d ^ 9 * U ^ 9 ≤ (2 * d * U) ^ 9 := by
      rw [show (2 * d * U) ^ 9 = 2 ^ 9 * (d ^ 9 * U ^ 9) by ring]
      have : 0 ≤ d ^ 9 * U ^ 9 := by positivity
      linarith
    calc d ^ 3 * U ^ 9 ≤ d ^ 9 * U ^ 9 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ D ^ 9 := h2
  have hkey : K₀ * (d ^ 3 * U ^ 9) ≤ ν * D ^ (((9 + N₀ : ℕ)) : ℝ) := by
    rw [hDpow]
    have h1 : K₀ ≤ ν * 2 ^ N₀ := by
      rw [div_le_iff₀ hν] at hN₀; linarith
    calc K₀ * (d ^ 3 * U ^ 9) ≤ ν * 2 ^ N₀ * D ^ 9 :=
          mul_le_mul h1 hD9 (by positivity) (by positivity)
      _ ≤ ν * D ^ N₀ * D ^ 9 := by gcongr
      _ = ν * (D ^ 9 * D ^ N₀) := by ring
  refine le_trans ?_ hlow
  have hDp : 0 < D ^ (((9 + N₀ : ℕ)) : ℝ) := by positivity
  rw [div_le_div_iff₀ hDp (by positivity)]
  calc ρ * (K₀ * (d ^ 3 * U ^ 9)) ≤ ρ * (ν * D ^ (((9 + N₀ : ℕ)) : ℝ)) :=
        mul_le_mul_of_nonneg_left hkey hρ.le
    _ = ρ * ν * D ^ (((9 + N₀ : ℕ)) : ℝ) := by ring

set_option maxHeartbeats 1000000 in
/-- **The bounded part of the second moment** (RP/CSk Lemma 2.5; RS Lemma 5 is an instance). -/
theorem bounded_part (B₀ η₀ : ℝ) (hB₀ : 1 < B₀) (hη0 : 0 < η₀) (hη1 : η₀ < 1 / 100) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : Type u) [AddCommGroup G] [Fintype G] (U β a : ℝ) (f : G → ℝ),
      0 < β → IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → 0 < a → a ≤ U →
      ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), IsBohrPresentation Γ ρ → IsRegular Γ ρ →
      ∀ (q : G → ℝ) (m : ℝ) (j : ℕ), IsDensity q → HasPointCost q Γ ρ U m j → 1 ≤ m →
        (j : ℝ) ≤ U → m ≤ U ^ 6 →
        1 ≤ β * l2sq (conv f q) →
        𝔼 x, conv f q x * (β * conv f q x) *
            (if Real.exp B₀ ≤ β * conv f q x then (1 : ℝ) else 0) < η₀ * (β * l2sq (conv f q)) →
      ∃ (Γ₁ : Finset (AddChar G ℂ)) (ρ' : ℝ), (Γ₁.card : ℝ) ≤ K * (m * (1 + a)) ∧
        IsBohrPresentation (Γ ∪ Γ₁) ρ' ∧ IsRegular (Γ ∪ Γ₁) ρ' ∧
        ρ / (2 * (Γ.card : ℝ) * U) ^ K ≤ ρ' ∧ ρ' ≤ ρ ∧
        (1 - 2 * η₀) ^ 2 * (β * l2sq (conv f q)) ≤
          β * l2sq (conv (conv f (mu (bohr (Γ ∪ Γ₁) ρ'))) q) := by
  -- the constants
  set T : ℝ := Real.exp B₀ with hT
  have hT1 : 1 ≤ T := Real.one_le_exp (by linarith)
  have hT0 : 0 < T := by linarith
  set ξ : ℝ := η₀ / (4 * T) with hξ
  have hξ0 : 0 < ξ := by positivity
  have hξT : 2 * ξ * T ≤ η₀ := by rw [hξ]; field_simp; linarith
  have hξ1 : ξ ≤ 1 := by
    rw [hξ, div_le_one (by positivity)]; linarith
  set ν : ℝ := ξ * (1 - η₀) / 2 with hν
  have hν0 : 0 < ν := by
    have : 0 < 1 - η₀ := by linarith
    positivity
  have hν1 : ν ≤ 1 := by
    rw [hν]
    have : ξ * (1 - η₀) ≤ 1 := by nlinarith
    linarith
  have hη' : 0 < 1 - η₀ := by linarith
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ξ * (1 - η₀) / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  set k : ℕ := max k₀ 1 with hk
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hνk : ν + 2 * (1 / 4) ^ k ≤ ξ * (1 - η₀) := by
    have : (1 / 4 : ℝ) ^ k ≤ (1 / 4) ^ k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    rw [hν]; linarith
  set θ : ℝ := ξ / (2 * k * Real.exp 1) with hθ
  have hθ0 : 0 < θ := by positivity
  set A : ℝ := 32 * Real.exp 1 / θ ^ 2 + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  set C : ℝ := 2 + 2 * A with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (2 * 10 ^ 4 * 41600000 * 4 * (2 * C) / ν)
    (by norm_num : (1 : ℝ) < 2)
  set K₁ : ℝ := 256 * C with hK₁
  set K₂ : ℝ := ((9 + N₀ : ℕ) : ℝ) with hK₂
  refine ⟨max K₁ K₂, lt_max_of_lt_left (by rw [hK₁]; exact mul_pos (by norm_num) hC0), ?_⟩
  intro G _ _ U β a f hβ hf hfa ha haU Γ ρ hV hreg q m j hq hpc hm hj hmU hQ htail
  have hU1 : 1 ≤ U := one_le_of_one_le_pow_six (by linarith) (by linarith)
  -- `n` and `ℓ`
  set n : ℕ := ⌈a / 2⌉₊ + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hpa : a ≤ 2 * n := by
    have := Nat.le_ceil (a / 2)
    rw [hn]; push_cast; linarith
  have hnle : (n : ℝ) ≤ 2 * (1 + a) := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a / 2)
    rw [hn]; push_cast; linarith
  set ℓ : ℕ := ⌈16 * Real.exp 1 * n / θ ^ 2⌉₊ with hℓ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.2 (by
    rw [hℓ]; exact (Nat.ceil_pos.2 (by positivity)).ne')
  have hℓθ : 16 * Real.exp 1 * n ≤ ℓ * (ξ / (2 * k * Real.exp 1)) ^ 2 := by
    have := Nat.le_ceil (16 * Real.exp 1 * n / θ ^ 2)
    rw [← hℓ, div_le_iff₀ (by positivity)] at this
    exact this
  have hℓle : (ℓ : ℝ) ≤ A * (1 + a) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 16 * Real.exp 1 * n / θ ^ 2)
    rw [← hℓ] at h1
    have h2 : 16 * Real.exp 1 * n / θ ^ 2 ≤ 32 * Real.exp 1 / θ ^ 2 * (1 + a) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [Real.exp_pos 1]
    rw [hA]
    have : (1 : ℝ) ≤ 1 + a := by linarith
    nlinarith
  -- the proof
  have h2η : 2 * η₀ ≤ 1 := by linarith
  obtain ⟨Γ₁, ρ', mU, hmU1, hmUle, hcard, hV', hreg', hρ'lo, hρ'hi, hfin⟩ :=
    bounded_part_core (T := T) (η₀ := η₀) (ξ := ξ) (ν := ν) (k := k) (n := n) (ℓ := ℓ) (U := U)
      (β := β) (a := a) (m := m) (f := f) (q := q) (Γ := Γ) (ρ := ρ) (j := j)
      hT1 hη0 h2η hξ0 hξT hν0 hν1 hk1 hνk hn1 hℓ1 hℓθ hβ hf hfa hpa hU1 hV hreg hq hpc hj hQ htail
  have hmUC : mU ≤ C * (m * (1 + a)) := rank_arith hA0 hm ha (Nat.cast_nonneg _) hℓle hmUle
  refine ⟨Γ₁, ρ', ?_, hV', hreg', ?_, hρ'hi, hfin⟩
  · -- rank
    have h1 : (Γ₁.card : ℝ) < 64 * ((1 / 2 : ℝ)⁻¹ ^ 2 * mU) := (Nat.lt_ceil).1 hcard
    have h2 : (0 : ℝ) ≤ m * (1 + a) := by positivity
    calc (Γ₁.card : ℝ) ≤ 64 * ((1 / 2 : ℝ)⁻¹ ^ 2 * mU) := h1.le
      _ = 256 * mU := by norm_num; ring
      _ ≤ 256 * (C * (m * (1 + a))) := by gcongr
      _ = K₁ * (m * (1 + a)) := by rw [hK₁]; ring
      _ ≤ max K₁ K₂ * (m * (1 + a)) := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
  · -- radius
    have hd : (1 : ℝ) ≤ Γ.card := by exact_mod_cast Finset.card_pos.2 hV.1
    have hmU7 : mU ≤ C * (2 * U ^ 7) := by
      refine hmUC.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
      have h6 : m ≤ U ^ 6 := hmU
      have : 1 + a ≤ 2 * U := by linarith
      calc m * (1 + a) ≤ U ^ 6 * (2 * U) :=
            mul_le_mul h6 this (by linarith) (by positivity)
        _ = 2 * U ^ 7 := by ring
    have hrad := radius_arith (ρ := ρ) (ρ' := ρ') (d := (Γ.card : ℝ)) (N₀ := N₀) hV.2.1 hν0 hC0 hd
      hU1 (by linarith) hmU7 hN₀.le (by simpa [omega] using hρ'lo)
    refine le_trans ?_ hrad
    have hD1 : (1 : ℝ) ≤ 2 * (Γ.card : ℝ) * U := by nlinarith
    apply div_le_div_of_nonneg_left hV.2.1.le (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hD1 (le_max_right _ _)

end LeanProofs.FinAnalysis
