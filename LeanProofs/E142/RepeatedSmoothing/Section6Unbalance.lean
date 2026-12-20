import LeanProofs.E142.RepeatedSmoothing.Section6Holder
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Choose.Sum

/-!
# repeated-smoothing, Section 6, node T1e: unbalancing (lines 929-935)

"All integer moments of `βF_P∘F_P` under `ρ` are nonnegative by Fourier positivity. In the expansion of the
moment of order `6p` of `1+βF_P∘F_P` we may keep the term of degree `p`, giving at least
`binom(6p,p) 4^{-p} ≥ (6/4)^p`. By (27) we have `0 ≤ 1+βF_P∘F_P ≤ D+σ` on the support of `ρ`. The triangle
inequality and `(6/4)^{1/6} > 1+2^{-4}` now show that the `6p`-moment norm of `D` under `ρ` is at least
`1+2^{-5}`."

The conclusion is stated in the `6p`-th power form `(1+2^{-5})^{6p} ≤ E ρ D^{6p}`. The triangle inequality
(Minkowski for the weight `ρ`) is proved from the convexity of `t ↦ t^n` (`pow_shift_le`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `binom(6p, p) ≥ 6^p`. -/
theorem six_pow_le_choose (p : ℕ) : 6 ^ p ≤ (6 * p).choose p := by
  have key : ∀ k, k ≤ p → 6 ^ k * p.descFactorial k ≤ (6 * p).descFactorial k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      have h1 := ih (by omega)
      have h2 : 6 * (p - k) ≤ 6 * p - k := by omega
      calc 6 ^ k * 6 * ((p - k) * p.descFactorial k)
          = (6 * (p - k)) * (6 ^ k * p.descFactorial k) := by ring
        _ ≤ (6 * p - k) * (6 * p).descFactorial k := Nat.mul_le_mul h2 h1
  have h := key p le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, mul_comm (p.factorial)] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.factorial_pos p)

/-- Minkowski's inequality in the form used (line 934), from convexity: for `D ≥ 0`, `a > 0`, `s ≥ 0`,
`a^m (D+s)^{m+1} ≤ (a+s)^m (D^{m+1} + s a^m)`. -/
theorem pow_shift_le {D a s : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (hs : 0 ≤ s) (m : ℕ) :
    a ^ m * (D + s) ^ (m + 1) ≤ (a + s) ^ m * (D ^ (m + 1) + s * a ^ m) := by
  have has : 0 < a + s := by linarith
  set l : ℝ := a / (a + s)
  set k : ℝ := s / (a + s)
  have hl : 0 ≤ l := by positivity
  have hk : 0 ≤ k := by positivity
  have hlk : l + k = 1 := by simp only [l, k]; field_simp
  have hu : (0 : ℝ) ≤ D * (a + s) / a := by positivity
  have hcv := (convexOn_pow (𝕜 := ℝ) (m + 1)).2 (Set.mem_Ici.2 hu) (Set.mem_Ici.2 has.le) hl hk hlk
  simp only [smul_eq_mul] at hcv
  have e1 : l * (D * (a + s) / a) + k * (a + s) = D + s := by simp only [l, k]; field_simp
  rw [e1] at hcv
  have e2 : a ^ m * (l * (D * (a + s) / a) ^ (m + 1) + k * (a + s) ^ (m + 1)) =
      (a + s) ^ m * (D ^ (m + 1) + s * a ^ m) := by
    have e3 : (D * (a + s) / a) ^ (m + 1) = D ^ (m + 1) * (a + s) ^ (m + 1) / a ^ (m + 1) := by
      rw [div_pow, mul_pow]
    rw [e3, pow_succ a m, pow_succ (a + s) m]
    simp only [l, k]
    field_simp
  calc a ^ m * (D + s) ^ (m + 1) ≤ a ^ m * (l * (D * (a + s) / a) ^ (m + 1) + k * (a + s) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hcv (by positivity)
    _ = _ := e2

/-- The binomial expansion of a moment of `1 + T` under a weight. -/
theorem expect_mul_one_add_pow (w T : G → ℝ) (n : ℕ) :
    𝔼 x, w x * (1 + T x) ^ n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * 𝔼 x, w x * T x ^ k := by
  have : ∀ x, w x * (1 + T x) ^ n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (w x * T x ^ k) := by
    intro x
    rw [add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [this]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_expect]

/-- **Node T1e** (lines 929-935). `ρ = μ_V∘μ_V`, `T = βF∘F` with `(1/4)^p < E ρ T^p` (from T1d), and
`0 ≤ 1 + T ≤ D + σ` on the support of `ρ` (from (27)). Then `(1+2^{-5})^{6p} ≤ E ρ D^{6p}`. -/
theorem unbalancing {V : Finset G} (hVne : V.Nonempty) {F D : G → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hD : ∀ x, 0 ≤ D x) {p : ℕ} (hp : 1 ≤ p)
    (hstart : ((1 : ℝ) / 4) ^ p < 𝔼 x, corr (mu V) (mu V) x * (β * corr F F x) ^ p)
    (hrange : ∀ x, corr (mu V) (mu V) x ≠ 0 →
      0 ≤ 1 + β * corr F F x ∧ 1 + β * corr F F x ≤ D x + sig) :
    (1 + (2 : ℝ)⁻¹ ^ 5) ^ (6 * p) ≤ 𝔼 x, corr (mu V) (mu V) x * D x ^ (6 * p) := by
  set ρ := corr (mu V) (mu V) with hρdef
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => corr_nonneg (mu_nonneg _) (mu_nonneg _) x
  set n := 6 * p with hn
  -- step 1: the binomial expansion keeps the degree-`p` term
  have h1 : (3 / 2 : ℝ) ^ p ≤ 𝔼 x, ρ x * (1 + β * corr F F x) ^ n := by
    rw [expect_mul_one_add_pow]
    have hmem : p ∈ range (n + 1) := mem_range.2 (by omega)
    have hterm := Finset.single_le_sum (f := fun k => (n.choose k : ℝ) * 𝔼 x, ρ x * (β * corr F F x) ^ k)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (moments_corr_nonneg_mu V F k hβ)) hmem
    refine le_trans ?_ hterm
    have hc : (6 : ℝ) ^ p ≤ (n.choose p : ℝ) := by exact_mod_cast six_pow_le_choose p
    have e : (3 / 2 : ℝ) ^ p = 6 ^ p * (1 / 4) ^ p := by rw [← mul_pow]; norm_num
    rw [e]
    exact mul_le_mul hc hstart.le (by positivity) (Nat.cast_nonneg _)
  -- step 2: `1 + T ≤ D + σ` on the support of `ρ`
  have h2 : 𝔼 x, ρ x * (1 + β * corr F F x) ^ n ≤ 𝔼 x, ρ x * (D x + sig) ^ n := by
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases hx : ρ x = 0
    · rw [hx, zero_mul, zero_mul]
    · obtain ⟨ha, hb⟩ := hrange x hx
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb n) (hρ0 x)
  -- step 3: Minkowski, by contradiction
  by_contra hcon
  push Not at hcon
  set a : ℝ := 1 + (2 : ℝ)⁻¹ ^ 5 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hρ1 : 𝔼 x, ρ x = 1 := (isDensity_corr (isDensity_mu hVne) (isDensity_mu hVne)).2
  have hs0 : 0 ≤ sig := sig_pos.le
  have h3 : a ^ m * 𝔼 x, ρ x * (D x + sig) ^ n ≤
      (a + sig) ^ m * (𝔼 x, ρ x * D x ^ n + sig * a ^ m) := by
    have hpt : ∀ x, a ^ m * (ρ x * (D x + sig) ^ n) ≤
        (a + sig) ^ m * (ρ x * D x ^ n + sig * a ^ m * ρ x) := by
      intro x
      have := mul_le_mul_of_nonneg_left (pow_shift_le (hD x) ha0 hs0 m) (hρ0 x)
      rw [hm]; nlinarith
    calc a ^ m * 𝔼 x, ρ x * (D x + sig) ^ n = 𝔼 x, a ^ m * (ρ x * (D x + sig) ^ n) := by
          rw [Finset.mul_expect]
      _ ≤ 𝔼 x, (a + sig) ^ m * (ρ x * D x ^ n + sig * a ^ m * ρ x) :=
          Finset.expect_le_expect fun x _ => hpt x
      _ = _ := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect, hρ1, mul_one]
  have h4 : 𝔼 x, ρ x * (D x + sig) ^ n < (a + sig) ^ n := by
    have h5 : (a + sig) ^ m * (𝔼 x, ρ x * D x ^ n + sig * a ^ m) <
        (a + sig) ^ m * (a ^ (m + 1) + sig * a ^ m) := by
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      rw [← hm]; linarith
    have e : (a + sig) ^ m * (a ^ (m + 1) + sig * a ^ m) = a ^ m * (a + sig) ^ n := by
      rw [hm]; ring
    have h6 : a ^ m * 𝔼 x, ρ x * (D x + sig) ^ n < a ^ m * (a + sig) ^ n := by linarith
    exact lt_of_mul_lt_mul_left h6 (by positivity)
  have h7 : (a + sig) ^ n ≤ (1 + (2 : ℝ)⁻¹ ^ 4) ^ n := by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have := moment_norm_margin
    rw [ha]; unfold sig; linarith
  have h8 : (1 + (2 : ℝ)⁻¹ ^ 4) ^ n < (3 / 2) ^ p := by
    rw [hn, pow_mul]
    have := six_fourths_root
    exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
  exact lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) ((h4.trans_le h7).trans h8))

end LeanProofs.E142.RepeatedSmoothing
