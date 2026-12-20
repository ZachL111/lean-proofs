import LeanProofs.OCP.HypergeometricCoupling.Statements

/-!
# Sharpness of the coefficient `1/4` (paper, Section 4, second part)

Fix `0 < p < 1/2`, take `n = r = pN`; at `y = -2σ` we have `X(y) ≥ 0`, hence
`|X(y) - μ - σ y| ≥ 2σ² - μ`. We take `p = 1/m`, `N = mK`, `n = r = K` with `m` and then `K` large.
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real LeanProofs

lemma hyperCDF_neg (N n r : ℕ) {j : ℤ} (hj : j < 0) : hyperCDF N n r j = 0 := by
  unfold hyperCDF
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- `X(y) ≥ 0`: the quantile never falls below the support. -/
lemma quantile_nonneg (N n r : ℕ) (y : ℝ) : 0 ≤ quantile N n r y := by
  unfold quantile
  set S := {j : ℤ | stdNormalCDF y ≤ hyperCDF N n r j}
  have hlb : ∀ j ∈ S, 0 ≤ j := by
    intro j hj
    by_contra h
    have h1 : hyperCDF N n r j = 0 := hyperCDF_neg N n r (by omega)
    have h2 : stdNormalCDF y ≤ hyperCDF N n r j := hj
    rw [h1] at h2
    linarith [stdNormalCDF_pos y]
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Int.csInf_empty]
  · exact hlb _ (Int.csInf_mem h ⟨0, hlb⟩)

/-- The paper's remark (section "Sharpness", second subsection: "This part uses only the support") that the
sharpness of `1/4` in Theorem 1 holds without (hyp): for every `b < 1/4` and every real `C` some valid table and
some real `y` give `C + b y² ≤ |X(y) - μ - σ y|`. This is stronger than the third clause of `Theorem_1`, which
is under (hyp) as the printed theorem is, and it implies that clause. -/
theorem theorem_1_sharp_quarter : ∀ b : ℝ, b < 1 / 4 → ∀ C : ℝ, ∃ N n r : ℕ, ValidTable N n r ∧ ∃ y : ℝ,
    C + b * y ^ 2 ≤ |(quantile N n r y : ℝ) - tableMean N n r - sigma N n r * y| := by
  intro b hb C
  set δ := 1 - 4 * b with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (1 + δ) / δ + 2)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * m * |C| / δ + 1)
  have hm2 : (2:ℝ) < m := by
    have : 0 ≤ 4 * (1 + δ) / δ := by positivity
    linarith
  have hK1 : (1:ℝ) < K := by
    have : 0 ≤ 2 * m * |C| / δ := by positivity
    linarith
  have hmN : 2 < m := by exact_mod_cast hm2
  have hKN : 1 < K := by exact_mod_cast hK1
  refine ⟨m * K, K, K, ⟨by omega, ?_, by omega, ?_⟩, (-2 : ℝ) * sigma (m * K) K K, ?_⟩
  · nlinarith
  · nlinarith
  have hM : (0:ℝ) < m := by linarith
  have hL : (0:ℝ) < K := by linarith
  -- σ² = (m-1)² K / m³ and μ = K / m
  have hs2 : sigma (m * K) K K ^ 2 = ((m:ℝ) - 1) ^ 2 * K / (m:ℝ) ^ 3 := by
    unfold sigma
    rw [sq_sqrt (by
      push_cast
      apply div_nonneg _ (by positivity)
      have : (0:ℝ) ≤ (m:ℝ) * K - K := by nlinarith
      positivity)]
    push_cast
    field_simp
  have hmu : tableMean (m * K) K K = (K:ℝ) / m := by
    unfold tableMean; push_cast; field_simp
  have hX := quantile_nonneg (m * K) K K ((-2 : ℝ) * sigma (m * K) K K)
  have hX0 : (0:ℝ) ≤ (quantile (m * K) K K ((-2 : ℝ) * sigma (m * K) K K) : ℝ) := by exact_mod_cast hX
  rw [hmu]
  refine le_trans ?_ (le_abs_self _)
  generalize (quantile (m * K) K K ((-2 : ℝ) * sigma (m * K) K K) : ℝ) = X at hX0 ⊢
  generalize sigma (m * K) K K = s at hs2 ⊢
  generalize (m : ℝ) = M at hM hm hm2 hs2 hK ⊢
  generalize (K : ℝ) = L at hL hK1 hs2 hK ⊢
  have e : C + b * (-2 * s) ^ 2 = C + 4 * b * s ^ 2 := by ring
  have e2 : X - L / M - s * (-2 * s) = X - L / M + 2 * s ^ 2 := by ring
  rw [e, e2, hs2]
  have hMd : 4 * (1 + δ) / δ ≤ M := by linarith
  have hMd' : 4 * (1 + δ) ≤ δ * M := by rw [div_le_iff₀ hδ0] at hMd; linarith
  have hq : (1 + δ) * (M - 1) ^ 2 ≥ (1 + δ / 2) * M ^ 2 := by nlinarith
  have hKC : 2 * M * |C| / δ ≤ L := by linarith
  have hKC' : 2 * M * |C| ≤ δ * L := by rw [div_le_iff₀ hδ0] at hKC; linarith
  have hC : C ≤ |C| := le_abs_self C
  have h4b : 4 * b = 1 - δ := by rw [hδ]; ring
  rw [h4b]
  have hM3 : 0 < M ^ 3 := by positivity
  have hgoal : C ≤ (1 + δ) * ((M - 1) ^ 2 * L / M ^ 3) - L / M := by
    have e3 : (1 + δ) * ((M - 1) ^ 2 * L / M ^ 3) - L / M =
        L * ((1 + δ) * (M - 1) ^ 2 - M ^ 2) / M ^ 3 := by field_simp
    rw [e3, le_div_iff₀ hM3]
    have : L * ((1 + δ) * (M - 1) ^ 2 - M ^ 2) ≥ L * (δ / 2 * M ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hL.le; nlinarith
    nlinarith
  nlinarith

end LeanProofs.OCP.HypergeometricCoupling
