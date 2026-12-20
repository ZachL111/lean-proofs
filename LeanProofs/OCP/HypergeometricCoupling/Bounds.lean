import LeanProofs.OCP.HypergeometricCoupling.Lemma2

/-!
# Theorem 1, the two bounds (from Lemmas 2 and 3)
-/

namespace LeanProofs.OCP.HypergeometricCoupling

open Real Set LeanProofs

variable {N n r : ℕ}

lemma kappa_le_one (hv : ValidTable N n r) : kappa N n r ≤ 1 := by
  have P := Pos.of_valid hv
  have := P.hn; have := P.hq; have := P.hr; have := P.hs; have := P.hN
  unfold kappa
  rw [div_le_one (by positivity), abs_mul]
  have h1 : |(N:ℝ) - 2 * n| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |(N:ℝ) - 2 * r| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
  calc |(N:ℝ) - 2 * n| * |(N:ℝ) - 2 * r| ≤ N * N :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (N:ℝ) ^ 2 := by ring

lemma tableG_mean (P : Pos N n r) : tableG N n r (tableMean N n r) = 0 := by
  have := tableG_plus P (t := 0) le_rfl
  rw [add_zero, cellD_zero (s := splus) (mcell_pos P)] at this
  rw [this]; simp

lemma inv_ge_mean (hv : ValidTable N n r) {y : ℝ} (hy : 0 ≤ y) : tableMean N n r ≤ inv N n r y := by
  have P := Pos.of_valid hv
  have hlo := lo_lt_mean P
  have hhi := mean_lt_hi P
  have hGlo : tableG N n r (tableLo N n r) < 0 := by
    rw [← tableG_mean P]
    exact tableG_strictMonoOn P ⟨le_rfl, by linarith⟩ ⟨hlo.le, hhi.le⟩ hlo
  unfold inv
  rw [if_neg (by linarith)]
  exact le_csSup ⟨tableHi n r, fun u hu => hu.1.2⟩ ⟨⟨hlo.le, hhi.le⟩, by rw [tableG_mean P]; exact hy⟩

lemma inv_le_mean (hv : ValidTable N n r) {y : ℝ} (hy : y ≤ 0) : inv N n r y ≤ tableMean N n r := by
  have P := Pos.of_valid hv
  have hlo := lo_lt_mean P
  have hhi := mean_lt_hi P
  unfold inv
  split_ifs with h
  · exact hlo.le
  · refine csSup_le ⟨tableLo N n r, ⟨le_rfl, by linarith⟩, not_lt.1 h⟩ (fun u hu => ?_)
    by_contra hc; push_neg at hc
    have := tableG_strictMonoOn P ⟨hlo.le, hhi.le⟩ hu.1 hc
    rw [tableG_mean P] at this
    linarith [hu.2]

/-- Theorem 1, the two bounds under (hyp). -/
theorem theorem_1_bounds : ∀ N n r : ℕ, ValidTable N n r → IntersectionInequality N n r → ∀ y : ℝ,
    |(quantile N n r y : ℝ) - tableMean N n r| < 1 + sigma N n r * |y| + kappa N n r * y ^ 2 / 6 ∧
    |(quantile N n r y : ℝ) - tableMean N n r - sigma N n r * y| < 1 + y ^ 2 / 4 := by
  intro N n r hv hyp y
  have h2 := lemma_2 N n r hv hyp y
  obtain ⟨h3l, h3u⟩ := lemma_3 N n r hv y
  have hκ1 := kappa_le_one hv
  have hκ0 : 0 ≤ kappa N n r := kappa_nonneg
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  rw [hy2] at h3l h3u
  set X : ℝ := (quantile N n r y : ℝ)
  set h := inv N n r y
  set μ := tableMean N n r
  set σ := sigma N n r
  set κ := kappa N n r
  constructor
  · calc |X - μ| = |(X - h) + (h - μ)| := by ring_nf
      _ ≤ |X - h| + |h - μ| := abs_add_le _ _
      _ < 1 + (σ * |y| + κ * y ^ 2 / 6) := add_lt_add_of_lt_of_le h2 h3u
      _ = _ := by ring
  · have hq : |h - μ - σ * y| ≤ y ^ 2 / 4 := by
      have hk : κ * y ^ 2 / 6 ≤ y ^ 2 / 4 := by nlinarith [sq_nonneg y]
      rcases le_or_gt 0 y with hy | hy
      · have hs := inv_ge_mean hv hy
        rw [abs_of_nonneg (show 0 ≤ h - μ by linarith)] at h3l h3u
        rw [abs_of_nonneg hy] at h3l h3u
        rw [abs_le]; constructor <;> linarith
      · have hs := inv_le_mean hv hy.le
        rw [abs_of_nonpos (show h - μ ≤ 0 by linarith)] at h3l h3u
        rw [abs_of_neg hy] at h3l h3u
        rw [abs_le]; constructor <;> nlinarith
    calc |X - μ - σ * y| = |(X - h) + (h - μ - σ * y)| := by ring_nf
      _ ≤ |X - h| + |h - μ - σ * y| := abs_add_le _ _
      _ < 1 + y ^ 2 / 4 := add_lt_add_of_lt_of_le h2 hq

end LeanProofs.OCP.HypergeometricCoupling
