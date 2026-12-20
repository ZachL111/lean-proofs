import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarIntegral
import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarModel
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# repeated-smoothing, Lemma 4: the choice by consecutive moments, claim (14), over the real numbers

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 465-545.
`moment_choice_real` is the claim "some integer `p` in Lemma 3 and one of the two choices satisfy (14)", with
`c = cStar ϑ`, for every `SiftData` at a state with `0 < λ < G ≤ GStar ϑ`. The hypotheses `hwt`, `hH`, `hh` are the
three smallness facts the paper obtains from "`T` large" and "`L` large" (l.478, l.513-515, l.539-541); they
are discharged from the constants in `Lemma4ScalarConstants.lean`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open Real

section psi

variable {ϑ c G ϱ : ℝ}

/-- The numerator of `ψ_ϱ`, i.e. `1/R_ϱ(x)` (l.481). -/
noncomputable def phi (ϑ c ϱ x : ℝ) : ℝ := ϱ + (1 - ϱ) * (x / (1 - c)) ^ (1 / ϑ)

theorem psi_eq (x : ℝ) : psi ϑ c G ϱ x = phi ϑ c ϱ x / (2 - 4 * G) := rfl

theorem phi_mono (hϑ : 0 < ϑ) (hc : c < 1) (hϱ1 : ϱ ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    phi ϑ c ϱ x ≤ phi ϑ c ϱ y := by
  unfold phi
  have h1c : 0 < 1 - c := by linarith
  have : (x / (1 - c)) ^ (1 / ϑ) ≤ (y / (1 - c)) ^ (1 / ϑ) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
  nlinarith

theorem phi_pos (hc : c < 1) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : 0 < phi ϑ c ϱ x := by
  unfold phi
  have h1c : 0 < 1 - c := by linarith
  have : 0 ≤ (x / (1 - c)) ^ (1 / ϑ) := Real.rpow_nonneg (by positivity) _
  nlinarith

theorem phi_nonneg (hc : c < 1) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi ϑ c ϱ x := by
  unfold phi
  have h1c : 0 < 1 - c := by linarith
  have : 0 ≤ (x / (1 - c)) ^ (1 / ϑ) := Real.rpow_nonneg (by positivity) _
  nlinarith

/-- Midpoint concavity of `1/R_ϱ` (the paper's "convex ... by composition", l.484). -/
theorem phi_midpoint (hϑ : 1 ≤ ϑ) (hc : c < 1) (hϱ1 : ϱ ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phi ϑ c ϱ x + phi ϑ c ϱ y ≤ 2 * phi ϑ c ϱ ((x + y) / 2) := by
  have h1c : 0 < 1 - c := by linarith
  have hϑ0 : 0 < ϑ := by linarith
  have hr0 : 0 ≤ 1 / ϑ := by positivity
  have hr1 : 1 / ϑ ≤ 1 := by rw [div_le_iff₀ hϑ0]; linarith
  have hxc : 0 ≤ x / (1 - c) := by positivity
  have hyc : 0 ≤ y / (1 - c) := by positivity
  have hconc := (Real.concaveOn_rpow hr0 hr1).2 (Set.mem_Ici.2 hxc) (Set.mem_Ici.2 hyc)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have e : 1 / 2 * (x / (1 - c)) + 1 / 2 * (y / (1 - c)) = (x + y) / 2 / (1 - c) := by ring
  rw [e] at hconc
  unfold phi
  nlinarith

theorem psi_nonneg (hc : c < 1) (hG : G < 1 / 2) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ psi ϑ c G ϱ x := by
  rw [psi_eq]
  exact div_nonneg (phi_nonneg hc hϱ0 hϱ1 hx) (by linarith)

theorem psi_mono (hϑ : 0 < ϑ) (hc : c < 1) (hG : G < 1 / 2) (hϱ1 : ϱ ≤ 1) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : psi ϑ c G ϱ x ≤ psi ϑ c G ϱ y := by
  rw [psi_eq, psi_eq]
  exact div_le_div_of_nonneg_right (phi_mono hϑ hc hϱ1 hx hxy) (by linarith)

theorem psi_continuous (hϑ : 0 < ϑ) : Continuous (psi ϑ c G ϱ) := by
  unfold psi
  have : Continuous fun x : ℝ => (x / (1 - c)) ^ (1 / ϑ) :=
    (continuous_id.div_const _).rpow_const (fun _ => Or.inr (by positivity))
  exact (continuous_const.add (continuous_const.mul this)).div_const _

theorem Iint_sub_ge (hϑ : 0 < ϑ) (hc : c < 1) (hG : G < 1 / 2) (hϱ1 : ϱ ≤ 1) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : psi ϑ c G ϱ x * (y - x) ≤ Iint ϑ c G ϱ y - Iint ϑ c G ϱ x := by
  have hcont := psi_continuous (c := c) (G := G) (ϱ := ϱ) hϑ
  unfold Iint
  rw [intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have h := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := MeasureTheory.volume) (c := psi ϑ c G ϱ x))
    (hcont.intervalIntegrable _ _) (fun z hz => psi_mono hϑ hc hG hϱ1 hx hz.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem Iint_mono (hϑ : 0 < ϑ) (hc : c < 1) (hG : G < 1 / 2) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : Iint ϑ c G ϱ x ≤ Iint ϑ c G ϱ y := by
  have h1 := Iint_sub_ge (G := G) (ϱ := ϱ) hϑ hc hG hϱ1 hx hxy
  have h2 := mul_nonneg (psi_nonneg (ϑ := ϑ) hc hG hϱ0 hϱ1 hx) (sub_nonneg.2 hxy)
  linarith

theorem Iint_nonneg (hϑ : 0 < ϑ) (hc : c < 1) (hG : G < 1 / 2) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ Iint ϑ c G ϱ x := by
  have h := Iint_mono (G := G) (ϱ := ϱ) hϑ hc hG hϱ0 hϱ1 le_rfl hx
  have h0 : Iint ϑ c G ϱ 0 = 0 := by simp [Iint]
  linarith

/-- "`ψ_ϱ(Ξ)` stays bounded" (l.540), with the bound exhibited. -/
theorem psi_Xi_le_two (hϑ : 1 < ϑ) (hG0 : 0 ≤ G) (hG : G ≤ GStar ϑ) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) :
    psi ϑ (cStar ϑ) G ϱ (Xi ϑ) ≤ 2 := by
  have hϑ0 : 0 < ϑ := by linarith
  have hc0 := cStar_pos hϑ
  have hc1 := cStar_lt hϑ
  have hG1 := GStar_lt hϑ
  have hbase : 0 < 1 - cStar ϑ := by linarith
  have hX0 : 0 < Xi ϑ := by have := Xi_gt hϑ; linarith
  have hpow : (Xi ϑ / (1 - cStar ϑ)) ^ (1 / ϑ) ≤ 2 / (1 - cStar ϑ) := by
    have h1 : Xi ϑ / (1 - cStar ϑ) ≤ (2 / (1 - cStar ϑ)) ^ ϑ := by
      rw [Real.div_rpow (by norm_num) hbase.le]
      have : (1 - cStar ϑ) ^ ϑ ≤ 1 - cStar ϑ := by
        have := Real.rpow_le_rpow_of_exponent_ge hbase (by linarith) hϑ.le
        rwa [Real.rpow_one] at this
      exact div_le_div_of_nonneg_left hX0.le (Real.rpow_pos_of_pos hbase _) this
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0:ℝ) ≤ 1 / ϑ)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hϑ0.ne', Real.rpow_one] at h2
  have h3 : 2 / (1 - cStar ϑ) ≤ 48 / 23 := by
    rw [div_le_div_iff₀ hbase (by norm_num)]; linarith
  have hnn : 0 ≤ (Xi ϑ / (1 - cStar ϑ)) ^ (1 / ϑ) := Real.rpow_nonneg (by positivity) _
  unfold psi
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end psi

/-- The arithmetic behind (15): if both alternatives fail, the two gaps are large. -/
theorem two_fail_sum {u w x y z T : ℝ} (hx : 0 < x) (hy : 0 < y) (hT : 0 < T) (h1 : T < u * x)
    (h2 : T < w * y) (hz : x + y ≤ 2 * z) : 2 * T < (u + w) * z := by
  have hu : 0 < u := by
    by_contra h; push_neg at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hx.le]
  have hw : 0 < w := by
    by_contra h; push_neg at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hy.le]
  have h3 : T ^ 2 < (u * x) * (w * y) := by nlinarith
  have h4 : 2 * T < u * y + w * x := by
    by_contra h; push_neg at h
    have h5 : 0 < u * y + w * x := by positivity
    nlinarith [sq_nonneg (u * y - w * x)]
  nlinarith [mul_pos hu hw, mul_le_mul_of_nonneg_left hz (add_pos hu hw).le]

namespace SiftData

variable {C9 Cw : ℝ} {s : L4State} (d : SiftData C9 Cw s)

/-- The normalized moment budget `𝓗_p = A_p/m + (1 + 2w/t) p h₀ + (log 4)/m`, `h₀ = t/(2m)` (l.486-489). -/
noncomputable def Hn (p : ℕ) : ℝ :=
  d.A p / s.m + (1 + 2 * d.w / s.t) * (p * (s.t / (2 * s.m))) + Real.log 4 / s.m

theorem log4_le_mX (p : ℕ) : Real.log 4 ≤ d.mX p := by
  have h1 := d.cost_ge p
  have h2 : (p : ℝ) * (min s.a d.U - d.b) ≤ p * (s.a - d.b) :=
    mul_le_mul_of_nonneg_left (by linarith [min_le_left s.a d.U]) (Nat.cast_nonneg p)
  unfold SiftData.mX; linarith

theorem log4_le_mY (p : ℕ) : Real.log 4 ≤ d.mY p := by
  have h1 := d.cost_ge p
  have h2 : (p : ℝ) * (min s.a d.U - d.b) ≤ p * (d.U - d.b) :=
    mul_le_mul_of_nonneg_left (by linarith [min_le_right s.a d.U]) (Nat.cast_nonneg p)
  unfold SiftData.mY; linarith

theorem w_pos : 0 < d.w := lt_of_lt_of_le (Real.log_pos (by norm_num)) d.log16_le_w

/-- `m_X + m_Y ≤ 2 m 𝓗_p` (l.491-494). -/
theorem cost_sum (hm : 0 < s.m) (ht : 0 < s.t) (p : ℕ) : d.mX p + d.mY p ≤ 2 * s.m * d.Hn p := by
  have e : 2 * s.m * d.Hn p = 2 * d.A p + p * s.t + 2 * p * d.w + 2 * Real.log 4 := by
    simp only [Hn]; field_simp; ring
  rw [e]
  have h1 : (p : ℝ) * (s.a + d.U - 2 * d.b) ≤ p * (s.t + d.w) :=
    mul_le_mul_of_nonneg_left (by have := d.shell_lo; unfold L4State.t; linarith) (Nat.cast_nonneg p)
  have h2 : 0 ≤ (p : ℝ) * d.w := mul_nonneg (Nat.cast_nonneg p) d.w_pos.le
  unfold SiftData.mX SiftData.mY; linarith

theorem Hn_pos (hm : 0 < s.m) (ht : 0 < s.t) (p : ℕ) : 0 < d.Hn p := by
  have h1 := d.cost_sum hm ht p; have h2 := d.log4_le_mX p; have h3 := d.log4_le_mY p
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  by_contra hneg; push_neg at hneg
  have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * s.m) hneg
  linarith

/-- `𝓗_p < Ξ` on the range `p h₀ ≤ Ξ - 1 - Λ/3` (l.511-515). -/
theorem Hn_lt {ϑ : ℝ} (hm : 0 < s.m) (ht : 0 < s.t)
    (hH : Real.log 8 / s.m + 2 * d.w / s.t * (Xi ϑ - 1 - Lam ϑ / 3) < Lam ϑ / 3)
    {p : ℕ} (hp : 1 ≤ p) (hpB : (p : ℝ) * (s.t / (2 * s.m)) ≤ Xi ϑ - 1 - Lam ϑ / 3) :
    d.Hn p < Xi ϑ := by
  have hA := d.A_le p hp
  have hw := d.w_pos
  have h8 : Real.log 8 = Real.log 2 + Real.log 4 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e1 : d.A p / s.m ≤ 1 + Real.log 2 / s.m := by
    rw [div_le_iff₀ hm]; field_simp; linarith
  have e2 : (1 + 2 * d.w / s.t) * (p * (s.t / (2 * s.m))) ≤
      (1 + 2 * d.w / s.t) * (Xi ϑ - 1 - Lam ϑ / 3) :=
    mul_le_mul_of_nonneg_left hpB (by positivity)
  have e3 : Real.log 8 / s.m = Real.log 2 / s.m + Real.log 4 / s.m := by rw [h8]; ring
  simp only [Hn]
  linarith

/-- `2m(𝓗_p - 𝓗_{p-1}) = t + 2Δ_p + 2w`. -/
theorem Hn_diff (hm : 0 < s.m) (ht : 0 < s.t) {p : ℕ} (hp : 1 ≤ p) :
    2 * s.m * (d.Hn p - d.Hn (p - 1)) = s.t + 2 * (d.A p - d.A (p - 1)) + 2 * d.w := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  simp only [Hn, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp; ring

/-- **Eq. (15)**: if both alternatives fail (14) at the moment `p`, then `h₀ < ψ_ϱ(𝓗_p)(𝓗_p - 𝓗_{p-1})`. -/
theorem fail_step {ϑ G c : ℝ} (hϑ : 1 ≤ ϑ) (hG0 : 0 < G) (hG1 : G < 1 / 2) (hc1 : c < 1)
    (ha : 0 < s.a) (ht : 0 < s.t) (hlam : s.t < G * s.a) (hm : 0 < s.m) (hwt : d.w ≤ s.t)
    {p : ℕ} (hp : 1 ≤ p)
    (hX : ¬ Good14 ϑ G c s (d.stX p (d.mX p))) (hY : ¬ Good14 ϑ G c s (d.stY p (d.mY p))) :
    s.t / (2 * s.m) < psi ϑ c G (s.t / (G * s.a)) (d.Hn p) * (d.Hn p - d.Hn (p - 1)) := by
  have hϑ0 : 0 < ϑ := by linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hϱ0 : 0 < s.t / (G * s.a) := by positivity
  have hϱ1 : s.t / (G * s.a) < 1 := by rw [div_lt_one (by positivity)]; exact hlam
  have haX : (1 - 2 * G) * s.a ≤ d.aX := by
    have := d.shell_lo; unfold SiftData.aX; unfold L4State.t at hwt hlam; linarith
  have haXpos : 0 < d.aX := lt_of_lt_of_le (mul_pos (by linarith) ha) haX
  have htX : 0 ≤ d.aX - d.vX p := by have := d.vX_le p hp; unfold SiftData.aX; linarith
  have htY : 0 ≤ s.a - d.vY p := by have := d.vY_le p hp; linarith
  have hmXp := lt_of_lt_of_le hlog4 (d.log4_le_mX p)
  have hmYp := lt_of_lt_of_le hlog4 (d.log4_le_mY p)
  have fX : s.t * d.aX < (d.aX - d.vX p) * s.a * phi ϑ c (s.t / (G * s.a)) (d.mX p / s.m) := by
    by_contra hle; push_neg at hle
    exact hX (good_of_ratio hϑ0 hG0 hc1 ha ht hlam hm haXpos htX hmXp hle)
  have fY : s.t * s.a < (s.a - d.vY p) * s.a * phi ϑ c (s.t / (G * s.a)) (d.mY p / s.m) := by
    by_contra hle; push_neg at hle
    exact hY (good_of_ratio hϑ0 hG0 hc1 ha ht hlam hm ha htY hmYp hle)
  have hHp := d.Hn_pos hm ht p
  have hφX : 0 < phi ϑ c (s.t / (G * s.a)) (d.mX p / s.m) := phi_pos hc1 hϱ0 hϱ1.le (by positivity)
  have hφY : 0 < phi ϑ c (s.t / (G * s.a)) (d.mY p / s.m) := phi_pos hc1 hϱ0 hϱ1.le (by positivity)
  have hφH : 0 < phi ϑ c (s.t / (G * s.a)) (d.Hn p) := phi_pos hc1 hϱ0 hϱ1.le hHp.le
  have hmid : phi ϑ c (s.t / (G * s.a)) (d.mX p / s.m) + phi ϑ c (s.t / (G * s.a)) (d.mY p / s.m)
      ≤ 2 * phi ϑ c (s.t / (G * s.a)) (d.Hn p) := by
    have h1 := phi_midpoint (ϑ := ϑ) (c := c) (ϱ := s.t / (G * s.a)) hϑ hc1 hϱ1.le
      (x := d.mX p / s.m) (y := d.mY p / s.m) (by positivity) (by positivity)
    have h2 : (d.mX p / s.m + d.mY p / s.m) / 2 ≤ d.Hn p := by
      rw [← add_div, div_div, div_le_iff₀ (by positivity)]; linarith [d.cost_sum hm ht p]
    have h3 := phi_mono (ϑ := ϑ) (c := c) (ϱ := s.t / (G * s.a)) hϑ0 hc1 hϱ1.le (by positivity) h2
    linarith
  have T1 : s.t * (1 - 2 * G) < (d.aX - d.vX p) * phi ϑ c (s.t / (G * s.a)) (d.mX p / s.m) := by
    have h1 : s.t * ((1 - 2 * G) * s.a) ≤ s.t * d.aX := mul_le_mul_of_nonneg_left haX ht.le
    have h : s.t * (1 - 2 * G) * s.a
        < (d.aX - d.vX p) * phi ϑ c (s.t / (G * s.a)) (d.mX p / s.m) * s.a := by linarith
    exact lt_of_mul_lt_mul_right h ha.le
  have T2 : s.t * (1 - 2 * G) < (s.a - d.vY p) * phi ϑ c (s.t / (G * s.a)) (d.mY p / s.m) := by
    have h : s.t * (1 - 2 * G) * s.a
        < (s.a - d.vY p) * phi ϑ c (s.t / (G * s.a)) (d.mY p / s.m) * s.a := by
      linarith [mul_pos (mul_pos hG0 ht) ha]
    exact lt_of_mul_lt_mul_right h ha.le
  have hTpos : 0 < s.t * (1 - 2 * G) := mul_pos ht (by linarith)
  have hsumfail := two_fail_sum hφX hφY hTpos T1 T2 hmid
  have h13 : (d.aX - d.vX p) + (s.a - d.vY p) ≤ s.t + 2 * (d.A p - d.A (p - 1)) + 2 * d.w := by
    have h1 := d.pair p hp; have h2 := d.shell_lo; have h3 := d.log16_le_w
    unfold SiftData.aX L4State.t; linarith
  have hδ := d.Hn_diff hm ht hp
  rw [psi_eq, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
  have h5 : (d.aX - d.vX p + (s.a - d.vY p)) * phi ϑ c (s.t / (G * s.a)) (d.Hn p)
      ≤ 2 * s.m * (d.Hn p - d.Hn (p - 1)) * phi ϑ c (s.t / (G * s.a)) (d.Hn p) := by
    rw [hδ]; exact mul_le_mul_of_nonneg_right h13 hφH.le
  have e : s.t / (2 * s.m) * (2 - 4 * G) * (2 * s.m) = 2 * (s.t * (1 - 2 * G)) := by
    field_simp; ring
  have h6 : s.t / (2 * s.m) * (2 - 4 * G) * (2 * s.m)
      < phi ϑ c (s.t / (G * s.a)) (d.Hn p) * (d.Hn p - d.Hn (p - 1)) * (2 * s.m) := by
    linarith
  exact lt_of_mul_lt_mul_right h6 (by positivity)

end SiftData

/-- The summation after (15) (l.519-528), in telescoped form: if `h₀ < ψ(H_p)(H_p - H_{p-1})` for
`1 ≤ p ≤ n`, with `H_p > 0`, then `n h₀ ≤ Φ(n) - Φ(0)` for `Φ(p) = I(H_p) + √h₀ (ψ(H_p) + H_p)`. -/
theorem telescope {ϑ c G ϱ h0 : ℝ} (hϑ : 0 < ϑ) (hc : c < 1) (hG : G < 1 / 2) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1)
    (hh0 : 0 < h0) (H : ℕ → ℝ) (hH : ∀ p, 0 < H p) (n : ℕ)
    (hstep : ∀ p, 1 ≤ p → p ≤ n → h0 < psi ϑ c G ϱ (H p) * (H p - H (p - 1))) :
    (n : ℝ) * h0 ≤ (Iint ϑ c G ϱ (H n) + Real.sqrt h0 * (psi ϑ c G ϱ (H n) + H n))
      - (Iint ϑ c G ϱ (H 0) + Real.sqrt h0 * (psi ϑ c G ϱ (H 0) + H 0)) := by
  have hsq : Real.sqrt h0 * Real.sqrt h0 = h0 := Real.mul_self_sqrt hh0.le
  have hsqpos : 0 < Real.sqrt h0 := Real.sqrt_pos.2 hh0
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun p hp hpn => hstep p hp (by omega))
    have h2 := hstep (n + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at h2
    have hx := (hH n).le
    have hψp : 0 ≤ psi ϑ c G ϱ (H (n + 1)) := psi_nonneg hc hG hϱ0 hϱ1 (hH (n + 1)).le
    have hψx : 0 ≤ psi ϑ c G ϱ (H n) := psi_nonneg hc hG hϱ0 hϱ1 hx
    have hδ : 0 < H (n + 1) - H n := by
      by_contra hneg; push_neg at hneg
      have := mul_nonpos_of_nonneg_of_nonpos hψp hneg
      linarith
    have hmono := psi_mono (G := G) (ϱ := ϱ) hϑ hc hG hϱ1 hx (by linarith : H n ≤ H (n + 1))
    have hI := Iint_sub_ge (G := G) (ϱ := ϱ) hϑ hc hG hϱ1 hx (by linarith : H n ≤ H (n + 1))
    have key : h0 ≤ (Iint ϑ c G ϱ (H (n + 1)) + Real.sqrt h0 * (psi ϑ c G ϱ (H (n + 1)) + H (n + 1)))
        - (Iint ϑ c G ϱ (H n) + Real.sqrt h0 * (psi ϑ c G ϱ (H n) + H n)) := by
      by_cases hcase : H (n + 1) - H n ≤ Real.sqrt h0
      · have a1 := mul_le_mul_of_nonneg_left hcase (sub_nonneg.2 hmono)
        have a2 := mul_pos hsqpos hδ
        linarith
      · push_neg at hcase
        have a1 := mul_lt_mul_of_pos_left hcase hsqpos
        have a2 := mul_nonneg hsqpos.le (sub_nonneg.2 hmono)
        have a3 := mul_nonneg hψx hδ.le
        linarith
    push_cast
    linarith

/-- **Claim (14) of the proof of Lemma 4** (l.474-476), over the real numbers, with `c = cStar ϑ`: at a state
with `0 < t`, `λ = t/a < G ≤ GStar ϑ`, for any shell and sift data, some moment `1 ≤ p ≤ p_max`
(`p h₀ ≤ Ξ - 1 - Λ/3`, `h₀ = t/(2m)`) and one of the two alternatives of table (12), with the actual budgets
(7), satisfy `λ' < G` and `Ψ' ≤ (1-c)Ψ`. -/
theorem moment_choice_real {C9 Cw : ℝ} {s : L4State} (d : SiftData C9 Cw s) {ϑ G : ℝ}
    (hϑ : 1 < ϑ) (hG0 : 0 < G) (hG : G ≤ GStar ϑ)
    (ha : 0 < s.a) (ht : 0 < s.t) (hlam : s.t < G * s.a) (hm : 0 < s.m)
    (hwt : d.w ≤ s.t)
    (hH : Real.log 8 / s.m + 2 * d.w / s.t * (Xi ϑ - 1 - Lam ϑ / 3) < Lam ϑ / 3)
    (hh : s.t / (2 * s.m) + Real.sqrt (s.t / (2 * s.m)) * (2 + Xi ϑ) ≤ Lam ϑ / 2) :
    ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ) * (s.t / (2 * s.m)) ≤ Xi ϑ - 1 - Lam ϑ / 3 ∧
      (Good14 ϑ G (cStar ϑ) s (d.stX p (d.mX p)) ∨ Good14 ϑ G (cStar ϑ) s (d.stY p (d.mY p))) := by
  by_contra hno
  push_neg at hno
  have hϑ0 : 0 < ϑ := by linarith
  have hc1 : cStar ϑ < 1 := by have := cStar_lt hϑ; linarith
  have hG1 : G < 1 / 48 := lt_of_le_of_lt hG (GStar_lt hϑ)
  have hcG : G < 1 / 2 := by linarith
  have hL := Lam_pos hϑ
  have hP := Xi_sub_pos hϑ
  have hX2 := Xi_gt hϑ
  have hh0pos : 0 < s.t / (2 * s.m) := by positivity
  have hϱ0 : 0 < s.t / (G * s.a) := by positivity
  have hϱ1 : s.t / (G * s.a) < 1 := by rw [div_lt_one (by positivity)]; exact hlam
  have hsqpos : 0 < Real.sqrt (s.t / (2 * s.m)) := Real.sqrt_pos.2 hh0pos
  have hsqnn : 0 ≤ Real.sqrt (s.t / (2 * s.m)) * (2 + Xi ϑ) := mul_nonneg hsqpos.le (by linarith)
  have hBpos : 0 ≤ Xi ϑ - 1 - Lam ϑ / 3 := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(Xi ϑ - 1 - Lam ϑ / 3) / (s.t / (2 * s.m))⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) * (s.t / (2 * s.m)) ≤ Xi ϑ - 1 - Lam ϑ / 3 := by
    have := Nat.floor_le (div_nonneg hBpos hh0pos.le)
    rw [← hn] at this
    rwa [le_div_iff₀ hh0pos] at this
  have hn2 : Xi ϑ - 1 - Lam ϑ / 3 < (n : ℝ) * (s.t / (2 * s.m)) + s.t / (2 * s.m) := by
    have := Nat.lt_floor_add_one ((Xi ϑ - 1 - Lam ϑ / 3) / (s.t / (2 * s.m)))
    rw [← hn, div_lt_iff₀ hh0pos] at this; linarith
  have hnpos : 1 ≤ n := by
    by_contra hz
    have hz' : n = 0 := by omega
    rw [hz'] at hn2; simp at hn2; linarith
  have hle : ∀ p : ℕ, p ≤ n → (p : ℝ) * (s.t / (2 * s.m)) ≤ Xi ϑ - 1 - Lam ϑ / 3 := by
    intro p hp
    have : (p : ℝ) ≤ n := by exact_mod_cast hp
    have := mul_le_mul_of_nonneg_right this hh0pos.le
    linarith
  have hmain := telescope (ϑ := ϑ) (c := cStar ϑ) (G := G) (ϱ := s.t / (G * s.a)) hϑ0 hc1 hcG hϱ0.le
    hϱ1.le hh0pos d.Hn (d.Hn_pos hm ht) n (fun p hp hpn =>
      d.fail_step hϑ.le hG0 hcG hc1 ha ht hlam hm hwt hp (hno p hp (hle p hpn)).1
        (hno p hp (hle p hpn)).2)
  have hHn : d.Hn n ≤ Xi ϑ := (d.Hn_lt hm ht hH hnpos hn1).le
  have h1 := Iint_mono (ϑ := ϑ) (c := cStar ϑ) (G := G) (ϱ := s.t / (G * s.a)) hϑ0 hc1 hcG hϱ0.le hϱ1.le
    (d.Hn_pos hm ht n).le hHn
  have h2 := psi_mono (ϑ := ϑ) (c := cStar ϑ) (G := G) (ϱ := s.t / (G * s.a)) hϑ0 hc1 hcG hϱ1.le
    (d.Hn_pos hm ht n).le hHn
  have h3 := psi_Xi_le_two (ϱ := s.t / (G * s.a)) hϑ hG0.le hG hϱ0.le hϱ1.le
  have a1 := mul_le_mul_of_nonneg_left (h2.trans h3) hsqpos.le
  have a2 := mul_le_mul_of_nonneg_left hHn hsqpos.le
  have b1 := Iint_nonneg (ϑ := ϑ) (c := cStar ϑ) (G := G) (ϱ := s.t / (G * s.a)) hϑ0 hc1 hcG hϱ0.le
    hϱ1.le (d.Hn_pos hm ht 0).le
  have b2 := psi_nonneg (ϑ := ϑ) (c := cStar ϑ) (G := G) (ϱ := s.t / (G * s.a)) hc1 hcG hϱ0.le hϱ1.le
    (d.Hn_pos hm ht 0).le
  have b3 := mul_nonneg hsqpos.le (add_nonneg b2 (d.Hn_pos hm ht 0).le)
  have hI := Iint_Xi_le (ϱ := s.t / (G * s.a)) hϑ hϱ0.le hϱ1.le hG0.le hG
  linarith

end LeanProofs.E142.RepeatedSmoothing
