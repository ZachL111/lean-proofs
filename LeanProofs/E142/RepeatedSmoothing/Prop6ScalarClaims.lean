import LeanProofs.Common.CapReduction

/-!
# repeated-smoothing, Proposition 6: the arithmetic behind the guarantees of the transitions

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, l.725-843 (the same computations are in
`replica-permutation/main.tex` l.758-790). Each lemma is one displayed claim of the text, as an implication
between real numbers: the hypotheses are what Lemma 3, Lemma 4, eq. (6) and eq. (9) give and what "taking
`B₀` large" means at that place; the conclusion is the guarantee carried by the corresponding constructor of
`LeanProofs.CapReduction.CStep`.
-/

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.CapReduction

/-- "`Δ_p ≤ s₀b/50`" (l.737) and "`Δ_p ≤ ζb/50`" (l.811): for `p ≥ 100m/(σb)`, `Δ_p ≤ (m + log 2)/p`
(eq. (6)) and `m ≥ 1`. -/
theorem delta_le_of_moment {m b σ p Δ : ℝ} (hm : 1 ≤ m) (hb : 0 < b) (hσ : 0 < σ)
    (hp : 100 * m / (σ * b) ≤ p) (hΔ : p * Δ ≤ m + Real.log 2) : Δ ≤ σ * b / 50 := by
  have hppos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h1 : 100 * m ≤ p * (σ * b) := by rwa [div_le_iff₀ (by positivity)] at hp
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h3 : p * Δ ≤ p * (σ * b / 50) := by nlinarith
  exact le_of_mul_le_mul_left h3 hppos

/-- Eq. (22), third claim (l.735-738): the pairing (8) divided by `D`, with `log D ≤ b - v + w`,
`Δ_p ≤ s₀b/50`, `w ≤ s₀b/100`, `s₀b ≤ v`, and `B₀` so large that `log 4 ≤ s₀b/5`, has logarithm at least
`3s₀b/4`. -/
theorem eq22_energy {b v w Δ logD s0 : ℝ} (hD : logD ≤ b - v + w) (hΔ : Δ ≤ s0 * b / 50)
    (hw : w ≤ s0 * b / 100) (hs : s0 * b ≤ v) (hB : Real.log 4 ≤ s0 * b / 5) (hsb : 0 ≤ s0 * b) :
    3 * s0 * b / 4 ≤ b - Δ - Real.log 4 - logD := by linarith

/-- Eq. (23) (l.751-755): clipping costs at most `e^{-9b}`, and `e^{3s₀b/4} - e^{-9b} ≥ e^{s₀b/2}` once
`s₀b/4 ≥ log 2`. -/
theorem eq23_clip {b s0 : ℝ} (hb : 0 ≤ b) (hs0 : 0 ≤ s0) (hB : Real.log 2 ≤ s0 * b / 4) :
    Real.exp (s0 * b / 2) ≤ Real.exp (3 * s0 * b / 4) - Real.exp (-(9 * b)) := by
  have h1 : Real.exp (3 * s0 * b / 4) = Real.exp (s0 * b / 2) * Real.exp (s0 * b / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 2 ≤ Real.exp (s0 * b / 4) := by
    have := Real.exp_le_exp.2 hB
    rwa [Real.exp_log (by norm_num)] at this
  have h3 : Real.exp (-(9 * b)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
  have h4 : 1 ≤ Real.exp (s0 * b / 2) := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by positivity)
  rw [h1]
  nlinarith

/-- The second sift of §5.1 (l.756-761): target `s₀b/2`, `Δ ≤ s₀b/50`, Cauchy-Schwarz in (8), and `B₀` so
large that `log 4 ≤ s₀b/10`: one of the two energies is at least `s₀b/3`; and Lemma 4 with `η = 1/8` then
gives at least `s₀b/4` (l.766-769). -/
theorem second_sift {b s0 Δ v1 v2 : ℝ} (hb : 0 ≤ b) (hs0 : 0 ≤ s0) (hΔ : Δ ≤ s0 * b / 50)
    (hB : Real.log 4 ≤ s0 * b / 10) (hlog : Real.log 16 = 2 * Real.log 4)
    (hpair : 2 * (s0 * b / 2) - 2 * Δ - Real.log 16 ≤ v1 + v2) :
    (s0 * b / 3 ≤ v1 ∨ s0 * b / 3 ≤ v2) ∧
      ∀ v, s0 * b / 3 ≤ v → s0 * b / 4 ≤ (1 - 1 / 8) * v := by
  have hsb : 0 ≤ s0 * b := mul_nonneg hs0 hb
  constructor
  · by_contra h
    push_neg at h
    linarith [h.1, h.2]
  · intro v hv; linarith

theorem p6_log_sixteen : Real.log 16 = 2 * Real.log 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num

/-- Eq. (25), energy (l.800-812): `v_X + v_Y ≥ 2d_i b - 2Δ_p - log 16 - log D` with `log D ≤ b - v + w`,
`Δ_p ≤ ζb/50`, `w ≤ ζb/100`, `v ≥ 0`, and `B₀` so large that `log 16 ≤ ζb/2`: `v_X + v_Y ≥ (2d_i - 1 - ζ)b`;
so if `v_Y < ζb` then `v_X ≥ (2d_i - 1 - 2ζ)b`. -/
theorem eq25_energy {b v w Δ logD ζ d vX vY : ℝ} (hD : logD ≤ b - v + w) (hΔ : Δ ≤ ζ * b / 50)
    (hw : w ≤ ζ * b / 100) (hv : 0 ≤ v) (hB : Real.log 16 ≤ ζ * b / 2) (hζb : 0 ≤ ζ * b)
    (hpair : 2 * (d * b) - 2 * Δ - Real.log 16 - logD ≤ vX + vY) :
    (2 * d - 1 - ζ) * b ≤ vX + vY ∧ (vY < ζ * b → (2 * d - 1 - 2 * ζ) * b ≤ vX) := by
  have h1 : (2 * d - 1 - ζ) * b ≤ vX + vY := by linarith
  refine ⟨h1, fun h => ?_⟩
  linarith

/-- The step `d_{i+1} = 2d_i - 1 - 4ζ` (l.826-828): Lemma 4 with loss `ζ` gives
`(1-ζ)(2d_i - 1 - 2ζ)b ≥ d_{i+1} b`. -/
theorem d_step (P : CapPar) (hζ : 0 ≤ P.ζ) (i : ℕ) (hd : P.d i ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    P.d (i + 1) = 2 * P.d i - 1 - 4 * P.ζ ∧
    P.d (i + 1) * b ≤ (1 - P.ζ) * ((2 * P.d i - 1 - 2 * P.ζ) * b) := by
  have e : P.d (i + 1) = 2 * P.d i - 1 - 4 * P.ζ := by
    unfold CapPar.d; rw [pow_succ]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : (2 * P.d i - 1 - 4 * P.ζ) ≤ (1 - P.ζ) * (2 * P.d i - 1 - 2 * P.ζ) := by nlinarith
  calc (2 * P.d i - 1 - 4 * P.ζ) * b ≤ (1 - P.ζ) * (2 * P.d i - 1 - 2 * P.ζ) * b :=
        mul_le_mul_of_nonneg_right h1 hb
    _ = _ := by ring

/-- The hypothesis `v ≥ κ·cap` of Lemma 4 at its two uses: in §5.1 with cap `(K+10)b`,
`κ = s₀/(4(K+10))` and energy `≥ s₀b/3` (l.764-766); in §5.2 with cap `b`, `κ = 1/8` and energy
`≥ (2d_i - 1 - 2ζ)b`, `d_i ≥ 9/10`, `ζ ≤ 1/40` (l.819-821). -/
theorem lemma4_calls {b s0 K ζ d v : ℝ} (hb : 0 ≤ b) (hK : 0 < K + 10) :
    (s0 * b / 3 ≤ v → 0 ≤ s0 → s0 / (4 * (K + 10)) * ((K + 10) * b) ≤ v) ∧
    ((2 * d - 1 - 2 * ζ) * b ≤ v → 9 / 10 ≤ d → ζ ≤ 1 / 40 → 1 / 8 * b ≤ v) := by
  constructor
  · intro h hs0
    have e : s0 / (4 * (K + 10)) * ((K + 10) * b) = s0 * b / 4 := by field_simp
    rw [e]
    have : 0 ≤ s0 * b := mul_nonneg hs0 hb
    linarith
  · intro h hd hζ
    have : 1 / 8 * b ≤ (2 * d - 1 - 2 * ζ) * b := mul_le_mul_of_nonneg_right (by linarith) hb
    linarith

end LeanProofs.E142.RepeatedSmoothing
