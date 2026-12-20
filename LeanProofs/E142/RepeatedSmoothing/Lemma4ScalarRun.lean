import LeanProofs.Common.IterScalar
import LeanProofs.E142.RepeatedSmoothing.Lemma4ScalarChoice
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# repeated-smoothing, Lemma 4: the two step relations and what one step does

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 447-463 (`Coarse`: "Reaching a small
gap") and lines 465-545 (`Fine`: "A choice by consecutive moments"). The constructors allow exactly the
transitions the text allows: nature supplies any `SiftData`, the proof picks the moment and the side by the
rule of the part. `Coarse.facts` and `Fine.facts` are the per-step claims of the text.
-/

namespace LeanProofs.E142.RepeatedSmoothing

/-- The constants of the proof of Lemma 4: `C9, Cw` from eq. (9) (absolute), the loss `η` of the statement,
`ξ` and `T` chosen in the proof, `ϑ = 1 + τ`, and `G = (log L)^{-2}`. -/
structure L4Par where
  C9 : ℝ
  Cw : ℝ
  η : ℝ
  ξ : ℝ
  T : ℝ
  ϑ : ℝ
  G : ℝ

/-- The inequalities between the constants that the proof asks for ("choose `ξ`", "take `T` so large that",
"`L` large"). `Lemma4ScalarConstants.lean` shows they can be met in the order of the statement. -/
structure L4Cond (P : L4Par) : Prop where
  C9_nonneg : 0 ≤ P.C9
  Cw_nonneg : 0 ≤ P.Cw
  η_pos : 0 < P.η
  η_le : P.η ≤ 1
  ξ_pos : 0 < P.ξ
  ξ_le : P.ξ ≤ 1 / 20
  T_ge : 1 ≤ P.T
  hw : ∀ x, P.T < x → P.Cw * Real.log (2 + x) ≤ min P.ξ (Lam P.ϑ / (24 * Xi P.ϑ)) * x
  ϑ_gt : 1 < P.ϑ
  G_pos : 0 < P.G
  G_le : P.G ≤ GStar P.ϑ
  hT8 : 3600 ≤ P.η * P.T * Lam P.ϑ
  hGh : 50 * P.G / P.η + Real.sqrt (50 * P.G / P.η) * (2 + Xi P.ϑ) ≤ Lam P.ϑ / 2

/-- The part of `L4Cond` that Part 1 uses (it is also all that Step 2 of Lemma 2.4 of replica-permutation
uses). -/
structure CoarseCond (P : L4Par) : Prop where
  C9_nonneg : 0 ≤ P.C9
  Cw_nonneg : 0 ≤ P.Cw
  ξ_pos : 0 < P.ξ
  ξ_le : P.ξ ≤ 1 / 20
  T_ge : 1 ≤ P.T
  hw : ∀ x, P.T < x → P.Cw * Real.log (2 + x) ≤ P.ξ * x
  G_pos : 0 < P.G

theorem L4Cond.coarse {P : L4Par} (hC : L4Cond P) : CoarseCond P where
  C9_nonneg := hC.C9_nonneg
  Cw_nonneg := hC.Cw_nonneg
  ξ_pos := hC.ξ_pos
  ξ_le := hC.ξ_le
  T_ge := hC.T_ge
  hw := fun x hx => (hC.hw x hx).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [hC.T_ge]))
  G_pos := hC.G_pos

/-- The moment of Part 1: `p = ⌈4m/(ξt)⌉` (l.449). -/
noncomputable def pCoarse (P : L4Par) (s : L4State) : ℕ := ⌈4 * s.m / (P.ξ * s.t)⌉₊

/-- **Part 1** (l.447-453), one step from a state with `t > T` and `t/a > G/2`: `p = ⌈4m/(ξt)⌉`; choose `Y`
if `t_Y ≤ (1-ξ)t`, otherwise `X`; the new budget is raised to at least the old one. -/
inductive Coarse (P : L4Par) : L4State → L4State → Prop
  | Y (s : L4State) (d : SiftData P.C9 P.Cw s) (hT : P.T < s.t) (hG : P.G / 2 * s.a < s.t)
      (hY : s.a - d.vY (pCoarse P s) ≤ (1 - P.ξ) * s.t) :
      Coarse P s (d.stY (pCoarse P s) (max s.m (d.mY (pCoarse P s))))
  | X (s : L4State) (d : SiftData P.C9 P.Cw s) (hT : P.T < s.t) (hG : P.G / 2 * s.a < s.t)
      (hY : ¬ (s.a - d.vY (pCoarse P s) ≤ (1 - P.ξ) * s.t)) :
      Coarse P s (d.stX (pCoarse P s) (max s.m (d.mX (pCoarse P s))))

/-- **Part 2** (l.465-476), one step from a state with `t > T`, `λ < G`, at which the second exit does not
apply (`m > ηa/100`): any moment `1 ≤ p ≤ p_max` and side satisfying (14), with the actual budget (7). -/
inductive Fine (P : L4Par) : L4State → L4State → Prop
  | X (s : L4State) (d : SiftData P.C9 P.Cw s) (p : ℕ) (hT : P.T < s.t) (hG : s.t < P.G * s.a)
      (hE : P.η * s.a / 100 < s.m) (hp : 1 ≤ p)
      (hpm : (p : ℝ) * (s.t / (2 * s.m)) ≤ Xi P.ϑ - 1 - Lam P.ϑ / 3)
      (h14 : Good14 P.ϑ P.G (cStar P.ϑ) s (d.stX p (d.mX p))) : Fine P s (d.stX p (d.mX p))
  | Y (s : L4State) (d : SiftData P.C9 P.Cw s) (p : ℕ) (hT : P.T < s.t) (hG : s.t < P.G * s.a)
      (hE : P.η * s.a / 100 < s.m) (hp : 1 ≤ p)
      (hpm : (p : ℝ) * (s.t / (2 * s.m)) ≤ Xi P.ϑ - 1 - Lam P.ϑ / 3)
      (h14 : Good14 P.ϑ P.G (cStar P.ϑ) s (d.stY p (d.mY p))) : Fine P s (d.stY p (d.mY p))

/-- `μ = 5ξ/(1-4ξ)`: the quantity `v - μ t` does not decrease in Part 1 (this is the paper's "cumulative
decrease is at most `5ξ a_in/(1-4ξ)`", l.458-459). -/
noncomputable def muC (ξ : ℝ) : ℝ := 5 * ξ / (1 - 4 * ξ)

/-- The factor by which one step of Part 1 can raise the budget ("`O_ξ(m)`", l.451). `Ca` bounds `t/m`. -/
noncomputable def K1c (P : L4Par) (Ca : ℝ) : ℝ := 20 + 8 / P.ξ + 4 * P.C9 / P.ξ + 2 * Ca + P.C9

/-- The factor by which one step of Part 2 can raise the budget ("`m_X, m_Y ≪ m`", l.556). -/
noncomputable def K2c (P : L4Par) : ℝ := 8 + 2 * Xi P.ϑ * (2 + P.C9)

theorem l4_log_two_le_one : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith

theorem l4_one_le_log_four : 1 ≤ Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9; linarith

theorem l4_log_eight : Real.log 8 = Real.log 4 + Real.log 2 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

theorem l4_log_eight_le : Real.log 8 ≤ 7 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith

namespace SiftData

variable {C9 Cw : ℝ} {s : L4State} (d : SiftData C9 Cw s)

/-- `p Δ_p ≤ A_p` (concavity and `A_0 = 0`; l.268, "`Δ_p ≤ A_p/p`"). -/
theorem mul_delta_le (p : ℕ) : ((p : ℝ) + 1) * (d.A (p + 1) - d.A p) ≤ d.A (p + 1) := by
  induction p with
  | zero => simp [d.A_zero]
  | succ p ih =>
    have h := d.A_concave p
    have hp : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left h hp
    push_cast
    linarith

theorem w_le_mul {T ε : ℝ} (hCw : 0 ≤ Cw) (hT0 : 0 ≤ T)
    (hT : ∀ x, T < x → Cw * Real.log (2 + x) ≤ ε * x) (ht : T < s.t) : d.w ≤ ε * s.t := by
  have h1 : min d.b (s.a - s.v) ≤ s.t := min_le_right _ _
  have h2 : 0 < min d.b (s.a - s.v) :=
    lt_min (by linarith [d.one_le_b]) (by unfold L4State.t at ht; linarith)
  have h3 : Real.log (2 + min d.b (s.a - s.v)) ≤ Real.log (2 + s.t) :=
    Real.log_le_log (by linarith) (by linarith)
  exact (d.w_le.trans (mul_le_mul_of_nonneg_left h3 hCw)).trans (hT _ ht)

/-- The second inequality of (13): `t_X + t_Y ≤ t + 2Δ_p + 2w`. -/
theorem gap_sum {p : ℕ} (hp : 1 ≤ p) :
    (d.aX - d.vX p) + (s.a - d.vY p) ≤ s.t + 2 * (d.A p - d.A (p - 1)) + 2 * d.w := by
  have h1 := d.pair p hp; have h2 := d.shell_lo; have h3 := d.log16_le_w
  unfold aX L4State.t; linarith

end SiftData

/-- What the sift gives at the moment of Part 1 (l.449-452): `Δ_p ≤ ξt/2`, hence `t_X + t_Y ≤ (1+3ξ)t`,
and both costs are `O_ξ(m)`. -/
theorem SiftData.coarse {P : L4Par} {s : L4State} (d : SiftData P.C9 P.Cw s) (hC : CoarseCond P) {Ca : ℝ}
    (hT : P.T < s.t) (hm : 1 ≤ s.m) (hCa : s.t ≤ Ca * s.m) :
    1 ≤ pCoarse P s ∧ d.w ≤ P.ξ * s.t ∧
    (d.aX - d.vX (pCoarse P s)) + (s.a - d.vY (pCoarse P s)) ≤ (1 + 3 * P.ξ) * s.t ∧
    d.mX (pCoarse P s) ≤ K1c P Ca * s.m ∧ d.mY (pCoarse P s) ≤ K1c P Ca * s.m := by
  have hξ := hC.ξ_pos
  have ht1 : 1 ≤ s.t := by linarith [hC.T_ge]
  have ht0 : 0 < s.t := by linarith
  have hm0 : 0 < s.m := by linarith
  have hCa0 : 0 ≤ Ca := by
    by_contra hneg; push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hm0
    linarith
  have hx : 0 < 4 * s.m / (P.ξ * s.t) := by positivity
  have hp1 : 1 ≤ pCoarse P s := Nat.ceil_pos.2 hx
  have hpge : 4 * s.m / (P.ξ * s.t) ≤ (pCoarse P s : ℝ) := Nat.le_ceil _
  have hplt : (pCoarse P s : ℝ) < 4 * s.m / (P.ξ * s.t) + 1 := Nat.ceil_lt_add_one hx.le
  have hw : d.w ≤ P.ξ * s.t := d.w_le_mul hC.Cw_nonneg (by linarith [hC.T_ge]) hC.hw hT
  generalize pCoarse P s = p at hp1 hpge hplt ⊢
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
  have hpξ : 4 * s.m ≤ p * (P.ξ * s.t) := by rwa [div_le_iff₀ (by positivity)] at hpge
  have hΔ : d.A p - d.A (p - 1) ≤ P.ξ * s.t / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have h1 := d.mul_delta_le k
    have h2 := d.A_le (k + 1) (by omega)
    have h3 := l4_log_two_le_one
    simp only [Nat.add_sub_cancel]
    push_cast at hpξ hppos
    have h4 : ((k : ℝ) + 1) * (d.A (k + 1) - d.A k) ≤ ((k : ℝ) + 1) * (P.ξ * s.t / 2) := by linarith
    exact le_of_mul_le_mul_left h4 hppos
  have hq1 : 4 * s.m / (P.ξ * s.t) ≤ 4 * s.m / P.ξ := by
    rw [← div_div]; exact div_le_self (by positivity) ht1
  have hqt : 4 * s.m / (P.ξ * s.t) * s.t = 4 * s.m / P.ξ := by field_simp
  have h7 := l4_log_eight_le
  have h8 := l4_log_eight
  have hA := d.A_le p hp1
  have hC9 := hC.C9_nonneg
  refine ⟨hp1, hw, ?_, ?_, ?_⟩
  · have := d.gap_sum hp1; linarith
  · -- `m_X`
    have hab : s.a - d.b ≤ s.t + P.C9 := by have := d.v_le_b; unfold L4State.t; linarith
    have hab0 : 0 ≤ s.a - d.b := by linarith [d.b_le_a]
    have e1 : (p : ℝ) * (s.a - d.b) ≤ (4 * s.m / (P.ξ * s.t) + 1) * (s.t + P.C9) :=
      mul_le_mul hplt.le hab hab0 (by positivity)
    have e2 : 4 * s.m / (P.ξ * s.t) * P.C9 ≤ 4 * s.m / P.ξ * P.C9 :=
      mul_le_mul_of_nonneg_right hq1 hC9
    have e3 : P.C9 ≤ P.C9 * s.m := le_mul_of_one_le_right hC9 hm
    have e4 : 0 ≤ 4 * s.m / P.ξ := by positivity
    have e5 : 0 ≤ Ca * s.m := by positivity
    have e6 : 0 ≤ 4 * s.m / P.ξ * P.C9 := by positivity
    unfold SiftData.mX K1c
    have expand : (4 * s.m / (P.ξ * s.t) + 1) * (s.t + P.C9)
        = 4 * s.m / (P.ξ * s.t) * s.t + 4 * s.m / (P.ξ * s.t) * P.C9 + s.t + P.C9 := by ring
    have expand2 : (20 + 8 / P.ξ + 4 * P.C9 / P.ξ + 2 * Ca + P.C9) * s.m
        = 20 * s.m + 2 * (4 * s.m / P.ξ) + 4 * s.m / P.ξ * P.C9 + 2 * (Ca * s.m) + P.C9 * s.m := by ring
    rw [expand2]
    linarith
  · -- `m_Y`
    have hUb : d.U - d.b ≤ 2 * s.t := by
      have h1 := d.shell_lo; have h2 := d.b_le_a
      have h3 : P.ξ * s.t ≤ s.t := by nlinarith [hC.ξ_le]
      unfold L4State.t at *; linarith
    have hUb0 : 0 ≤ d.U - d.b := by linarith [d.b_le_U]
    have e1 : (p : ℝ) * (d.U - d.b) ≤ (4 * s.m / (P.ξ * s.t) + 1) * (2 * s.t) :=
      mul_le_mul hplt.le hUb hUb0 (by positivity)
    have e3 : 0 ≤ P.C9 * s.m := by positivity
    have e4 : 0 ≤ 4 * s.m / P.ξ := by positivity
    have e5 : 0 ≤ Ca * s.m := by positivity
    have e6 : 0 ≤ 4 * s.m / P.ξ * P.C9 := by positivity
    unfold SiftData.mY K1c
    have expand : (4 * s.m / (P.ξ * s.t) + 1) * (2 * s.t)
        = 2 * (4 * s.m / (P.ξ * s.t) * s.t) + 2 * s.t := by ring
    have expand2 : (20 + 8 / P.ξ + 4 * P.C9 / P.ξ + 2 * Ca + P.C9) * s.m
        = 20 * s.m + 2 * (4 * s.m / P.ξ) + 4 * s.m / P.ξ * P.C9 + 2 * (Ca * s.m) + P.C9 * s.m := by ring
    rw [expand2]
    linarith

theorem muC_spec {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ 1 / 20) : 0 ≤ muC ξ ∧ muC ξ * (1 - 4 * ξ) = 5 * ξ := by
  have : 0 < 1 - 4 * ξ := by linarith
  refine ⟨by unfold muC; positivity, by unfold muC; rw [div_mul_cancel₀ _ this.ne']⟩

theorem K1c_ge {P : L4Par} (hC : CoarseCond P) {Ca : ℝ} (hCa : 0 ≤ Ca) : 1 ≤ K1c P Ca := by
  have := hC.ξ_pos; have := hC.C9_nonneg
  have h1 : 0 ≤ 8 / P.ξ := by positivity
  have h2 : 0 ≤ 4 * P.C9 / P.ξ := by positivity
  unfold K1c; linarith

/-- **One step of Part 1** (l.449-457): the cap does not increase, the gap shrinks by `1 - ξ`, the quantity
`v - μt` does not decrease, the budget grows by at most the factor `K1c`, and the index and the host
counter grow by at most one. -/
theorem Coarse.facts {P : L4Par} (hC : CoarseCond P) {Ca : ℝ} {s s' : L4State} (h : Coarse P s s')
    (hm : 1 ≤ s.m) (hCa : s.t ≤ Ca * s.m) :
    s'.a ≤ s.a ∧ 0 ≤ s'.t ∧ s'.t ≤ (1 - P.ξ) * s.t ∧
    s.v - muC P.ξ * s.t ≤ s'.v - muC P.ξ * s'.t ∧
    s.m ≤ s'.m ∧ s'.m ≤ K1c P Ca * s.m ∧ s'.idx ≤ s.idx + 1 ∧ s'.host ≤ s.host + 1 ∧
    P.T < s.t ∧ P.G / 2 * s.a < s.t := by
  obtain ⟨hμ0, hμ⟩ := muC_spec hC.ξ_pos hC.ξ_le
  have hξ := hC.ξ_pos
  have hξ1 := hC.ξ_le
  have hCa0 : 0 ≤ Ca := by
    by_contra hneg; push_neg at hneg
    have h1 := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < s.m)
    cases h <;> linarith [hC.T_ge]
  have hK := K1c_ge hC hCa0
  have hmK : s.m ≤ K1c P Ca * s.m := le_mul_of_one_le_left (by linarith) hK
  cases h with
  | Y d hT hG hY =>
    obtain ⟨hp1, hw, hsum, hmX, hmY⟩ := d.coarse hC hT hm hCa
    have hvY := d.vY_le _ hp1
    have ht0 : 0 < s.t := by linarith [hC.T_ge]
    have e : 0 ≤ (1 + muC P.ξ) * (s.t - (s.a - d.vY (pCoarse P s))) :=
      mul_nonneg (by linarith) (by nlinarith)
    refine ⟨le_rfl, ?_, hY, ?_, le_max_left _ _, max_le hmK hmY, le_rfl, by simp [SiftData.stY], hT, hG⟩
    · simp only [SiftData.stY, L4State.t]; linarith
    · simp only [SiftData.stY, L4State.t] at *; linarith
  | X d hT hG hY =>
    obtain ⟨hp1, hw, hsum, hmX, hmY⟩ := d.coarse hC hT hm hCa
    have hvX := d.vX_le _ hp1
    have ht0 : 0 < s.t := by linarith [hC.T_ge]
    push_neg at hY
    have htX : d.aX - d.vX (pCoarse P s) < 4 * P.ξ * s.t := by linarith
    have h1 := d.shell_lo; have h2 := d.shell_hi
    have e : muC P.ξ * (4 * P.ξ * s.t - (d.aX - d.vX (pCoarse P s))) ≥ 0 :=
      mul_nonneg hμ0 (by linarith)
    have e2 : muC P.ξ * (1 - 4 * P.ξ) * s.t = 5 * P.ξ * s.t := by rw [hμ]
    have e3 : 4 * P.ξ * s.t ≤ (1 - P.ξ) * s.t := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, le_max_left _ _, max_le hmK hmX, by simp [SiftData.stX], le_rfl, hT, hG⟩
    · simp only [SiftData.stX, SiftData.aX, L4State.t] at *; linarith
    · simp only [SiftData.stX, SiftData.aX, L4State.t] at *; linarith
    · simp only [SiftData.stX, SiftData.aX, L4State.t] at *; linarith
    · simp only [SiftData.stX, SiftData.aX, L4State.t] at *; linarith

end LeanProofs.E142.RepeatedSmoothing
