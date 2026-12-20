import LeanProofs.Common.BohrRegular
import LeanProofs.E142.RepeatedSmoothing.SiftLemma3
import LeanProofs.E142.RepeatedSmoothing.Lemma4State

/-!
# repeated-smoothing, Lemma 4: one step (node L4c), the pieces

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 410-445.

* `shell_start`: "apply (9) with `η₀ = 1/2`, `B₀ = 1`, since the part below this threshold contributes at
  most `e`" (lines 411-412). Needs `e^v ≥ 2e`.
* `shell_weight_le_one`: `η_sh ≤ 1` (so `w = log(256/η_sh) ≥ log 16`, line 444), because a shell carries at
  most the whole energy.
* `cap_X`: `β' ‖h‖_∞ = H/D² = exp(2b - log H)` (line 425), as the cap `β' h ≤ e^{a_X}`.
* `inv11_X`: `(β/D²)‖h*θ‖₂² ≤ β‖f*q*θ‖₂² ≤ β‖f*θ‖₂²` (lines 426-430): table (12) keeps invariant (11).
* `pair_energy`: the first inequality of (13) from the pairing (8) and Cauchy-Schwarz (lines 434-443).
* `siftA_cost_ge`: `A_p + p(min(a, a_h) - b) ≥ 0` (line 319).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem l4_expect_mul_mul_self (β : ℝ) (g : G → ℝ) : 𝔼 x, g x * (β * g x) = β * l2sq g := by
  unfold l2sq; rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun x _ => by ring

omit [AddCommGroup G] in
/-- The hypothesis of the shell selection at `η₀ = 1/2`, `B₀ = 1`: the part of the energy below the
threshold `e` is at most `e 𝔼 g ≤ e`, which is at most half the energy when `v ≥ 1 + log 2`. -/
theorem shell_start {β v : ℝ} {g : G → ℝ} (hg : IsSubdensity g) (hv : Real.exp v = β * l2sq g)
    (hv2 : 1 + Real.log 2 ≤ v) :
    1 / 2 * Real.exp v ≤
      𝔼 x, g x * (β * g x) * (if Real.exp 1 ≤ β * g x then (1 : ℝ) else 0) := by
  have h1 : ∀ x, g x * (β * g x) - Real.exp 1 * g x ≤
      g x * (β * g x) * (if Real.exp 1 ≤ β * g x then (1 : ℝ) else 0) := by
    intro x
    have hgx := hg.1 x
    split_ifs with hx
    · nlinarith [Real.exp_pos 1]
    · rw [not_le] at hx; nlinarith
  have h2 := Finset.expect_le_expect (s := univ) fun x _ => h1 x
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, l4_expect_mul_mul_self, ← hv] at h2
  have h4 : Real.exp 1 * 𝔼 x, g x ≤ Real.exp 1 := by
    have := mul_le_mul_of_nonneg_left hg.2 (Real.exp_pos 1).le; linarith
  have h5 : 2 * Real.exp 1 ≤ Real.exp v := by
    calc 2 * Real.exp 1 = Real.exp (1 + Real.log 2) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
      _ ≤ Real.exp v := Real.exp_le_exp.2 hv2
  linarith

omit [AddCommGroup G] in
open scoped Classical in
/-- A shell carries at most the whole energy, so its weight `η_sh` is at most one. -/
theorem shell_weight_le_one {β v η : ℝ} {g : G → ℝ} {Sh : Finset G} (hβ : 0 ≤ β)
    (hg0 : ∀ x, 0 ≤ g x) (hv : Real.exp v = β * l2sq g)
    (h : η * Real.exp v ≤ 𝔼 x, g x * (β * g x) * (if x ∈ Sh then (1 : ℝ) else 0)) : η ≤ 1 := by
  have h1 : 𝔼 x, g x * (β * g x) * (if x ∈ Sh then (1 : ℝ) else 0) ≤ 𝔼 x, g x * (β * g x) :=
    Finset.expect_le_expect fun x _ => by
      have : 0 ≤ g x * (β * g x) := mul_nonneg (hg0 x) (mul_nonneg hβ (hg0 x))
      split_ifs <;> linarith
  rw [l4_expect_mul_mul_self, ← hv] at h1
  have := h.trans h1
  exact le_of_mul_le_mul_right (by linarith) (Real.exp_pos v)

/-- The cap of the `X` alternative of table (12): `(β/D²) μ_S ≤ exp(2b - log H)`, `H = β/β_S`,
`D = H e^{-b}`. -/
theorem cap_X {β b : ℝ} {Sh : Finset G} (hβ : 0 < β) (hSh : Sh.Nonempty) (x : G) :
    β / (β / beta Sh * Real.exp (-b)) ^ 2 * mu Sh x ≤ Real.exp (2 * b - Real.log (β / beta Sh)) := by
  have hbeta := beta_pos hSh
  have hH : 0 < β / beta Sh := by positivity
  have h1 : mu Sh x ≤ (beta Sh)⁻¹ := mu_le Sh x
  have h2 : Real.exp (2 * b - Real.log (β / beta Sh)) = Real.exp b ^ 2 / (β / beta Sh) := by
    rw [Real.exp_sub, Real.exp_log hH, ← Real.exp_nat_mul]; norm_num
  have hb := Real.exp_pos b
  rw [h2, Real.exp_neg]
  have e : β / (β / beta Sh * (Real.exp b)⁻¹) ^ 2 * (beta Sh)⁻¹ = Real.exp b ^ 2 / (β / beta Sh) := by
    field_simp
  calc β / (β / beta Sh * (Real.exp b)⁻¹) ^ 2 * mu Sh x
      ≤ β / (β / beta Sh * (Real.exp b)⁻¹) ^ 2 * (beta Sh)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := e

/-- Table (12) keeps invariant (11) in the `X` alternative (lines 426-430). -/
theorem inv11_X {β D : ℝ} {f q h θ : G → ℝ} (hβ : 0 ≤ β) (hD : 0 < D) (hq : IsDensity q)
    (hh0 : ∀ x, 0 ≤ h x) (hθ : ∀ x, 0 ≤ θ x) (hhD : ∀ x, h x ≤ D * conv f q x) :
    β / D ^ 2 * l2sq (conv h θ) ≤ β * l2sq (conv f θ) := by
  have h1 := l4_l2sq_conv_le_of_le (c := D) hh0 hθ hhD
  have h2 := l4_l2sq_conv_conv_le f hq θ
  have h3 : β / D ^ 2 * l2sq (conv h θ) ≤ β / D ^ 2 * (D ^ 2 * l2sq (conv (conv f q) θ)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : β / D ^ 2 * (D ^ 2 * l2sq (conv (conv f q) θ)) = β * l2sq (conv (conv f q) θ) := by
    field_simp
  rw [h4] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left h2 hβ)

/-- The first inequality of (13): from the pairing (8), `β 𝔼 (f*Y)(h*X) ≥ (1/4) exp(b - Δ_p)`, and
Cauchy-Schwarz, both new energies are positive and
`v_X + v_Y ≥ 2(b - log D) - 2Δ_p - log 16` (and `b - log D = a_X`). -/
theorem pair_energy {β D b Δ : ℝ} {f h X Y : G → ℝ} (hβ : 0 < β) (hD : 0 < D)
    (hp : Real.exp (b - Δ) / 4 ≤ β * 𝔼 x, conv f Y x * conv h X x) :
    0 < β * l2sq (conv f Y) ∧ 0 < β / D ^ 2 * l2sq (conv h X) ∧
    2 * (b - Real.log D) - 2 * Δ - Real.log 16 ≤
      Real.log (β / D ^ 2 * l2sq (conv h X)) + Real.log (β * l2sq (conv f Y)) := by
  have hexp : 0 < Real.exp (b - Δ) / 4 := by positivity
  have hEpos : 0 < 𝔼 x, conv f Y x * conv h X x := by
    by_contra hneg; rw [not_lt] at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hβ.le hneg
    linarith
  have hcs := l4_expect_mul_sq_le (conv f Y) (conv h X)
  have hY0 := l2sq_nonneg (conv f Y)
  have hX0 := l2sq_nonneg (conv h X)
  have hprod : 0 < l2sq (conv f Y) * l2sq (conv h X) := lt_of_lt_of_le (by positivity) hcs
  have hYpos : 0 < l2sq (conv f Y) := by
    rcases hY0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hprod; exact absurd hprod (lt_irrefl _)
    · exact h
  have hXpos : 0 < l2sq (conv h X) := by
    rcases hX0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hprod; exact absurd hprod (lt_irrefl _)
    · exact h
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← Real.log_mul (by positivity) (by positivity)]
  have h1 : Real.exp (b - Δ) / (4 * D) ≤ β * (𝔼 x, conv f Y x * conv h X x) / D := by
    rw [div_le_div_iff₀ (by positivity) hD]; nlinarith
  have h2 : (β * (𝔼 x, conv f Y x * conv h X x) / D) ^ 2
      ≤ β / D ^ 2 * l2sq (conv h X) * (β * l2sq (conv f Y)) := by
    have e1 : (β * (𝔼 x, conv f Y x * conv h X x) / D) ^ 2
        = β ^ 2 / D ^ 2 * (𝔼 x, conv f Y x * conv h X x) ^ 2 := by ring
    have e2 : β / D ^ 2 * l2sq (conv h X) * (β * l2sq (conv f Y))
        = β ^ 2 / D ^ 2 * (l2sq (conv f Y) * l2sq (conv h X)) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hlow := (pow_le_pow_left₀ (by positivity) h1 2).trans h2
  have hlog := Real.log_le_log (by positivity) hlow
  rw [Real.log_pow, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by norm_num) hD.ne'] at hlog
  have h16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  push_cast at hlog
  linarith

/-- "The stated costs are at least `log 4` since `J ≤ min(e^a, e^{a_h})`" (line 319), in the form the scalar
model uses: `A_p + p(min(a, a_h) - b) ≥ 0`. -/
theorem siftA_cost_ge {w J : G → ℝ} (hw : ∀ z, 0 ≤ w z) (hw1 : 𝔼 z, w z = 1) (hJ : ∀ z, 0 ≤ J z)
    {a U b : ℝ} (hJa : ∀ z, J z ≤ Real.exp a) (hJU : ∀ z, J z ≤ Real.exp U) (p : ℕ)
    (hM : 0 < siftMoment w J p) : 0 ≤ siftA w J b p + p * (min a U - b) := by
  unfold siftA
  have h1 := Real.log_le_log hM (siftMoment_le_exp hw hw1 hJ hJa p)
  have h2 := Real.log_le_log hM (siftMoment_le_exp hw hw1 hJ hJU p)
  rw [Real.log_exp] at h1 h2
  have h3 : Real.log (siftMoment w J p) ≤ p * min a U := by
    rcases min_choice a U with h | h <;> rw [h] <;> assumption
  have h4 : (p : ℝ) * (min a U - b) = p * min a U - p * b := by ring
  linarith

/-- "The point cost is an upper bound and can always be enlarged" (line 247). -/
theorem l4_hasPointCost_mono {q : G → ℝ} {Γ : Finset (AddChar G ℂ)} {ρ L m m' : ℝ} {ι : ℕ}
    (h : HasPointCost q Γ ρ L m ι) (hm : m ≤ m') : HasPointCost q Γ ρ L m' ι :=
  ⟨h.1, fun x => (h.2 x).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.2 hm) (Nat.cast_nonneg _))⟩

end LeanProofs.E142.RepeatedSmoothing
