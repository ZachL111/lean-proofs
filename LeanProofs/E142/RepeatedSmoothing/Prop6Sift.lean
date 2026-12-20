import LeanProofs.E142.RepeatedSmoothing.Prop6Defs
import LeanProofs.E142.RepeatedSmoothing.Lemma4Step
import LeanProofs.Common.BohrRegular

/-!
# repeated-smoothing, Proposition 6: one use of Lemma 3

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`. Proposition 6 uses Lemma 3 three times
(lines 729, 756, 791), each time with a moment `p = ⌈100 m/(σ b)⌉` and with the consequences of eq. (6):
`Δ_p ≤ σ b/50` and costs `log 4 + A_p + p(cap - target) ≤ log 8 + m + (100m/(σb) + 1)(cap - target)`.
`p6_sift` is that use, with `ε = σ b/100`: it chooses the regular dilate `V_* ≺_ω V`, the moment
`p = ⌈m/ε⌉`, and returns the two densities of `lemma_3` with these bounds.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem p6_log_eight : Real.log 8 = Real.log 4 + Real.log 2 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

theorem p6_sift (hodd : Odd (Fintype.card G)) {L : ℝ} (hL : 1 ≤ L) {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hV : IsBohrPresentation Γ ρ) (hreg : IsRegular Γ ρ) {q : G → ℝ} {m : ℝ} {ι : ℕ}
    (hq : IsDensity q) (hc : HasPointCost q Γ ρ L m ι) (hm : 1 ≤ m) (hι : (ι : ℝ) ≤ L)
    {β a aₕ b : ℝ} {f h : G → ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hf : IsSubdensity f)
    (hh : IsSubdensity h) (hfa : ∀ x, β * f x ≤ Real.exp a) (hha : ∀ x, β * h x ≤ Real.exp aₕ)
    (hb : Real.exp b ≤ β * 𝔼 x, conv f q x * h x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℝ) (X Y : G → ℝ) (mX mY Δ : ℝ), omega Γ.card L / 2 ≤ s ∧ s ≤ omega Γ.card L ∧
      IsBohrPresentation Γ (s * ρ) ∧ IsRegular Γ (s * ρ) ∧ IsDensity X ∧ IsDensity Y ∧
      HasPointCost X Γ (s * ρ) L mX 0 ∧ HasPointCost Y Γ ρ L mY (ι + 1) ∧ 1 ≤ mX ∧ 1 ≤ mY ∧
      (∀ c, a - b ≤ c → 0 ≤ c → mX ≤ Real.log 8 + m + (m / ε + 1) * c) ∧
      (∀ c, aₕ - b ≤ c → 0 ≤ c → mY ≤ Real.log 8 + m + (m / ε + 1) * c) ∧
      Δ ≤ 2 * ε ∧ Real.exp (b - Δ) / 4 ≤ β * 𝔼 x, conv f Y x * conv h X x := by
  classical
  have hd : 0 < Γ.card := hV.1.card_pos
  have hd1 : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hd
  have hρ := hV.2.1
  have hω : 0 < omega Γ.card L := omega_pos hd (by linarith)
  have hω1 : omega Γ.card L ≤ 1 := by
    unfold omega
    apply inv_le_one_of_one_le₀
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    nlinarith
  obtain ⟨s, hs1, hs2, hsreg⟩ := exists_isRegular_dilate (Γ := Γ) hρ hω
  have hs0 : 0 < s := by linarith
  have hSne : (bohr Γ (s * ρ)).Nonempty := bohr_nonempty Γ (by positivity)
  have hw0 : ∀ z, 0 ≤ siftWeight Γ ρ L ι s z := corr_nonneg (mu_nonneg _) (mu_nonneg _)
  have hw1 : 𝔼 z, siftWeight Γ ρ L ι s z = 1 := by
    rw [siftWeight, expect_corr, expect_mu hSne, expect_mu (hostPlus_nonempty hρ.le), one_mul]
  have hqw := le_two_exp_mul_siftWeight hV hreg hc hL hι hs1 hs2
  have hJ0 : ∀ z, 0 ≤ siftJ β f h z := siftJ_nonneg hβ.le hf.1 hh.1
  have hb' : Real.exp b ≤ 𝔼 z, q z * siftJ β f h z := by
    rw [expect_mul_siftJ]; exact hb
  obtain ⟨_, _, _, _, hAle, hΔle⟩ := eq6_core hw0 hw1 hJ0 hq hqw hb' hm
  have hmε : 0 < m / ε := by positivity
  set p : ℕ := ⌈m / ε⌉₊ with hp
  have hp1 : 1 ≤ p := Nat.ceil_pos.2 hmε
  have hpge : m / ε ≤ (p : ℝ) := Nat.le_ceil _
  have hple : (p : ℝ) ≤ m / ε + 1 := (Nat.ceil_lt_add_one hmε.le).le
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
  obtain ⟨X, Y, hXd, hYd, hXc, hYc, _, _, hX1, hY1, hXY⟩ :=
    lemma_3 G hodd L Γ ρ hV hreg q m ι hq hc hm hι β a aₕ b f h hβ hβ1 hf hh hfa hha hb
      s hs1 hs2 hsreg p hp1
  have hA := hAle p
  have hcost : ∀ t c : ℝ, t ≤ c → 0 ≤ c →
      Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * t
        ≤ Real.log 8 + m + (m / ε + 1) * c := by
    intro t c htc hc0
    have h1 : (p : ℝ) * t ≤ p * c := mul_le_mul_of_nonneg_left htc hppos.le
    have h2 : (p : ℝ) * c ≤ (m / ε + 1) * c := mul_le_mul_of_nonneg_right hple hc0
    rw [p6_log_eight]; linarith
  refine ⟨s, X, Y, _, _, siftDelta (siftWeight Γ ρ L ι s) (siftJ β f h) b p, hs1, hs2,
    ⟨hV.1, by positivity, mul_le_one₀ (hs2.trans hω1) hρ.le hV.2.2⟩, hsreg, hXd, hYd, hXc, hYc,
    hX1, hY1, fun c h1 h2 => hcost _ c h1 h2, fun c h1 h2 => hcost _ c h1 h2, ?_, hXY⟩
  have hΔ := hΔle p hp1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hmp : m ≤ ε * p := by
    rw [div_le_iff₀ hε] at hpge; linarith
  calc siftDelta (siftWeight Γ ρ L ι s) (siftJ β f h) b p ≤ (m + Real.log 2) / p := hΔ
    _ ≤ 2 * ε := by
        rw [div_le_iff₀ hppos]; nlinarith

end LeanProofs.E142.RepeatedSmoothing
