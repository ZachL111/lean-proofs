import LeanProofs.E142.RepeatedSmoothing.Section6Count
import LeanProofs.E142.RepeatedSmoothing.Section6Unbalance
import LeanProofs.E142.RepeatedSmoothing.Section6SiftMain

/-!
# repeated-smoothing, Section 6: the branch where the count test fails (lines 899-954)

Chains T1c (eq. (27)), T1d, T1e and T1f for the Bohr sets of the paper:
`B_end = V(Γ, r_e)`, `B_mid = (B_end)_{s₂}`, `B_dbl = 2·B_mid = V(χ(·/2), s₂ r_e)`,
`V = (B_dbl)_{s₃}` with `s₂ ≤ c_loc/(2d)`, `s₃ ≤ c_loc/d`, all regular; `C_mid = 2·Q`.
The output is the set `X` of (17).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- From the failed count test to (17) (lines 899-954). -/
theorem failed_test_branch (hG : Odd (Fintype.card G)) {Γ : Finset (AddChar G ℂ)} (hΓ : Γ.Nonempty)
    {re s₂ s₃ : ℝ} (hre : 0 < re) (hrege : IsRegular Γ re) (hs₂ : 0 < s₂)
    (hs₂' : s₂ ≤ cloc / (2 * Γ.card)) (hregm : IsRegular Γ (s₂ * re))
    (hs₃ : 0 < s₃) (hs₃' : s₃ ≤ cloc / Γ.card)
    (hregV : IsRegular (halfChars hG Γ) (s₃ * (s₂ * re)))
    {P Q : Finset G} (hPne : P.Nonempty) (hP : P ⊆ bohr Γ re) (hQne : Q.Nonempty)
    (hQ : Q ⊆ bohr Γ (s₂ * re))
    {p : ℕ} (hp : 4 ≤ p) (hpe : Even p)
    (hγ : (2 / 3 : ℝ) ^ p ≤ (Q.card : ℝ) / (bohr Γ (s₂ * re)).card)
    (htest : beta (bohr Γ re) * 𝔼 x, conv (mu P) (mu P) x * mu (Q.image (2 • ·)) x < 1 / 2) :
    ∃ X ⊆ bohr (halfChars hG Γ) (s₃ * (s₂ * re)), X.Nonempty ∧
      ((bohr (halfChars hG Γ) (s₃ * (s₂ * re))).card : ℝ) ≤
        4 * (beta P / beta (bohr Γ re))⁻¹ ^ (max (6 * p) 1024) * X.card ∧
      1 + (2 : ℝ)⁻¹ ^ 7 < beta (bohr Γ re) * l2sq (conv (mu P) (mu X)) := by
  have hd0 : (0 : ℝ) < Γ.card := by exact_mod_cast hΓ.card_pos
  have hc := cloc_pos
  have hcl := cloc_le
  set Γ₂ := halfChars hG Γ with hΓ₂
  have hd₂ : (Γ₂.card : ℝ) = Γ.card := by rw [hΓ₂, card_halfChars]
  set rm := s₂ * re with hrm
  have hrm0 : 0 < rm := mul_pos hs₂ hre
  set Bd := bohr Γ₂ rm with hBd
  set V := bohr Γ₂ (s₃ * rm) with hV
  set Bp := bohr Γ₂ ((1 + 2 * cloc / Γ.card) * rm) with hBp
  set Tp := bohr Γ ((1 + cloc / Γ.card) * re) with hTp
  set F : G → ℝ := fun y => mu P y - mu Tp y with hF
  set β := beta (bohr Γ re) with hβdef
  have hβ : 0 < β := beta_pos (hPne.mono hP)
  set C := Q.image (2 • · : G → G) with hCdef
  have hCne : C.Nonempty := hQne.image _
  have hcd : cloc / (Γ.card : ℝ) ≤ 1 / 200 := by
    rw [div_le_iff₀ hd0]; nlinarith [show (1 : ℝ) ≤ Γ.card by exact_mod_cast hΓ.card_pos]
  have e2 : cloc / (2 * (Γ.card : ℝ)) = cloc / Γ.card / 2 := by rw [div_div, mul_comm]
  rw [e2] at hs₂'
  have hs₂c : 2 * s₂ ≤ cloc / Γ.card := by linarith
  -- `C ⊆ B_dbl ⊆ (B_end)_{c/d}`
  have hCB : C ⊆ Bd := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    rw [hBd, bohr_halfChars hG Γ rm]
    exact mem_image_of_mem _ (hQ hq)
  have hBd_sub : ∀ x ∈ Bd, x ∈ bohr Γ (cloc / Γ.card * re) := by
    intro x hx
    refine bohr_mono Γ ?_ (mem_bohr_two_of_mem_halfChars hG hx)
    rw [hrm]; nlinarith
  -- T1d
  have hγ' : (2 / 3 : ℝ) ^ p ≤ (C.card : ℝ) / Bd.card := by
    rw [hCdef, card_image_two_nsmul hG, hBd, card_bohr_halfChars]; exact hγ
  have h27 : ∀ x ∈ C, β * conv F F x ≤ β * conv (mu P) (mu P) x - β / beta Tp :=
    fun x hx => (eq27 hΓ hre hPne hP (hBd_sub x (hCB hx))).1
  have hsupp : ∀ x ∈ Bd, ∀ z, corr (mu V) (mu V) z ≠ 0 → x - z ∈ Bp := by
    intro x hx z hz
    have hz' := mem_bohr_of_corr_mu_ne_zero hz
    refine bohr_mono Γ₂ ?_ (sub_mem_bohr hx hz')
    have : s₃ * 2 ≤ 2 * cloc / Γ.card := by rw [mul_div_assoc]; linarith
    nlinarith
  have hcard : (Bp.card : ℝ) ≤ 2 * Bd.card := by
    refine card_bohr_one_add_le_two hrm0.le ((isRegular_halfChars_iff hG Γ rm).2 hregm)
      (by positivity) ?_
    rw [hd₂, div_le_div_iff₀ hd0 (by positivity)]; nlinarith
  have hVne : V.Nonempty := bohr_nonempty Γ₂ (mul_pos hs₃ hrm0).le
  have hκ : 1 - sig ≤ β / beta Tp := kappa_ge hΓ hre hrege
  have hT1d := holder_positivity hβ hκ hCne hCB hp hpe hγ' htest h27 hVne hsupp hcard
  -- T1e
  have hrange : ∀ x, corr (mu V) (mu V) x ≠ 0 →
      0 ≤ 1 + β * corr F F x ∧ 1 + β * corr F F x ≤ β * corr (mu P) (mu P) x + sig := by
    intro x hx
    have hx2 := mem_bohr_two_of_mem_halfChars hG (mem_bohr_of_corr_mu_ne_zero hx)
    have hx3 : x ∈ bohr Γ (cloc / Γ.card * re) := by
      refine bohr_mono Γ ?_ hx2
      have h1 : s₃ * s₂ ≤ cloc / Γ.card * (cloc / Γ.card / 2) := by
        apply mul_le_mul hs₃' (by linarith) hs₂.le (by positivity)
      have h2 : cloc / Γ.card * (cloc / Γ.card / 2) * 4 ≤ cloc / Γ.card := by nlinarith
      rw [hrm]; nlinarith
    obtain ⟨-, h2, h3⟩ := eq27 hΓ hre hPne hP hx3
    have hD : 0 ≤ β * corr (mu P) (mu P) x :=
      mul_nonneg hβ.le (corr_nonneg (mu_nonneg _) (mu_nonneg _) x)
    constructor
    · nlinarith [sq_nonneg (1 - β / beta Tp)]
    · linarith
  have hT1e := unbalancing hVne hβ.le (fun x => mul_nonneg hβ.le
    (corr_nonneg (mu_nonneg _) (mu_nonneg _) x)) (by omega : 1 ≤ p) hT1d hrange
  -- the `ℓ`-th moment, `ℓ = max(6p, 1024)`
  have hρ1 : 𝔼 x, corr (mu V) (mu V) x = 1 := (isDensity_corr (isDensity_mu hVne) (isDensity_mu hVne)).2
  have hmono := moment_pow_mono (w := corr (mu V) (mu V)) (f := fun x => β * corr (mu P) (mu P) x)
    (fun x => corr_nonneg (mu_nonneg _) (mu_nonneg _) x) hρ1
    (fun x => mul_nonneg hβ.le (corr_nonneg (mu_nonneg _) (mu_nonneg _) x)) (by norm_num)
    (by omega : 0 < 6 * p) (le_max_left (6 * p) 1024) hT1e
  -- T1f
  exact sift_17 hVne hPne hβ (le_max_right _ _) hmono

end LeanProofs.E142.RepeatedSmoothing
