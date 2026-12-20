import LeanProofs.E142.RepeatedSmoothing.Section6Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# repeated-smoothing, Section 6: the two outcomes of one step, and elementary bounds

`StepCount Γ r A`: the count (26) holds for `A` in some pair of hosts of rank `d` and radii at least
`(c_loc/(4d))² r` (line 984: "Both inner radii there are at least `(c_loc/(4d))² r`").

`StepIncrement K K' τ L Γ r A`: the increment (28): a regular Bohr set `C = V(Γ', r')` and a subset `A'` of a
translate of `A`, inside `C`, with relative density at least `e^g α`, `g ≥ 2^{-13}` ("bounded below by a
positive absolute constant"), `rk C ≤ d + K g L^{2+4τ}`, `log(r/r') ≤ K' log L log(2dL)`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The count (26) for `A` (line 897). -/
def StepCount (Γ : Finset (AddChar G ℂ)) (r : ℝ) (A : Finset G) : Prop :=
  ∃ r₁ r₂ : ℝ, (cloc / (4 * Γ.card)) ^ 2 * r ≤ r₁ ∧ r₁ ≤ 1 ∧ (cloc / (4 * Γ.card)) ^ 2 * r ≤ r₂ ∧ r₂ ≤ 1 ∧
    ((A.card : ℝ) / (bohr Γ r).card) ^ 3 * (bohr Γ r₁).card * (bohr Γ r₂).card / 4 ≤ threeAPCount A

/-- The increment (28) for `A` (lines 961-964). -/
def StepIncrement (K K' τ L : ℝ) (Γ : Finset (AddChar G ℂ)) (r : ℝ) (A : Finset G) : Prop :=
  ∃ (Γ' : Finset (AddChar G ℂ)) (r' : ℝ) (A' : Finset G) (t : G) (g : ℝ),
    IsBohrPresentation Γ' r' ∧ IsRegular Γ' r' ∧ A' ⊆ bohr Γ' r' ∧ A' ⊆ A.image (· + t) ∧
    (2 : ℝ)⁻¹ ^ 13 ≤ g ∧ Real.exp g * ((A.card : ℝ) / (bohr Γ r).card) * (bohr Γ' r').card ≤ A'.card ∧
    (Γ'.card : ℝ) ≤ Γ.card + K * (g * L ^ (2 + 4 * τ)) ∧
    Real.log (r / r') ≤ K' * (Real.log L * Real.log (2 * Γ.card * L))

/-- Translation does not change the number of solutions. -/
theorem threeAPCount_image_add (S : Finset G) (t : G) : threeAPCount (S.image (· + t)) = threeAPCount S := by
  unfold threeAPCount
  symm
  refine Finset.card_nbij' (fun p => (p.1 + t, p.2.1 + t, p.2.2 + t)) (fun p => (p.1 - t, p.2.1 - t, p.2.2 - t))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_setOf_eq, mem_image] at hp ⊢
    obtain ⟨⟨h1, h2, h3⟩, he⟩ := hp
    refine ⟨⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩, ⟨_, h3, rfl⟩⟩, ?_⟩
    calc p.1 + t + (p.2.2 + t) = (p.1 + p.2.2) + (t + t) := by abel
      _ = (p.2.1 + p.2.1) + (t + t) := by rw [he]
      _ = _ := by abel
  · rintro ⟨x, y, z⟩ hp
    simp only [coe_filter, mem_product, Set.mem_setOf_eq, mem_image] at hp ⊢
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩, he⟩ := hp
    simp only [add_sub_cancel_right]
    refine ⟨⟨ha, hb, hc⟩, ?_⟩
    have : a + c + (t + t) = b + b + (t + t) := by
      calc a + c + (t + t) = (a + t) + (c + t) := by abel
        _ = (b + t) + (b + t) := he
        _ = _ := by abel
    exact add_right_cancel this
  · intro p _; simp
  · intro p _; simp

/-- `log 3 ≥ 1`. -/
theorem one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

/-- The radius loss of one dilate of relative size `s ≥ c_loc/(4d)`, in the form of (28):
`log(1/s) ≤ (log(4/c_loc) + 1) log L log(2dL)` for `d ≥ 1`, `L ≥ 3`. -/
theorem log_inv_dilate_le {d L s : ℝ} (hd : 1 ≤ d) (hL : 3 ≤ L) (hs : cloc / (4 * d) ≤ s) :
    Real.log (1 / s) ≤ (Real.log (4 / cloc) + 1) * (Real.log L * Real.log (2 * d * L)) := by
  have hc := cloc_pos
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hlogL : 1 ≤ Real.log L := le_trans one_le_log_three (Real.log_le_log (by norm_num) hL)
  have h2dL : 3 ≤ 2 * d * L := by nlinarith
  have hlog2 : 1 ≤ Real.log (2 * d * L) :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) h2dL)
  have hlc : 0 ≤ Real.log (4 / cloc) := Real.log_nonneg (by rw [le_div_iff₀ hc]; have := cloc_le; linarith)
  have h1 : Real.log (1 / s) ≤ Real.log (4 * d / cloc) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hs0 hc]
    have : cloc ≤ s * (4 * d) := by rwa [div_le_iff₀ (by positivity)] at hs
    linarith
  have h2 : Real.log (4 * d / cloc) = Real.log (4 / cloc) + Real.log d := by
    rw [mul_div_right_comm, Real.log_mul (by positivity) (by positivity)]
  have h3 : Real.log d ≤ Real.log (2 * d * L) := Real.log_le_log (by positivity) (by nlinarith)
  have h4 : Real.log (4 / cloc) + Real.log d ≤ (Real.log (4 / cloc) + 1) * Real.log (2 * d * L) := by
    nlinarith
  have h5 : (Real.log (4 / cloc) + 1) * Real.log (2 * d * L) ≤
      (Real.log (4 / cloc) + 1) * (Real.log L * Real.log (2 * d * L)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  linarith

/-- The choice `p = 4⌈L⌉`: even, `p ≥ 4`, `4L ≤ p ≤ 4L + 4`, `(2/3)^p ≤ e^{-L}`, and
`ℓ = max(6p, 1024) ≤ 400L` (line 911: "`p = O(L)`"; line 953: "`C_0` can be chosen absolutely"). -/
theorem p_choice {L : ℝ} (hL : 3 ≤ L) :
    4 ≤ 4 * ⌈L⌉₊ ∧ Even (4 * ⌈L⌉₊) ∧ (2 / 3 : ℝ) ^ (4 * ⌈L⌉₊) ≤ Real.exp (-L) ∧
      ((max (6 * (4 * ⌈L⌉₊)) 1024 : ℕ) : ℝ) ≤ 400 * L := by
  have hc1 : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hc2 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpos : 1 ≤ ⌈L⌉₊ := by
    have : (0 : ℝ) < ⌈L⌉₊ := by linarith
    exact_mod_cast this
  refine ⟨by omega, ⟨2 * ⌈L⌉₊, by ring⟩, ?_, ?_⟩
  · have hlog : Real.log (2 / 3) ≤ -(1 / 3) := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 / 3 by norm_num); linarith
    rw [← Real.exp_log (show (0:ℝ) < (2 / 3) ^ (4 * ⌈L⌉₊) by positivity), Real.log_pow]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  · rw [Nat.cast_max]
    push_cast
    apply max_le <;> nlinarith

/-- `e^{L-3} ≥ 2/α` from `3 + log(2/α) ≤ L`. -/
theorem two_div_le_exp {α L : ℝ} (hα : 0 < α) (h : 3 + Real.log (2 / α) ≤ L) :
    2 / α ≤ Real.exp (L - 3) := by
  rw [← Real.exp_log (show 0 < 2 / α by positivity)]
  exact Real.exp_le_exp.2 (by linarith)

end LeanProofs.E142.RepeatedSmoothing
