import LeanProofs.Common.BohrBasic
import Mathlib.Data.Finset.Density
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sanity lemmas for `BohrAnalysis.lean`

Small evaluations and agreement with Mathlib notions for the definitions of `BohrAnalysis.lean`. More facts
of the same kind are in `BohrBasic.lean` (`beta_univ`, `mu_univ`, `expect_mu`, `bohr_trivial`,
`bohr_eq_univ_of_two_le`, `isRegular_trivial`, `expect_conv`, `conv_comm`).

The last section gives a concrete instance of the hypotheses of Proposition 6 of `repeated-smoothing`
(a point mass on `ℤ/3`), which is the non-vacuity witness for that statement.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `β_S` is Mathlib's density `Finset.dens`. -/
theorem beta_eq_dens (S : Finset G) : beta S = (S.dens : ℝ) := by
  rw [Finset.nnratCast_dens]; rfl

theorem beta_empty : beta (∅ : Finset G) = 0 := by simp [beta]

theorem abs_le_supNorm (f : G → ℝ) (x : G) : |f x| ≤ supNorm f :=
  Finset.le_sup' (fun x => |f x|) (Finset.mem_univ x)

theorem exists_eq_supNorm (f : G → ℝ) : ∃ x, supNorm f = |f x| := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x => |f x|)
  exact ⟨x, hx⟩

theorem supNorm_const (c : ℝ) : supNorm (fun _ : G => c) = |c| := by
  obtain ⟨x, hx⟩ := exists_eq_supNorm (fun _ : G => c)
  exact hx

theorem l2sq_const (c : ℝ) : l2sq (fun _ : G => c) = c ^ 2 := by
  unfold l2sq; exact Fintype.expect_const _

theorem l2sq_nonneg (f : G → ℝ) : 0 ≤ l2sq f :=
  Finset.expect_nonneg fun x _ => sq_nonneg (f x)

/-- `‖f‖_2^2` in the sense of `l2sq` is the square of `lpNorm 2`. -/
theorem l2sq_eq_lpNorm_two (f : G → ℝ) : l2sq f = lpNorm 2 f ^ 2 := by
  unfold l2sq lpNorm
  have h1 : (𝔼 x, |f x| ^ (2 : ℝ)) = 𝔼 x, (f x) ^ 2 :=
    Finset.expect_congr rfl fun x _ => by rw [Real.rpow_two, sq_abs]
  have h0 : 0 ≤ 𝔼 x, (f x) ^ 2 := Finset.expect_nonneg fun x _ => sq_nonneg (f x)
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- Convolution with the uniform density is the mean. -/
theorem conv_mu_univ (f : G → ℝ) (x : G) : conv f (mu univ) x = 𝔼 y, f y := by
  unfold conv
  exact Finset.expect_congr rfl fun y _ => by rw [mu_univ, mul_one]

/-- The transform of the constant function `1` at the trivial character is `1`. -/
theorem ft_one_zero : ft (fun _ : G => (1 : ℝ)) 0 = 1 := by
  unfold ft
  simp

theorem omega_pos {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L) : 0 < omega d L := by
  unfold omega
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-! ### The point mass at zero -/

open scoped Classical in
/-- The density of the point mass at `0`: `|G|` at `0` and `0` elsewhere. -/
noncomputable def pointMass : G → ℝ := fun x => if x = 0 then (Fintype.card G : ℝ) else 0

theorem pointMass_nonneg (x : G) : 0 ≤ (pointMass : G → ℝ) x := by
  unfold pointMass; split_ifs <;> positivity

theorem pointMass_le (x : G) : (pointMass : G → ℝ) x ≤ (Fintype.card G : ℝ) := by
  unfold pointMass; split_ifs <;> simp

theorem expect_pointMass : 𝔼 x, (pointMass : G → ℝ) x = 1 := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  unfold pointMass
  rw [Finset.sum_ite_eq' Finset.univ (0 : G)]
  simp only [Finset.mem_univ, if_true]
  exact div_self card_pos_real.ne'

theorem isDensity_pointMass : IsDensity (pointMass : G → ℝ) := ⟨pointMass_nonneg, expect_pointMass⟩

/-- Convolution with the point mass is the identity. -/
theorem conv_pointMass (f : G → ℝ) (x : G) : conv f pointMass x = f x := by
  classical
  unfold conv
  rw [Fintype.expect_eq_sum_div_card]
  have h : ∀ y : G, f y * pointMass (x - y) = if y = x then f x * (Fintype.card G : ℝ) else 0 := by
    intro y
    unfold pointMass
    by_cases hy : y = x
    · subst hy; simp
    · have : x - y ≠ 0 := fun h0 => hy (sub_eq_zero.1 h0).symm
      simp [hy, this]
  simp only [h]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, if_true]
  field_simp [card_pos_real.ne']

theorem l2sq_pointMass : l2sq (pointMass : G → ℝ) = (Fintype.card G : ℝ) := by
  classical
  unfold l2sq
  rw [Fintype.expect_eq_sum_div_card]
  have h : ∀ x : G, (pointMass x : ℝ) ^ 2 = if x = 0 then (Fintype.card G : ℝ) ^ 2 else 0 := by
    intro x; unfold pointMass; split_ifs <;> simp
  simp only [h]
  rw [Finset.sum_ite_eq' Finset.univ (0 : G)]
  simp only [Finset.mem_univ, if_true]
  field_simp [card_pos_real.ne']

/-- The hypotheses of Proposition 6 of `repeated-smoothing` are satisfiable for every `L ≥ 2` and every
`C₀ ≥ 1`: on `ℤ/3`, with `f₀ = q₀` the point mass at `0`, the whole group as host (trivial character,
radius `1`) and `β = 1`. -/
theorem prop6_hypotheses_instance (L C₀ : ℝ) (hL : 2 ≤ L) (hC : 1 ≤ C₀) :
    Odd (Fintype.card (ZMod 3)) ∧
    IsDensity (pointMass : ZMod 3 → ℝ) ∧
    IsBohrPresentation ({0} : Finset (AddChar (ZMod 3) ℂ)) 1 ∧
    IsRegular ({0} : Finset (AddChar (ZMod 3) ℂ)) 1 ∧
    HasPointCost (pointMass : ZMod 3 → ℝ) ({0} : Finset (AddChar (ZMod 3) ℂ)) 1 L (C₀ * L ^ 2) 0 ∧
    (∀ x : ZMod 3, (1 : ℝ) * pointMass x ≤ Real.exp L) ∧
    1 + (2 : ℝ)⁻¹ ^ 7 ≤ (1 : ℝ) * l2sq (conv (pointMass : ZMod 3 → ℝ) pointMass) := by
  have hcard : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  have hexp : (3 : ℝ) ≤ Real.exp L := by
    have h1 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
    have h2 : Real.exp 2 ≤ Real.exp L := Real.exp_le_exp.2 hL
    linarith
  refine ⟨by rw [ZMod.card]; exact ⟨1, rfl⟩, isDensity_pointMass, isBohrPresentation_trivial,
    isRegular_trivial one_pos, ⟨fun x _ => ?_, fun x => ?_⟩, fun x => ?_, ?_⟩
  · rw [bohr_trivial (by simp)]; exact Finset.mem_univ x
  · rw [bohr_trivial zero_le_one, Finset.card_univ, hcard]
    have h1 : (pointMass x : ℝ) ≤ 3 := by rw [← hcard]; exact pointMass_le x
    have h2 : L ≤ C₀ * L ^ 2 := by nlinarith
    have h3 : Real.exp L ≤ Real.exp (C₀ * L ^ 2) := Real.exp_le_exp.2 h2
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  · rw [one_mul]
    have h1 : (pointMass x : ℝ) ≤ 3 := by rw [← hcard]; exact pointMass_le x
    linarith
  · have : conv (pointMass : ZMod 3 → ℝ) pointMass = pointMass := funext fun x => conv_pointMass _ x
    rw [this, l2sq_pointMass, hcard]
    norm_num

end LeanProofs.FinAnalysis
