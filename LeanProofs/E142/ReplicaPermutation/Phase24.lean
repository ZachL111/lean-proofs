import LeanProofs.E142.ReplicaPermutation.Lemma219a
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Algebra.Field.GeomSum

/-!
# replica-permutation, Section 2.4: phase distance and geometric sums

Tools for the proof of Lemma 2.19(c) (l.1543-1551): the phase distance `‖γ(x)‖` (`phaseDist`, `Hosts.lean`) is
subadditive; `|1 - e^{2πiθ}| = 2 sin(π‖θ‖) ≥ 4‖θ‖` (l.1547); and the normalized geometric sum
`(1/L) ∑_{j<L} z^j` of a unit complex number has modulus at most `1`, and at most `1/8` when the phase distance
of `z` exceeds `s` and `sL ≥ 4` (l.1549).
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.E142.ReplicaPermutation

/-- A unit complex number is `exp(i arg z)`. -/
lemma arp11_eq_exp_arg {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simpa using h

/-- `|1 - z| ≥ 4 ‖θ‖` for `z = e^{2πiθ}` (l.1547): `‖z - 1‖ ≥ 4 |arg z| / (2π)`. -/
lemma arp11_chord_ge {z : ℂ} (hz : ‖z‖ = 1) : 4 * (|Complex.arg z| / (2 * Real.pi)) ≤ ‖z - 1‖ := by
  have hπ := Real.pi_pos
  have hle := Complex.abs_arg_le_pi z
  have h1 : ‖z - 1‖ = ‖2 * Real.sin (Complex.arg z / 2)‖ := by
    have h2 := Complex.norm_exp_I_mul_ofReal_sub_one (Complex.arg z)
    rw [mul_comm Complex.I (Complex.arg z : ℂ), arp11_eq_exp_arg hz] at h2
    exact h2
  have ht : |Complex.arg z / 2| = |Complex.arg z| / 2 := by rw [abs_div, abs_two]
  have habs : |Complex.arg z / 2| ≤ Real.pi := by rw [ht]; linarith [abs_nonneg (Complex.arg z)]
  have h3 : 2 / Real.pi * (|Complex.arg z| / 2) ≤ Real.sin (|Complex.arg z| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  rw [h1, Real.norm_eq_abs, abs_mul, abs_two, Real.abs_sin_eq_sin_abs_of_abs_le_pi habs, ht]
  have h4 : 4 * (|Complex.arg z| / (2 * Real.pi)) = 2 * (2 / Real.pi * (|Complex.arg z| / 2)) := by
    ring
  rw [h4]
  linarith

/-- `|arg(zw)| ≤ |arg z| + |arg w|` for unit complex numbers. -/
lemma arp11_abs_arg_mul_le {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |Complex.arg (z * w)| ≤ |Complex.arg z| + |Complex.arg w| := by
  by_cases h : Complex.arg z + Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi
  · have hzw : z * w = Complex.cos ((Complex.arg z + Complex.arg w : ℝ) : ℂ) +
        Complex.sin ((Complex.arg z + Complex.arg w : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.exp_mul_I]
      calc z * w = Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
            rw [arp11_eq_exp_arg hz, arp11_eq_exp_arg hw]
        _ = Complex.exp (((Complex.arg z + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
    rw [hzw, Complex.arg_cos_add_sin_mul_I h]
    exact abs_add_le _ _
  · have h1 := Complex.abs_arg_le_pi (z * w)
    have h2 : Real.pi ≤ |Complex.arg z + Complex.arg w| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
      rcases h with h | h
      · rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith
      · rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith
    exact h1.trans (h2.trans (abs_add_le _ _))

section Phase

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma phaseDist_nonneg (γ : AddChar G ℂ) (x : G) : 0 ≤ phaseDist γ x := by
  unfold phaseDist
  exact div_nonneg (abs_nonneg _) (by positivity)

lemma phaseDist_neg (γ : AddChar G ℂ) (x : G) : phaseDist γ (-x) = phaseDist γ x := by
  unfold phaseDist
  rw [AddChar.map_neg_eq_inv, Complex.abs_arg_inv]

lemma phaseDist_add_le (γ : AddChar G ℂ) (x y : G) :
    phaseDist γ (x + y) ≤ phaseDist γ x + phaseDist γ y := by
  unfold phaseDist
  rw [AddChar.map_add_eq_mul, ← add_div]
  exact div_le_div_of_nonneg_right
    (arp11_abs_arg_mul_le (AddChar.norm_apply γ x) (AddChar.norm_apply γ y)) (by positivity)

lemma phaseDist_sub_le (γ : AddChar G ℂ) (x y : G) :
    phaseDist γ (x - y) ≤ phaseDist γ x + phaseDist γ y := by
  have h := phaseDist_add_le γ x (-y)
  rw [phaseDist_neg, ← sub_eq_add_neg] at h
  exact h

end Phase

/-- The normalized geometric sum of a unit complex number has modulus at most `1`. -/
lemma arp11_norm_geom_avg_le_one (L : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(L : ℂ)⁻¹ * ∑ j ∈ range L, z ^ j‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
    have h1 : ‖∑ j ∈ range L, z ^ j‖ ≤ L := by
      calc ‖∑ j ∈ range L, z ^ j‖ ≤ ∑ j ∈ range L, ‖z ^ j‖ := norm_sum_le _ _
        _ = L := by simp [norm_pow, hz]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (L : ℝ)⁻¹ * ‖∑ j ∈ range L, z ^ j‖ ≤ (L : ℝ)⁻¹ * L :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hLpos.le)
      _ = 1 := inv_mul_cancel₀ hLpos.ne'

/-- The normalized geometric sum of a unit complex number `z ≠ 1`: `≤ 2 / (‖z - 1‖ L)`. -/
lemma arp11_norm_geom_avg_le (L : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ‖(L : ℂ)⁻¹ * ∑ j ∈ range L, z ^ j‖ ≤ 2 / (‖z - 1‖ * L) := by
  have h1 : ‖z ^ L - 1‖ ≤ 2 := by
    calc ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  rw [geom_sum_eq hz1, norm_mul, norm_inv, Complex.norm_natCast, norm_div, inv_mul_eq_div, div_div]
  exact div_le_div_of_nonneg_right h1 (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg L))

/-- If the phase distance of the unit number `z` exceeds `s > 0` and `sL ≥ 4`, the normalized geometric sum has
modulus at most `1/8` (l.1549). -/
lemma arp11_geom_avg_small {L : ℕ} {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ} (hs : 0 < s)
    (hpd : s < |Complex.arg z| / (2 * Real.pi)) (hL : 4 ≤ s * L) :
    ‖(L : ℂ)⁻¹ * ∑ j ∈ range L, z ^ j‖ ≤ 1 / 8 := by
  have hchord := arp11_chord_ge hz
  have hnorm : 4 * s < ‖z - 1‖ := by linarith
  have hLpos : (0 : ℝ) < L := by
    by_contra h
    have h' : (L : ℝ) ≤ 0 := not_lt.1 h
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 h')]
  have hz1 : z ≠ 1 := by
    rintro rfl
    rw [sub_self, norm_zero] at hnorm
    linarith
  have hpos : 0 < ‖z - 1‖ * L := mul_pos (by linarith) hLpos
  refine (arp11_norm_geom_avg_le L hz hz1).trans ?_
  rw [div_le_iff₀ hpos]
  have h5 : 4 * s * L ≤ ‖z - 1‖ * L := mul_le_mul_of_nonneg_right hnorm.le hLpos.le
  nlinarith

end LeanProofs.E142.ReplicaPermutation
