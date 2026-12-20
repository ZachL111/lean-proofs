import LeanProofs.Common.BoundedPart
import LeanProofs.Common.BohrAnalysisSanity

/-!
# An instance of the hypotheses of the bounded-part lemma

`G = ZMod 3` (odd order), `f = q = 1` (the uniform density), `β = 1`, `a = 1`, the trivial character with
radius `1` (so `V = G`), point cost `m = 1`, index `0`, and any `L ≥ 1`. Then `g = f * q = 1`,
`Q = β‖g‖_2^2 = 1`, and the tail `𝔼 g (βg) 1_{βg ≥ e^{B₀}}` is `0` because `e^{B₀} > 1`.
Used for the non-vacuity witnesses of RS Lemma 5 and RP/CSk Lemma 2.5.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.FinAnalysis

theorem isDensity_one {G : Type*} [AddCommGroup G] [Fintype G] : IsDensity (fun _ : G => (1 : ℝ)) :=
  ⟨fun _ => zero_le_one, by simp⟩

theorem conv_one_one {G : Type*} [AddCommGroup G] [Fintype G] (x : G) :
    conv (fun _ : G => (1 : ℝ)) (fun _ => 1) x = 1 := by
  simp [conv]

theorem bounded_part_instance (B₀ η₀ L : ℝ) (hB₀ : 1 < B₀) (hη0 : 0 < η₀) (hL : 1 ≤ L) :
    Odd (Fintype.card (ZMod 3)) ∧ IsDensity (fun _ : ZMod 3 => (1 : ℝ)) ∧
    (∀ x : ZMod 3, (1 : ℝ) * (fun _ : ZMod 3 => (1 : ℝ)) x ≤ Real.exp 1) ∧
    IsBohrPresentation ({0} : Finset (AddChar (ZMod 3) ℂ)) 1 ∧
    IsRegular ({0} : Finset (AddChar (ZMod 3) ℂ)) 1 ∧
    HasPointCost (fun _ : ZMod 3 => (1 : ℝ)) {0} 1 L 1 0 ∧
    1 ≤ (1 : ℝ) * l2sq (conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1)) ∧
    𝔼 x, conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1) x *
        ((1 : ℝ) * conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1) x) *
        (if Real.exp B₀ ≤ (1 : ℝ) * conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1) x then (1 : ℝ)
          else 0) <
      η₀ * ((1 : ℝ) * l2sq (conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1))) := by
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card]; decide
  have hl2 : l2sq (conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1)) = 1 := by
    have e : conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1) = fun _ => 1 := funext conv_one_one
    rw [e, l2sq_const]; norm_num
  have hexp : ¬ Real.exp B₀ ≤ 1 := by
    push Not; exact Real.one_lt_exp_iff.2 (by linarith)
  refine ⟨hodd, isDensity_one, fun x => ?_, isBohrPresentation_trivial, isRegular_trivial one_pos,
    ⟨fun x _ => ?_, fun x => ?_⟩, ?_, ?_⟩
  · have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    simp only [one_mul]; exact this
  · rw [bohr_trivial (by simp)]; exact mem_univ x
  · rw [bohr_trivial (by norm_num), Finset.card_univ, ZMod.card]
    have := Real.add_one_le_exp (1 : ℝ)
    push_cast
    linarith
  · rw [hl2]; norm_num
  · simp only [conv_one_one, one_mul, hexp, if_false, mul_zero, Finset.expect_const_zero]
    rw [hl2]; linarith

end LeanProofs.FinAnalysis
