-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PowerfulTailCounting.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PowerfulCounting
import LeanProofs.E469.Main.PowerfulSummation

/-!
# Dirichlet-tail bound for large powerful parts

The sharp asymptotic count of powerful numbers is unnecessary for the final
weighted PND summation.  Convergence of the powerful Dirichlet series at
`9 / 16` gives a uniform tail estimate with exponent `7 / 16`.  Combined with
the fixed-powerful-part fiber bound, this controls PND integers whose
canonical powerful part is large.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

local instance powerfulTailCountingDecidablePowerful : DecidablePred Powerful :=
  Classical.decPred Powerful

/-- The fixed total mass used to control reciprocal tails of powerful
numbers. -/
def powerfulNineSixteenthsMass : Real :=
  ∑' q : Nat, powerfulDirichletWeight (9 / 16 : Real) q

theorem powerfulNineSixteenthsMass_summable :
    Summable (powerfulDirichletWeight (9 / 16 : Real)) :=
  powerfulDirichletWeight_summable (by norm_num)

theorem powerfulNineSixteenthsMass_nonneg :
    0 <= powerfulNineSixteenthsMass := by
  exact tsum_nonneg fun q => powerfulDirichletWeight_nonneg _ q

/-- Above `Q`, the reciprocal of a powerful number is bounded by the
`9 / 16` Dirichlet weight times `Q ^ (-7 / 16)`. -/
theorem inv_le_powerfulNineSixteenthsTail {Q q : Nat}
    (hQ : 0 < Q) (hQq : Q <= q) (hqPowerful : Powerful q) :
    (q : Real)⁻¹ <=
      (Q : Real) ^ (-(7 / 16 : Real)) *
        powerfulDirichletWeight (9 / 16 : Real) q := by
  have hQReal : (0 : Real) < Q := by exact_mod_cast hQ
  have hqReal : (0 : Real) < q := by
    exact_mod_cast hQ.trans_le hQq
  have htail :
      (q : Real) ^ (-(7 / 16 : Real)) <=
        (Q : Real) ^ (-(7 / 16 : Real)) := by
    exact Real.rpow_le_rpow_of_nonpos hQReal
      (by exact_mod_cast hQq) (by norm_num)
  rw [powerfulDirichletWeight, if_pos hqPowerful]
  calc
    (q : Real)⁻¹ = (q : Real) ^ (-1 : Real) := by
      rw [Real.rpow_neg_one]
    _ = (q : Real) ^ (-(7 / 16 : Real)) *
        (q : Real) ^ (-(9 / 16 : Real)) := by
      rw [← Real.rpow_add hqReal]
      norm_num
    _ <= (Q : Real) ^ (-(7 / 16 : Real)) *
        (q : Real) ^ (-(9 / 16 : Real)) := by
      exact mul_le_mul_of_nonneg_right htail
        (Real.rpow_nonneg hqReal.le _)

/-- Finite reciprocal powerful tails are bounded by the fixed Dirichlet
mass. -/
theorem sum_inv_powerful_Icc_le {Q x : Nat} (hQ : 0 < Q) :
    (∑ q ∈ (Finset.Icc Q x).filter Powerful, (q : Real)⁻¹) <=
      (Q : Real) ^ (-(7 / 16 : Real)) *
        powerfulNineSixteenthsMass := by
  let s := (Finset.Icc Q x).filter Powerful
  have hpoint : forall q, q ∈ s ->
      (q : Real)⁻¹ <=
        (Q : Real) ^ (-(7 / 16 : Real)) *
          powerfulDirichletWeight (9 / 16 : Real) q := by
    intro q hq
    have hqData := Finset.mem_filter.mp hq
    exact inv_le_powerfulNineSixteenthsTail hQ
      (Finset.mem_Icc.mp hqData.1).1 hqData.2
  have hfinite :
      (∑ q ∈ s, powerfulDirichletWeight (9 / 16 : Real) q) <=
        powerfulNineSixteenthsMass := by
    exact powerfulNineSixteenthsMass_summable.sum_le_tsum s
      (fun q _ => powerfulDirichletWeight_nonneg _ q)
  calc
    (∑ q ∈ s, (q : Real)⁻¹) <=
        ∑ q ∈ s,
          (Q : Real) ^ (-(7 / 16 : Real)) *
            powerfulDirichletWeight (9 / 16 : Real) q := by
      exact Finset.sum_le_sum fun q hq => hpoint q hq
    _ = (Q : Real) ^ (-(7 / 16 : Real)) *
        (∑ q ∈ s, powerfulDirichletWeight (9 / 16 : Real) q) := by
      simp only [Finset.mul_sum]
    _ <= (Q : Real) ^ (-(7 / 16 : Real)) *
        powerfulNineSixteenthsMass := by
      exact mul_le_mul_of_nonneg_left hfinite
        (Real.rpow_nonneg (Nat.cast_nonneg Q) _)

/-- PND integers through `x` whose powerful part is at least `Q` satisfy a
uniform power-tail estimate. -/
theorem card_pndLargePowerfulPartThrough_le_dirichletTail
    {x Q : Nat} (hQ : 0 < Q) :
    ((pndLargePowerfulPartThrough x Q).card : Real) <=
      (x : Real) * (Q : Real) ^ (-(7 / 16 : Real)) *
        powerfulNineSixteenthsMass := by
  have hcard := card_pndLargePowerfulPartThrough_le_sum_div x Q hQ
  calc
    ((pndLargePowerfulPartThrough x Q).card : Real) <=
        ((∑ q ∈ (Finset.Icc Q x).filter Powerful, x / q : Nat) : Real) := by
      exact_mod_cast hcard
    _ = ∑ q ∈ (Finset.Icc Q x).filter Powerful,
        ((x / q : Nat) : Real) := by
      push_cast
      rfl
    _ <= ∑ q ∈ (Finset.Icc Q x).filter Powerful,
        (x : Real) * (q : Real)⁻¹ := by
      apply Finset.sum_le_sum
      intro q _hq
      simpa [div_eq_mul_inv] using
        (Nat.cast_div_le : ((x / q : Nat) : Real) <=
          (x : Real) / (q : Real))
    _ = (x : Real) *
        (∑ q ∈ (Finset.Icc Q x).filter Powerful, (q : Real)⁻¹) := by
      simp only [Finset.mul_sum]
    _ <= (x : Real) *
        ((Q : Real) ^ (-(7 / 16 : Real)) *
          powerfulNineSixteenthsMass) := by
      exact mul_le_mul_of_nonneg_left (sum_inv_powerful_Icc_le hQ)
        (Nat.cast_nonneg x)
    _ = (x : Real) * (Q : Real) ^ (-(7 / 16 : Real)) *
        powerfulNineSixteenthsMass := by ring

end

end LeanProofs.E469.Main
