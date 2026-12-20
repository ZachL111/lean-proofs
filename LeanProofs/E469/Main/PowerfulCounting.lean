-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PowerfulCounting.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PNDCountingReduction
import LeanProofs.E469.Main.PowerfulSummation
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Finite counting bounds for powerful numbers

This module turns the square-times-cube encoding from `PowerfulSummation`
into a quantitative finite counting bound. If

`q = a ^ 2 * b ^ 3 <= x`,

then `(a * b) ^ 2 <= x`, so `a * b <= Nat.sqrt x`. The injective encoding of
powerful numbers therefore lands in the positive lattice points below a
finite hyperbola. Counting its fibers gives a square-root times harmonic
bound.

The final section feeds this result into the large-powerful-part reduction
for PND integers and records the dyadic block estimate used in Avidon's
Lemma 5.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

local instance powerfulCountingDecidablePowerful : DecidablePred Powerful :=
  Classical.decPred Powerful

/-! ## Positive powerful numbers and hyperbola pairs -/

/-- The positive powerful integers at most `x`. -/
def positivePowerfulThrough (x : Nat) : Finset Nat :=
  (Finset.Icc 1 x).filter Powerful

theorem mem_positivePowerfulThrough {x q : Nat} :
    q ∈ positivePowerfulThrough x <-> 0 < q /\ q <= x /\ Powerful q := by
  simp [positivePowerfulThrough, Nat.succ_le_iff, and_assoc]

/-- Positive lattice points `(a,b)` with both coordinates at most `R` and
product at most `R`. -/
def positiveHyperbolaPairs (R : Nat) : Finset (Nat × Nat) :=
  ((Finset.Icc 1 R).product (Finset.Icc 1 R)).filter fun pair =>
    pair.1 * pair.2 <= R

theorem mem_positiveHyperbolaPairs {R a b : Nat} :
    (a, b) ∈ positiveHyperbolaPairs R <->
      0 < a /\ a <= R /\ 0 < b /\ b <= R /\ a * b <= R := by
  simp [positiveHyperbolaPairs, Nat.succ_le_iff, and_assoc]

/-- Both coordinates in the square-times-cube encoding of a nonzero powerful
integer are positive. -/
theorem powerfulSquareBase_pos_and_powerfulCubeBase_pos {q : Nat}
    (hqPowerful : Powerful q) (hq : q ≠ 0) :
    0 < powerfulSquareBase q /\ 0 < powerfulCubeBase q := by
  have hrepr := powerful_square_mul_cube hqPowerful hq
  constructor
  · by_contra h
    have hz : powerfulSquareBase q = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, zero_pow (by norm_num : 2 ≠ 0), Nat.zero_mul] at hrepr
    exact hq hrepr.symm
  · by_contra h
    have hz : powerfulCubeBase q = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, zero_pow (by norm_num : 3 ≠ 0), Nat.mul_zero] at hrepr
    exact hq hrepr.symm

/-- The square-times-cube pair of a positive powerful integer at most `x`
lies below the hyperbola at `Nat.sqrt x`. -/
theorem powerfulPair_mem_positiveHyperbolaPairs {x q : Nat}
    (hq : q ∈ positivePowerfulThrough x) :
    (powerfulSquareBase q, powerfulCubeBase q) ∈
      positiveHyperbolaPairs (Nat.sqrt x) := by
  have hqData := mem_positivePowerfulThrough.mp hq
  have hqne : q ≠ 0 := hqData.1.ne'
  have hrepr := powerful_square_mul_cube hqData.2.2 hqne
  have hbases := powerfulSquareBase_pos_and_powerfulCubeBase_pos hqData.2.2 hqne
  let a := powerfulSquareBase q
  let b := powerfulCubeBase q
  have habSquare : (a * b) ^ 2 <= x := by
    calc
      (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ <= a ^ 2 * b ^ 3 := by
        exact Nat.mul_le_mul_left (a ^ 2)
          (pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.mpr hbases.2.ne')
            (by omega : 2 <= 3))
      _ = q := hrepr
      _ <= x := hqData.2.1
  have hab : a * b <= Nat.sqrt x := Nat.le_sqrt'.mpr habSquare
  apply mem_positiveHyperbolaPairs.mpr
  refine ⟨hbases.1, ?_, hbases.2, ?_, hab⟩
  · exact (Nat.le_mul_of_pos_right a hbases.2).trans hab
  · exact (Nat.le_mul_of_pos_left b hbases.1).trans hab

/-- The numerical square-times-cube pair is injective on every finite set of
positive powerful integers. -/
theorem powerfulPairNat_injOn_positivePowerfulThrough (x : Nat) :
    Set.InjOn (fun q => (powerfulSquareBase q, powerfulCubeBase q))
      (positivePowerfulThrough x) := by
  intro m hm n hn hpair
  have hmData := mem_positivePowerfulThrough.mp hm
  have hnData := mem_positivePowerfulThrough.mp hn
  have hsubtype :
      powerfulPair ⟨m, hmData.2.2, hmData.1.ne'⟩ =
        powerfulPair ⟨n, hnData.2.2, hnData.1.ne'⟩ := hpair
  exact congrArg Subtype.val (powerfulPair_injective hsubtype)

/-- The positive powerful count is bounded by the number of positive lattice
points under the corresponding hyperbola. -/
theorem card_positivePowerfulThrough_le_hyperbola (x : Nat) :
    (positivePowerfulThrough x).card <=
      (positiveHyperbolaPairs (Nat.sqrt x)).card := by
  apply Finset.card_le_card_of_injOn
    (fun q => (powerfulSquareBase q, powerfulCubeBase q))
  · intro q hq
    exact powerfulPair_mem_positiveHyperbolaPairs hq
  · exact powerfulPairNat_injOn_positivePowerfulThrough x

/-! ## Counting the finite hyperbola -/

/-- A fiber of the positive hyperbola above its second coordinate injects
into the interval `1 <= a <= floor(R / b)`. -/
theorem card_positiveHyperbolaPairs_fiber_le_div {R b : Nat}
    (hb : b ∈ Finset.Icc 1 R) :
    ((positiveHyperbolaPairs R).filter fun pair => pair.2 = b).card <= R / b := by
  have hbpos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hmaps :
      Set.MapsTo (fun pair : Nat × Nat => pair.1)
        (((positiveHyperbolaPairs R).filter fun pair => pair.2 = b) :
          Set (Nat × Nat))
        (Finset.Icc 1 (R / b) : Set Nat) := by
    intro pair hpair
    have hfiber := Finset.mem_filter.mp hpair
    have hdata := mem_positiveHyperbolaPairs.mp hfiber.1
    have hsecond : pair.2 = b := hfiber.2
    apply Finset.mem_Icc.mpr
    refine ⟨hdata.1, ?_⟩
    apply (Nat.le_div_iff_mul_le hbpos).mpr
    simpa [hsecond] using hdata.2.2.2.2
  have hinj :
      Set.InjOn (fun pair : Nat × Nat => pair.1)
        ((positiveHyperbolaPairs R).filter fun pair => pair.2 = b) := by
    intro left hleft right hright hfirst
    have hleftSecond := (Finset.mem_filter.mp hleft).2
    have hrightSecond := (Finset.mem_filter.mp hright).2
    apply Prod.ext hfirst
    exact hleftSecond.trans hrightSecond.symm
  have hcard := Finset.card_le_card_of_injOn
    (fun pair : Nat × Nat => pair.1) hmaps hinj
  simpa [Nat.card_Icc] using hcard

/-- The finite hyperbola count is at most the divisor-floor sum
`sum_{b=1}^R floor(R / b)`. -/
theorem card_positiveHyperbolaPairs_le_sum_div (R : Nat) :
    (positiveHyperbolaPairs R).card <=
      ∑ b ∈ Finset.Icc 1 R, R / b := by
  have hmaps :
      Set.MapsTo (fun pair : Nat × Nat => pair.2)
        (positiveHyperbolaPairs R : Set (Nat × Nat))
        (Finset.Icc 1 R : Set Nat) := by
    intro pair hpair
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hpair).1).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro b hb
  exact card_positiveHyperbolaPairs_fiber_le_div hb

/-- Explicit finite powerful-number counting estimate. -/
theorem card_positivePowerfulThrough_le_sum_div_sqrt (x : Nat) :
    (positivePowerfulThrough x).card <=
      ∑ b ∈ Finset.Icc 1 (Nat.sqrt x), Nat.sqrt x / b :=
  (card_positivePowerfulThrough_le_hyperbola x).trans
    (card_positiveHyperbolaPairs_le_sum_div (Nat.sqrt x))

/-- Real-valued form of the powerful count: square root times a harmonic
number. -/
theorem card_positivePowerfulThrough_le_sqrt_mul_harmonic (x : Nat) :
    ((positivePowerfulThrough x).card : Real) <=
      (Nat.sqrt x : Real) * (harmonic (Nat.sqrt x) : Real) := by
  let R := Nat.sqrt x
  calc
    ((positivePowerfulThrough x).card : Real) <=
        ((∑ b ∈ Finset.Icc 1 R, R / b : Nat) : Real) := by
      exact_mod_cast card_positivePowerfulThrough_le_sum_div_sqrt x
    _ = ∑ b ∈ Finset.Icc 1 R, ((R / b : Nat) : Real) := by
      push_cast
      rfl
    _ <= ∑ b ∈ Finset.Icc 1 R, (R : Real) / (b : Real) := by
      exact Finset.sum_le_sum fun _ _ => Nat.cast_div_le
    _ = (R : Real) * (harmonic R : Real) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp only [div_eq_mul_inv, Finset.mul_sum]

/-- Logarithmic corollary of the finite powerful count. -/
theorem card_positivePowerfulThrough_le_sqrt_mul_one_add_log (x : Nat) :
    ((positivePowerfulThrough x).card : Real) <=
      (Nat.sqrt x : Real) * (1 + Real.log (Nat.sqrt x : Real)) := by
  exact (card_positivePowerfulThrough_le_sqrt_mul_harmonic x).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (Nat.sqrt x))
      (Nat.cast_nonneg _))

/-! ## Feeding the PND large-powerful-part count -/

/-- The fixed-powerful-part fiber has the sharp floor bound `floor(x / q)`;
the extra `+1` in the earlier coarse bound is unnecessary because the
squarefree part is positive. -/
theorem card_pndPowerfulFiber_le_div (x q : Nat) (hq : 0 < q) :
    (pndPowerfulFiber x q).card <= x / q := by
  have hmaps :
      Set.MapsTo squarefreePart (pndPowerfulFiber x q)
        (Finset.Icc 1 (x / q)) := by
    intro n hn
    have hnData := mem_pndPowerfulFiber.mp hn
    have hpartPos :=
      (powerfulPart_pos_and_squarefreePart_pos hnData.2.1.1.1).2
    apply Finset.mem_Icc.mpr
    refine ⟨hpartPos, ?_⟩
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      squarefreePart n * q = powerfulPart n * squarefreePart n := by
        rw [hnData.2.2, Nat.mul_comm]
      _ = n := powerfulPart_mul_squarefreePart hnData.2.1.1.1.ne'
      _ <= x := hnData.1
  have hcard := Finset.card_le_card_of_injOn squarefreePart hmaps
    (squarefreePart_injOn_pndPowerfulFiber x q)
  simpa [Nat.card_Icc] using hcard

/-- Exact finite input to Avidon's Lemma 5: PND integers with powerful part at
least `Q` are bounded by `sum floor(x / q)` over powerful `q` in `[Q,x]`. -/
theorem card_pndLargePowerfulPartThrough_le_sum_div (x Q : Nat) (hQ : 0 < Q) :
    (pndLargePowerfulPartThrough x Q).card <=
      ∑ q ∈ (Finset.Icc Q x).filter Powerful, x / q := by
  rw [card_pndLargePowerfulPartThrough_eq_sum]
  calc
    (∑ q ∈ Finset.Icc Q x, (pndPowerfulFiber x q).card) =
        ∑ q ∈ (Finset.Icc Q x).filter Powerful,
          (pndPowerfulFiber x q).card := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hqRange
      by_cases hqPowerful : Powerful q
      · simp [hqPowerful]
      · simp [hqPowerful,
          pndPowerfulFiber_eq_empty_of_not_powerful hqPowerful]
    _ <= ∑ q ∈ (Finset.Icc Q x).filter Powerful, x / q := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q := hQ.trans_le (Finset.mem_Icc.mp
        (Finset.mem_filter.mp hq).1).1
      exact card_pndPowerfulFiber_le_div x q hqPos

/-- A finite dyadic block of powerful numbers. -/
def powerfulDyadicInterval (L U : Nat) : Finset Nat :=
  (Finset.Ico L U).filter Powerful

/-- The weighted contribution of a powerful-number block `[L,U)`, with
`U <= 2L`, is controlled by the powerful count through `2L`. -/
theorem sum_div_powerfulDyadicInterval_le_count (x L U : Nat) (hL : 0 < L)
    (hU : U <= 2 * L) :
    ∑ q ∈ powerfulDyadicInterval L U, x / q <=
      (x / L) * (positivePowerfulThrough (2 * L)).card := by
  calc
    ∑ q ∈ powerfulDyadicInterval L U, x / q <=
        (powerfulDyadicInterval L U).card * (x / L) := by
      exact Finset.sum_le_card_nsmul _ _ _ fun q hq => by
        have hqLower : L <= q :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
        exact Nat.div_le_div_left hqLower hL
    _ <= (positivePowerfulThrough (2 * L)).card * (x / L) := by
      apply Nat.mul_le_mul_right
      apply Finset.card_le_card
      intro q hq
      have hqData := Finset.mem_filter.mp hq
      have hqRange := Finset.mem_Ico.mp hqData.1
      apply mem_positivePowerfulThrough.mpr
      exact ⟨hL.trans_le hqRange.1, hqRange.2.le.trans hU, hqData.2⟩
    _ = (x / L) * (positivePowerfulThrough (2 * L)).card := by
      rw [Nat.mul_comm]

/-- Fully explicit dyadic form obtained by inserting the hyperbola count. -/
theorem sum_div_powerfulDyadicInterval_le_hyperbola (x L U : Nat)
    (hL : 0 < L) (hU : U <= 2 * L) :
    ∑ q ∈ powerfulDyadicInterval L U, x / q <=
      (x / L) *
        (∑ b ∈ Finset.Icc 1 (Nat.sqrt (2 * L)), Nat.sqrt (2 * L) / b) := by
  exact (sum_div_powerfulDyadicInterval_le_count x L U hL hU).trans
    (Nat.mul_le_mul_left (x / L)
      (card_positivePowerfulThrough_le_sum_div_sqrt (2 * L)))

end

end LeanProofs.E469.Main
