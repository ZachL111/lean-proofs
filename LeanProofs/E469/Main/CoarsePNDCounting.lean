-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CoarsePNDCounting.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PNDQuotientInjection
import LeanProofs.E469.Main.PowerfulCounting
import LeanProofs.E469.Main.SmoothRankinCounting

/-!
# A coarse three-way PND counting decomposition

This file fixes integer polylogarithmic cutoffs and combines the smooth,
large-powerful-part, and quotient-injection branches.  It is a finite
arithmetic reduction; later analytic estimates may replace the coarse cutoff
exponents without changing the partition.
-/

namespace LeanProofs.E469.Main

noncomputable section

local instance coarsePNDCountingDecidablePND : DecidablePred PND :=
  Classical.decPred PND

/-- Integer binary logarithm used by all coarse cutoffs. -/
def coarseEll (x : Nat) : Nat := Nat.log 2 x

/-- Largest-prime cutoff. -/
def coarsePrimeCutoff (x : Nat) : Nat := coarseEll x ^ 28

/-- Powerful-part cutoff. -/
def coarsePowerfulCutoff (x : Nat) : Nat := coarseEll x ^ 8

/-- Lower cutoff for the divisor removed by the quotient injection. -/
def coarseDivisorCutoff (x : Nat) : Nat := coarseEll x ^ 4

/-- Upper cutoff supplied to divisor density. -/
def coarseSelectedUpper (x : Nat) : Nat := (coarsePrimeCutoff x).sqrt / 2

theorem coarsePrimeCutoff_sqrt (x : Nat) :
    (coarsePrimeCutoff x).sqrt = coarseEll x ^ 14 := by
  rw [coarsePrimeCutoff]
  convert Nat.sqrt_eq (coarseEll x ^ 14) using 1
  ring_nf

theorem coarseSelectedUpper_eq (x : Nat) :
    coarseSelectedUpper x = coarseEll x ^ 14 / 2 := by
  rw [coarseSelectedUpper, coarsePrimeCutoff_sqrt]

theorem coarse_cutoff_pos {x : Nat} (hx : 16 <= coarseEll x) :
    0 < coarsePrimeCutoff x /\ 0 < coarsePowerfulCutoff x /\
      0 < coarseDivisorCutoff x /\ 0 < coarseSelectedUpper x := by
  have hell : 0 < coarseEll x := lt_of_lt_of_le (by norm_num) hx
  rw [coarseSelectedUpper_eq]
  constructor
  · exact pow_pos hell 28
  constructor
  · exact pow_pos hell 8
  constructor
  · exact pow_pos hell 4
  · have htwo : 2 <= coarseEll x := le_trans (by norm_num) hx
    have hpow : 2 <= coarseEll x ^ 14 := by
      calc
        2 <= 2 ^ 14 := by norm_num
        _ <= coarseEll x ^ 14 := Nat.pow_le_pow_left htwo 14
    exact Nat.div_pos hpow (by norm_num)

/-- At `ell >= 16`, the density loss, desired lower divisor size, and
powerful-part cutoff fit below the square-root upper cutoff. -/
theorem density_mul_divisor_mul_powerful_le_selectedUpper {x : Nat}
    (hx : 16 <= coarseEll x) :
    pndDivisorDensityConstant x * coarseDivisorCutoff x *
        coarsePowerfulCutoff x <= coarseSelectedUpper x := by
  let ell := coarseEll x
  have hell : 16 <= ell := hx
  have hcore : 2 * (4 * ell + 1) <= ell ^ 2 := by nlinarith
  rw [coarseSelectedUpper_eq]
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
  rw [pndDivisorDensityConstant, coarseEll, coarseDivisorCutoff,
    coarsePowerfulCutoff]
  change (4 * ell + 1) * ell ^ 4 * ell ^ 8 * 2 <= ell ^ 14
  calc
    (4 * ell + 1) * ell ^ 4 * ell ^ 8 * 2 =
        (2 * (4 * ell + 1)) * ell ^ 12 := by ring
    _ <= ell ^ 2 * ell ^ 12 := Nat.mul_le_mul_right (ell ^ 12) hcore
    _ = ell ^ 14 := by ring

/-- All PND integers at most `x`. -/
def pndNumbersThrough (x : Nat) : Finset Nat :=
  (Finset.range (x + 1)).filter PND

/-- The smooth branch of the coarse partition. -/
def coarseSmoothPND (x : Nat) : Finset Nat :=
  pndWithPrimeFactorsAtMost x (coarsePrimeCutoff x)

/-- The large-powerful branch after the smooth branch has been removed. -/
def coarseLargePowerfulPND (x : Nat) : Finset Nat := by
  classical
  exact (Finset.range (x + 1)).filter fun m =>
    PND m /\
      ¬PrimeFactorsAtMost m (coarsePrimeCutoff x) /\
      coarsePowerfulCutoff x <= powerfulPart m

/-- The remaining large-prime, small-powerful-part family. -/
def coarseResidualPND (x : Nat) : Finset Nat := by
  classical
  exact (Finset.range (x + 1)).filter fun m =>
    PND m /\
      ¬PrimeFactorsAtMost m (coarsePrimeCutoff x) /\
      powerfulPart m < coarsePowerfulCutoff x

theorem pndNumbersThrough_eq_three_way (x : Nat) :
    pndNumbersThrough x =
      coarseSmoothPND x ∪ (coarseLargePowerfulPND x ∪ coarseResidualPND x) := by
  classical
  ext m
  simp only [pndNumbersThrough, coarseSmoothPND,
    pndWithPrimeFactorsAtMost, coarseLargePowerfulPND, coarseResidualPND,
    Finset.mem_filter, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨hmx, hm⟩
    by_cases hsmooth : PrimeFactorsAtMost m (coarsePrimeCutoff x)
    · exact Or.inl ⟨hmx, hm, hsmooth⟩
    · by_cases hpowerful : coarsePowerfulCutoff x <= powerfulPart m
      · exact Or.inr (Or.inl ⟨hmx, hm, hsmooth, hpowerful⟩)
      · exact Or.inr (Or.inr ⟨hmx, hm, hsmooth, Nat.lt_of_not_ge hpowerful⟩)
  · rintro (h | h | h)
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1⟩

theorem coarseLargePowerfulPND_subset (x : Nat) :
    coarseLargePowerfulPND x ⊆
      pndLargePowerfulPartThrough x (coarsePowerfulCutoff x) := by
  intro m hm
  have hmdata : m <= x /\ PND m /\
      ¬PrimeFactorsAtMost m (coarsePrimeCutoff x) /\
      coarsePowerfulCutoff x <= powerfulPart m := by
    simpa [coarseLargePowerfulPND, Nat.lt_succ_iff, and_assoc] using hm
  simpa [pndLargePowerfulPartThrough, Nat.lt_succ_iff] using
    ⟨hmdata.1, hmdata.2.1, hmdata.2.2.2⟩

theorem pndCountThrough_le_three_way_cards (x : Nat) :
    pndCountThrough x <=
      (coarseSmoothPND x).card + (coarseLargePowerfulPND x).card +
        (coarseResidualPND x).card := by
  change (pndNumbersThrough x).card <= _
  rw [pndNumbersThrough_eq_three_way]
  calc
    (coarseSmoothPND x ∪ (coarseLargePowerfulPND x ∪ coarseResidualPND x)).card <=
        (coarseSmoothPND x).card +
          (coarseLargePowerfulPND x ∪ coarseResidualPND x).card :=
      Finset.card_union_le _ _
    _ <= (coarseSmoothPND x).card +
          ((coarseLargePowerfulPND x).card + (coarseResidualPND x).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ = (coarseSmoothPND x).card + (coarseLargePowerfulPND x).card +
          (coarseResidualPND x).card := by omega

theorem coarseResidualPND_le {x m : Nat} (hm : m ∈ coarseResidualPND x) : m <= x := by
  have hmdata : m < x + 1 /\ PND m /\
      ¬PrimeFactorsAtMost m (coarsePrimeCutoff x) /\
      powerfulPart m < coarsePowerfulCutoff x := by
    simpa [coarseResidualPND, and_assoc] using hm
  exact Nat.lt_succ_iff.mp hmdata.1

theorem coarseResidualPND_pnd {x m : Nat} (hm : m ∈ coarseResidualPND x) : PND m := by
  have hmdata : m < x + 1 /\ PND m /\
      ¬PrimeFactorsAtMost m (coarsePrimeCutoff x) /\
      powerfulPart m < coarsePowerfulCutoff x := by
    simpa [coarseResidualPND, and_assoc] using hm
  exact hmdata.2.1

theorem coarseResidualPND_powerful_lt {x m : Nat}
    (hm : m ∈ coarseResidualPND x) :
    powerfulPart m < coarsePowerfulCutoff x := by
  have hmdata : m < x + 1 /\ PND m /\
      ¬PrimeFactorsAtMost m (coarsePrimeCutoff x) /\
      powerfulPart m < coarsePowerfulCutoff x := by
    simpa [coarseResidualPND, and_assoc] using hm
  exact hmdata.2.2.2

/-! ## A selected divisor for every residual integer -/

theorem residual_largestPrime_gt {x m : Nat} (hm : m ∈ coarseResidualPND x) :
    coarsePrimeCutoff x < largestPrimeFactor m := by
  have hmdata : m <= x /\ PND m /\
      ¬PrimeFactorsAtMost m (coarsePrimeCutoff x) /\
      powerfulPart m < coarsePowerfulCutoff x := by
    simpa [coarseResidualPND, Nat.lt_succ_iff, and_assoc] using hm
  have hlargest := largestPrimeFactor_spec hmdata.2.1.one_lt
  by_contra h
  apply hmdata.2.2.1
  intro p hp hpm
  exact (hlargest.2.2 p hp hpm).trans (Nat.le_of_not_gt h)

theorem residual_exists_selectedDivisor {x m : Nat} (hx : 16 <= coarseEll x)
    (hm : m ∈ coarseResidualPND x) :
    exists e, 0 < e /\ e ∣ m /\
      2 * e <= (coarsePrimeCutoff x).sqrt /\
      coarseDivisorCutoff x * powerfulPart m <= e := by
  have hmdata : m <= x /\ PND m /\
      ¬PrimeFactorsAtMost m (coarsePrimeCutoff x) /\
      powerfulPart m < coarsePowerfulCutoff x := by
    simpa [coarseResidualPND, Nat.lt_succ_iff, and_assoc] using hm
  let D := coarseSelectedUpper x
  let B := pndDivisorDensityConstant x
  have hcut := coarse_cutoff_pos hx
  have hDpos : 0 < D := hcut.2.2.2
  have hDltm : D < m := by
    have hpgt := residual_largestPrime_gt hm
    have hlargest := largestPrimeFactor_spec hmdata.2.1.one_lt
    have hplem : largestPrimeFactor m <= m :=
      Nat.le_of_dvd hmdata.2.1.1.1 hlargest.dvd
    calc
      D <= (coarsePrimeCutoff x).sqrt := Nat.div_le_self _ _
      _ <= coarsePrimeCutoff x := Nat.sqrt_le_self _
      _ < largestPrimeFactor m := hpgt
      _ <= m := hplem
  rcases pnd_exists_near_divisor hmdata.2.1 hmdata.1 hDpos hDltm with
    ⟨e, hediv, heD, hnear⟩
  have hePos : 0 < e := by
    by_contra h
    have he0 : e = 0 := Nat.eq_zero_of_not_pos h
    simp [he0] at hnear
  have heSmall : 2 * e <= (coarsePrimeCutoff x).sqrt := by
    calc
      2 * e <= 2 * D := Nat.mul_le_mul_left 2 heD
      _ <= (coarsePrimeCutoff x).sqrt := by
        dsimp [D, coarseSelectedUpper]
        simpa [mul_comm] using Nat.div_mul_le_self (coarsePrimeCutoff x).sqrt 2
  have hlower : coarseDivisorCutoff x * powerfulPart m <= e := by
    have hfit := density_mul_divisor_mul_powerful_le_selectedUpper hx
    have hBpos := pndDivisorDensityConstant_pos x
    have hLpos := hcut.2.2.1
    have hstrict :
        B * (coarseDivisorCutoff x * powerfulPart m) < B * e := by
      calc
        B * (coarseDivisorCutoff x * powerfulPart m) <
            B * (coarseDivisorCutoff x * coarsePowerfulCutoff x) := by
          exact Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_left hmdata.2.2.2 hLpos) hBpos
        _ = pndDivisorDensityConstant x * coarseDivisorCutoff x *
              coarsePowerfulCutoff x := by simp [B]; ring
        _ <= D := by simpa [D] using hfit
        _ < B * e := hnear
    exact Nat.le_of_lt ((Nat.mul_lt_mul_left hBpos).mp hstrict)
  exact ⟨e, hePos, hediv, heSmall, hlower⟩

/-- A canonical selected divisor for residual integers. -/
noncomputable def residualSelectedDivisor (x m : Nat) : Nat :=
  if hx : 16 <= coarseEll x then
    if hm : m ∈ coarseResidualPND x then
      Classical.choose (residual_exists_selectedDivisor hx hm)
    else 1
  else 1

theorem residualSelectedDivisor_spec {x m : Nat} (hx : 16 <= coarseEll x)
    (hm : m ∈ coarseResidualPND x) :
    0 < residualSelectedDivisor x m /\
      residualSelectedDivisor x m ∣ m /\
      2 * residualSelectedDivisor x m <= (coarsePrimeCutoff x).sqrt /\
      coarseDivisorCutoff x * powerfulPart m <= residualSelectedDivisor x m := by
  simpa [residualSelectedDivisor, hx, hm] using
    Classical.choose_spec (residual_exists_selectedDivisor hx hm)

theorem card_coarseResidualPND_le_div {x : Nat} (hx : 16 <= coarseEll x) :
    (coarseResidualPND x).card <= x / coarseDivisorCutoff x := by
  have hcut := coarse_cutoff_pos hx
  apply card_pndFamily_with_selectedDivisors_le_div
    hcut.1 hcut.2.2.1 (coarseResidualPND x)
    largestPrimeFactor (residualSelectedDivisor x)
  · intro m hm
    exact coarseResidualPND_pnd hm
  · intro m hm
    exact coarseResidualPND_le hm
  · intro m hm
    exact largestPrimeFactor_spec (coarseResidualPND_pnd hm).one_lt
  · intro m hm
    exact (residual_largestPrime_gt hm).le
  · intro m hm
    have hq := coarseResidualPND_powerful_lt hm
    have hp := residual_largestPrime_gt hm
    calc
      powerfulPart m < coarsePowerfulCutoff x := hq
      _ <= coarsePrimeCutoff x := by
        dsimp [coarsePowerfulCutoff, coarsePrimeCutoff]
        exact Nat.pow_le_pow_right (by omega : 0 < coarseEll x) (by norm_num)
      _ < largestPrimeFactor m ^ 2 := by
        have hpTwo := (largestPrimeFactor_spec
          (coarseResidualPND_pnd hm).one_lt).prime.two_le
        nlinarith
  · intro m hm
    exact (residualSelectedDivisor_spec hx hm).1
  · intro m hm
    exact (residualSelectedDivisor_spec hx hm).2.1
  · intro m hm
    exact (residualSelectedDivisor_spec hx hm).2.2.1
  · intro m hm
    exact (residualSelectedDivisor_spec hx hm).2.2.2

/-- Coarse finite PND count before analytic estimates of the first two
branches are inserted. -/
theorem pndCountThrough_le_coarse_bound {x : Nat} (hx : 16 <= coarseEll x) :
    pndCountThrough x <=
      (coarseSmoothPND x).card +
      (pndLargePowerfulPartThrough x (coarsePowerfulCutoff x)).card +
      x / coarseDivisorCutoff x := by
  exact (pndCountThrough_le_three_way_cards x).trans <|
    Nat.add_le_add
      (Nat.add_le_add_left
        (Finset.card_le_card (coarseLargePowerfulPND_subset x)) _)
      (card_coarseResidualPND_le_div hx)

end

end LeanProofs.E469.Main
