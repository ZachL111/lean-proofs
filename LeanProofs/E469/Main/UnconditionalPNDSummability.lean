-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/UnconditionalPNDSummability.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CoarsePNDCounting
import LeanProofs.E469.Main.PowerfulTailCounting
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unconditional weighted PND summability

This file converts the coarse three-way PND count into the weighted
summability needed by the root argument.  Shifted binary blocks are used so
that every endpoint is beyond all finite Rankin thresholds.  The smooth
branch gives a geometric factor, while the powerful and residual branches
are bounded by convergent power series.
-/

namespace LeanProofs.E469.Main

noncomputable section

local instance unconditionalPNDSummabilityDecidablePND : DecidablePred PND :=
  Classical.decPred PND

/-! ## Comparing the two smooth cutoffs -/

/-- Beyond exponent `256`, the binary-logarithmic cutoff in the coarse
partition lies below the thirty-second-power real-logarithmic cutoff. -/
theorem coarsePrimeCutoff_le_rankinPolylogCutoff32_two_pow {e : Nat}
    (he : 256 <= e) :
    coarsePrimeCutoff (2 ^ e) <= rankinPolylogCutoff32 (2 ^ e) := by
  rw [coarsePrimeCutoff, coarseEll, Nat.log_pow (by norm_num : 1 < 2),
    rankinPolylogCutoff32]
  apply Nat.le_floor
  have heReal : (256 : Real) <= (e : Real) := by exact_mod_cast he
  have hePos : (0 : Real) < e := by positivity
  have hlogTwoLower : (1 / 2 : Real) <= Real.log 2 := by
    have h :=
      Real.one_sub_inv_le_log_of_pos (show (0 : Real) < 2 by norm_num)
    norm_num at h
    exact h
  have hlogLower : (e : Real) / 2 <= Real.log ((2 ^ e : Nat) : Real) := by
    rw [Nat.cast_pow, Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hlogTwoLower (Nat.cast_nonneg e)
    nlinarith
  have hfactor : (1 : Real) <= (e : Real) / 256 := by
    apply (le_div_iff₀ (by norm_num : (0 : Real) < 256)).2
    simpa using heReal
  have hbase : (e : Real) ^ 28 <= ((e : Real) / 2) ^ 32 := by
    have hfactorPow : (1 : Real) <= ((e : Real) / 256) ^ 4 :=
      one_le_pow₀ hfactor
    calc
      (e : Real) ^ 28 = (e : Real) ^ 28 * 1 := by ring
      _ <= (e : Real) ^ 28 * ((e : Real) / 256) ^ 4 :=
        mul_le_mul_of_nonneg_left hfactorPow (pow_nonneg hePos.le 28)
      _ = ((e : Real) / 2) ^ 32 := by ring
  have hpow : ((e : Real) / 2) ^ 32 <=
      Real.log ((2 ^ e : Nat) : Real) ^ 32 :=
    pow_le_pow_left₀ (by positivity) hlogLower 32
  simpa [Nat.cast_pow] using hbase.trans hpow

/-- The coarse smooth family at a sufficiently large binary endpoint is a
subset of the family controlled by the Rankin estimate. -/
theorem coarseSmoothPND_subset_rankinPolylogCutoff32_two_pow {e : Nat}
    (he : 256 <= e) :
    coarseSmoothPND (2 ^ e) ⊆
      pndWithPrimeFactorsAtMost (2 ^ e) (rankinPolylogCutoff32 (2 ^ e)) := by
  intro n hn
  have hcut := coarsePrimeCutoff_le_rankinPolylogCutoff32_two_pow he
  simp only [coarseSmoothPND, pndWithPrimeFactorsAtMost,
    Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨hn.1, hn.2.1, fun p hp hpn => (hn.2.2 p hp hpn).trans hcut⟩

/-- A fixed threshold witnessing the eventual Rankin estimate. -/
def coarsePNDRankinThreshold : Nat :=
  Classical.choose
    eventually_card_pndWithPrimeFactorsAtMost_rankinPolylogCutoff32_le

theorem coarsePNDRankinThreshold_spec {x : Nat}
    (hx : coarsePNDRankinThreshold <= x) :
    ((pndWithPrimeFactorsAtMost x (rankinPolylogCutoff32 x)).card : Real) <=
      (x : Real) ^ (127 / 128 : Real) := by
  exact Classical.choose_spec
    eventually_card_pndWithPrimeFactorsAtMost_rankinPolylogCutoff32_le x hx

/-! ## Shifted binary blocks -/

/-- The shift simultaneously enforces the elementary cutoff comparison and
the finite Rankin threshold. -/
def coarsePNDDyadicBase : Nat :=
  max 256 (Nat.clog 2 coarsePNDRankinThreshold)

/-- The exponent of shifted block `k`. -/
def coarsePNDDyadicExponent (k : Nat) : Nat := coarsePNDDyadicBase + k

/-- The upper endpoint of shifted block `k`. -/
def coarsePNDDyadicUpper (k : Nat) : Nat := 2 ^ coarsePNDDyadicExponent k

/-- The block index places all values below the first shifted endpoint in
block zero. -/
def coarsePNDDyadicBlockIndex (n : Nat) : Nat :=
  Nat.clog 2 n - coarsePNDDyadicBase

theorem coarsePNDDyadicBase_ge : 256 <= coarsePNDDyadicBase :=
  le_max_left _ _

theorem coarsePNDDyadicExponent_ge (k : Nat) :
    256 <= coarsePNDDyadicExponent k := by
  exact coarsePNDDyadicBase_ge.trans (Nat.le_add_right _ _)

theorem coarsePNDRankinThreshold_le_upper (k : Nat) :
    coarsePNDRankinThreshold <= coarsePNDDyadicUpper k := by
  have hclog : coarsePNDRankinThreshold <=
      2 ^ Nat.clog 2 coarsePNDRankinThreshold :=
    Nat.le_pow_clog (by norm_num : 1 < 2) _
  have hexponent : Nat.clog 2 coarsePNDRankinThreshold <=
      coarsePNDDyadicExponent k := by
    exact (le_max_right 256 _).trans (Nat.le_add_right _ _)
  exact hclog.trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hexponent)

@[simp]
theorem coarseEll_coarsePNDDyadicUpper (k : Nat) :
    coarseEll (coarsePNDDyadicUpper k) = coarsePNDDyadicExponent k := by
  rw [coarseEll, coarsePNDDyadicUpper,
    Nat.log_pow (by norm_num : 1 < 2)]

theorem coarsePNDDyadicUpper_pos (k : Nat) :
    0 < coarsePNDDyadicUpper k := by
  exact pow_pos (by norm_num) _

theorem log_coarsePNDDyadicUpper (k : Nat) :
    Real.log (coarsePNDDyadicUpper k : Real) =
      (coarsePNDDyadicExponent k : Real) * Real.log 2 := by
  rw [coarsePNDDyadicUpper, Nat.cast_pow, Real.log_pow]
  norm_num

/-- Every value assigned to a shifted block is at most its endpoint. -/
theorem le_coarsePNDDyadicUpper_of_index {n k : Nat}
    (hindex : coarsePNDDyadicBlockIndex n = k) :
    n <= coarsePNDDyadicUpper k := by
  have hclog : Nat.clog 2 n <= coarsePNDDyadicExponent k := by
    simp only [coarsePNDDyadicBlockIndex, coarsePNDDyadicExponent] at hindex ⊢
    omega
  exact (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hclog)

/-- Outside block zero, the preceding binary endpoint is below every block
member. -/
theorem coarsePNDDyadicUpper_prev_lt {n k : Nat} (hk : 0 < k)
    (hindex : coarsePNDDyadicBlockIndex n = k) :
    2 ^ (coarsePNDDyadicBase + (k - 1)) < n := by
  have hclog : Nat.clog 2 n = coarsePNDDyadicBase + k := by
    simp only [coarsePNDDyadicBlockIndex] at hindex
    omega
  apply (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp
  rw [hclog]
  omega

/-! ## The endpoint count -/

/-- The real-valued three-branch majorant at a shifted endpoint. -/
def coarsePNDDyadicCountBound (k : Nat) : Real :=
  (coarsePNDDyadicUpper k : Real) ^ (127 / 128 : Real) +
    (coarsePNDDyadicUpper k : Real) *
      (coarsePNDDyadicExponent k : Real) ^ (-(7 / 2 : Real)) *
      powerfulNineSixteenthsMass +
    (coarsePNDDyadicUpper k : Real) /
      (coarsePNDDyadicExponent k : Real) ^ 4

theorem coarsePNDDyadicCountBound_nonneg (k : Nat) :
    0 <= coarsePNDDyadicCountBound k := by
  have he : (0 : Real) <= coarsePNDDyadicExponent k := Nat.cast_nonneg _
  have hU : (0 : Real) <= coarsePNDDyadicUpper k := Nat.cast_nonneg _
  have hmass : 0 <= powerfulNineSixteenthsMass :=
    powerfulNineSixteenthsMass_nonneg
  unfold coarsePNDDyadicCountBound
  positivity

theorem card_coarseSmoothPND_coarsePNDDyadicUpper_le (k : Nat) :
    ((coarseSmoothPND (coarsePNDDyadicUpper k)).card : Real) <=
      (coarsePNDDyadicUpper k : Real) ^ (127 / 128 : Real) := by
  let e := coarsePNDDyadicExponent k
  have he : 256 <= e := coarsePNDDyadicExponent_ge k
  have hsubset : coarseSmoothPND (2 ^ e) ⊆
      pndWithPrimeFactorsAtMost (2 ^ e) (rankinPolylogCutoff32 (2 ^ e)) :=
    coarseSmoothPND_subset_rankinPolylogCutoff32_two_pow he
  have hcard : ((coarseSmoothPND (2 ^ e)).card : Real) <=
      ((pndWithPrimeFactorsAtMost (2 ^ e)
        (rankinPolylogCutoff32 (2 ^ e))).card : Real) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hthreshold : coarsePNDRankinThreshold <= 2 ^ e := by
    simpa [e, coarsePNDDyadicUpper] using
      coarsePNDRankinThreshold_le_upper k
  simpa [e, coarsePNDDyadicUpper] using
    hcard.trans (coarsePNDRankinThreshold_spec hthreshold)

theorem coarsePowerfulCutoff_coarsePNDDyadicUpper (k : Nat) :
    coarsePowerfulCutoff (coarsePNDDyadicUpper k) =
      coarsePNDDyadicExponent k ^ 8 := by
  simp [coarsePowerfulCutoff]

theorem coarseDivisorCutoff_coarsePNDDyadicUpper (k : Nat) :
    coarseDivisorCutoff (coarsePNDDyadicUpper k) =
      coarsePNDDyadicExponent k ^ 4 := by
  simp [coarseDivisorCutoff]

theorem coarsePowerfulCutoff_rpow (k : Nat) :
    (coarsePowerfulCutoff (coarsePNDDyadicUpper k) : Real) ^
        (-(7 / 16 : Real)) =
      (coarsePNDDyadicExponent k : Real) ^ (-(7 / 2 : Real)) := by
  rw [coarsePowerfulCutoff_coarsePNDDyadicUpper, Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _) 8 (-(7 / 16 : Real))]
  norm_num

/-- The coarse three-way estimate becomes an explicit real endpoint bound on
every shifted block. -/
theorem pndCountThrough_coarsePNDDyadicUpper_le (k : Nat) :
    (pndCountThrough (coarsePNDDyadicUpper k) : Real) <=
      coarsePNDDyadicCountBound k := by
  let U := coarsePNDDyadicUpper k
  let e := coarsePNDDyadicExponent k
  have he : 16 <= coarseEll U := by
    rw [show coarseEll U = e by simp [U, e]]
    exact (coarsePNDDyadicExponent_ge k).trans' (by norm_num)
  have hcoarse := pndCountThrough_le_coarse_bound (x := U) he
  have hcoarseReal : (pndCountThrough U : Real) <=
      ((coarseSmoothPND U).card : Real) +
      ((pndLargePowerfulPartThrough U (coarsePowerfulCutoff U)).card : Real) +
      ((U / coarseDivisorCutoff U : Nat) : Real) := by
    exact_mod_cast hcoarse
  have hsmooth := card_coarseSmoothPND_coarsePNDDyadicUpper_le k
  have hQpos : 0 < coarsePowerfulCutoff U := by
    rw [show coarsePowerfulCutoff U = e ^ 8 by
      simp [U, e, coarsePowerfulCutoff]]
    exact pow_pos (by have := coarsePNDDyadicExponent_ge k; omega) _
  have hpowerful := card_pndLargePowerfulPartThrough_le_dirichletTail
    (x := U) (Q := coarsePowerfulCutoff U) hQpos
  have hpowerful' :
      ((pndLargePowerfulPartThrough U (coarsePowerfulCutoff U)).card : Real) <=
        (U : Real) * (e : Real) ^ (-(7 / 2 : Real)) *
          powerfulNineSixteenthsMass := by
    simpa [U, e, coarsePowerfulCutoff_rpow k] using hpowerful
  have hresidual : ((U / coarseDivisorCutoff U : Nat) : Real) <=
      (U : Real) / (e : Real) ^ 4 := by
    calc
      ((U / coarseDivisorCutoff U : Nat) : Real) <=
          (U : Real) / (coarseDivisorCutoff U : Real) := Nat.cast_div_le
      _ = (U : Real) / (e : Real) ^ 4 := by
        rw [show coarseDivisorCutoff U = e ^ 4 by
          simp [U, e, coarseDivisorCutoff], Nat.cast_pow]
  unfold coarsePNDDyadicCountBound
  exact hcoarseReal.trans
    (add_le_add (add_le_add hsmooth hpowerful') hresidual)

/-! ## Pointwise block weights -/

/-- A uniform pointwise weight bound inside each shifted block. -/
def coarsePNDDyadicPointBound (k : Nat) : Real :=
  if k = 0 then
    1 + Real.log (coarsePNDDyadicUpper k : Real)
  else
    2 * (1 + Real.log (coarsePNDDyadicUpper k : Real)) /
      (coarsePNDDyadicUpper k : Real)

theorem coarsePNDDyadicPointBound_nonneg (k : Nat) :
    0 <= coarsePNDDyadicPointBound k := by
  have hU : (1 : Real) <= coarsePNDDyadicUpper k := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (coarsePNDDyadicUpper_pos k).ne')
  have hlog : 0 <= Real.log (coarsePNDDyadicUpper k : Real) :=
    Real.log_nonneg hU
  simp only [coarsePNDDyadicPointBound]
  split <;> positivity

theorem weightedPND_le_coarsePNDDyadicPointBound {n k : Nat}
    (hnPND : PND n) (hindex : coarsePNDDyadicBlockIndex n = k) :
    weightedPND n <= coarsePNDDyadicPointBound k := by
  have hn : 0 < n := hnPND.1.1
  have hnReal : (0 : Real) < n := by exact_mod_cast hn
  have hnOne : (1 : Real) <= n := by exact_mod_cast hn
  have hU : n <= coarsePNDDyadicUpper k :=
    le_coarsePNDDyadicUpper_of_index hindex
  have hlogNonneg : 0 <= Real.log (n : Real) := Real.log_nonneg hnOne
  have hlogLe : Real.log (n : Real) <=
      Real.log (coarsePNDDyadicUpper k : Real) := by
    apply Real.log_le_log
    · exact_mod_cast hn
    · exact_mod_cast hU
  have hnumNonneg : 0 <= 1 + Real.log (n : Real) := by positivity
  have hnumLe : 1 + Real.log (n : Real) <=
      1 + Real.log (coarsePNDDyadicUpper k : Real) := by linarith
  rw [weightedPND, if_pos hnPND]
  by_cases hk : k = 0
  · rw [coarsePNDDyadicPointBound, if_pos hk]
    exact (div_le_self hnumNonneg hnOne).trans hnumLe
  · rw [coarsePNDDyadicPointBound, if_neg hk]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hlower : 2 ^ (coarsePNDDyadicBase + (k - 1)) < n :=
      coarsePNDDyadicUpper_prev_lt hkpos hindex
    have hupperEq : coarsePNDDyadicUpper k =
        2 * 2 ^ (coarsePNDDyadicBase + (k - 1)) := by
      rw [coarsePNDDyadicUpper, coarsePNDDyadicExponent,
        show coarsePNDDyadicBase + k =
          (coarsePNDDyadicBase + (k - 1)) + 1 by omega,
        pow_succ]
      ring
    have hupperLe : coarsePNDDyadicUpper k <= 2 * n := by
      rw [hupperEq]
      exact Nat.mul_le_mul_left 2 hlower.le
    have hupperPos : (0 : Real) < coarsePNDDyadicUpper k := by
      exact_mod_cast coarsePNDDyadicUpper_pos k
    have hinvBound : (1 : Real) / n <=
        2 / (coarsePNDDyadicUpper k : Real) := by
      apply (div_le_div_iff₀ hnReal hupperPos).2
      norm_num
      exact_mod_cast hupperLe
    calc
      (1 + Real.log (n : Real)) / (n : Real) =
          (1 + Real.log (n : Real)) * (1 / (n : Real)) := by ring
      _ <= (1 + Real.log (coarsePNDDyadicUpper k : Real)) *
          (2 / (coarsePNDDyadicUpper k : Real)) := by
        exact mul_le_mul hnumLe hinvBound (by positivity)
          (hnumNonneg.trans hnumLe)
      _ = 2 * (1 + Real.log (coarsePNDDyadicUpper k : Real)) /
          (coarsePNDDyadicUpper k : Real) := by ring

/-! ## Summable numerical majorants -/

/-- The geometric ratio contributed by the smooth branch. -/
def coarsePNDGeometricRatio : Real :=
  Real.exp (-(Real.log 2 / 128))

theorem coarsePNDGeometricRatio_norm_lt_one :
    ‖coarsePNDGeometricRatio‖ < 1 := by
  rw [coarsePNDGeometricRatio, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- The smooth-branch block series before shifting. -/
def coarsePNDSmoothSeries (e : Nat) : Real :=
  2 * (1 + (e : Real) * Real.log 2) * coarsePNDGeometricRatio ^ e

theorem coarsePNDSmoothSeries_summable : Summable coarsePNDSmoothSeries := by
  have hgeom : Summable (fun e : Nat => coarsePNDGeometricRatio ^ e) :=
    summable_geometric_of_norm_lt_one coarsePNDGeometricRatio_norm_lt_one
  have hlinear : Summable
      (fun e : Nat => (e : Real) * coarsePNDGeometricRatio ^ e) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one
      (R := Real) 1 coarsePNDGeometricRatio_norm_lt_one
  refine ((hgeom.mul_left 2).add
    (hlinear.mul_left (2 * Real.log 2))).congr ?_
  intro e
  simp only [coarsePNDSmoothSeries]
  ring

/-- The large-powerful-part block series before shifting. -/
def coarsePNDPowerfulSeries (e : Nat) : Real :=
  4 * powerfulNineSixteenthsMass * (e : Real) ^ (-(5 / 2 : Real))

theorem coarsePNDPowerfulSeries_summable :
    Summable coarsePNDPowerfulSeries := by
  exact (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 2 : Real) < -1)).mul_left
    (4 * powerfulNineSixteenthsMass)

/-- The quotient-injection residual block series before shifting. -/
def coarsePNDResidualSeries (e : Nat) : Real := 4 / (e : Real) ^ 3

theorem coarsePNDResidualSeries_summable :
    Summable coarsePNDResidualSeries := by
  have hp : Summable (fun e : Nat => (1 : Real) / (e : Real) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine (hp.mul_left 4).congr ?_
  intro e
  simp only [coarsePNDResidualSeries, div_eq_mul_inv]
  ring

/-- Sum of the three numerical block majorants. -/
def coarsePNDSeries (e : Nat) : Real :=
  coarsePNDSmoothSeries e + coarsePNDPowerfulSeries e +
    coarsePNDResidualSeries e

theorem coarsePNDSeries_nonneg (e : Nat) : 0 <= coarsePNDSeries e := by
  have hmass : 0 <= powerfulNineSixteenthsMass :=
    powerfulNineSixteenthsMass_nonneg
  unfold coarsePNDSeries coarsePNDSmoothSeries coarsePNDPowerfulSeries
    coarsePNDResidualSeries coarsePNDGeometricRatio
  positivity

theorem coarsePNDSeries_summable : Summable coarsePNDSeries :=
  (coarsePNDSmoothSeries_summable.add coarsePNDPowerfulSeries_summable).add
    coarsePNDResidualSeries_summable

theorem coarsePNDDyadicUpper_rpow_neg_one_over_128 (k : Nat) :
    (coarsePNDDyadicUpper k : Real) ^ (-(1 / 128 : Real)) =
      coarsePNDGeometricRatio ^ coarsePNDDyadicExponent k := by
  have hU : (0 : Real) < coarsePNDDyadicUpper k := by
    exact_mod_cast coarsePNDDyadicUpper_pos k
  rw [Real.rpow_def_of_pos hU, log_coarsePNDDyadicUpper,
    coarsePNDGeometricRatio, ← Real.exp_nat_mul]
  congr 1
  ring

theorem one_add_log_upper_le_two_exponent (k : Nat) :
    1 + Real.log (coarsePNDDyadicUpper k : Real) <=
      2 * (coarsePNDDyadicExponent k : Real) := by
  have heOne : (1 : Real) <= coarsePNDDyadicExponent k := by
    exact_mod_cast (show 1 <= coarsePNDDyadicExponent k from
      (by have := coarsePNDDyadicExponent_ge k; omega))
  have hlogTwo : Real.log 2 <= 1 := by
    have h :=
      Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
    norm_num at h
    exact h
  rw [log_coarsePNDDyadicUpper]
  have hmul := mul_le_mul_of_nonneg_left hlogTwo
    (Nat.cast_nonneg (coarsePNDDyadicExponent k))
  linarith

/-- After endpoint cancellation, every noninitial block is bounded by the
sum of the three summable numerical series. -/
theorem coarsePNDDyadic_count_mul_point_le_series {k : Nat} (hk : k ≠ 0) :
    coarsePNDDyadicCountBound k * coarsePNDDyadicPointBound k <=
      coarsePNDSeries (coarsePNDDyadicExponent k) := by
  let U : Real := coarsePNDDyadicUpper k
  let e : Real := coarsePNDDyadicExponent k
  have hU : 0 < U := by
    dsimp [U]
    exact_mod_cast coarsePNDDyadicUpper_pos k
  have hUne : U ≠ 0 := hU.ne'
  have he : 0 < e := by
    dsimp [e]
    exact_mod_cast (show 0 < coarsePNDDyadicExponent k from
      lt_of_lt_of_le (by norm_num) (coarsePNDDyadicExponent_ge k))
  have hnum : 2 * (1 + Real.log U) <= 4 * e := by
    have h := one_add_log_upper_le_two_exponent k
    change 1 + Real.log U <= 2 * e at h
    linarith
  have hlogU : Real.log U = e * Real.log 2 := by
    simpa [U, e] using log_coarsePNDDyadicUpper k
  have hsmooth :
      U ^ (127 / 128 : Real) *
          (2 * (1 + Real.log U) / U) <=
        coarsePNDSmoothSeries (coarsePNDDyadicExponent k) := by
    apply le_of_eq
    calc
      U ^ (127 / 128 : Real) * (2 * (1 + Real.log U) / U) =
          2 * (1 + Real.log U) * (U ^ (127 / 128 : Real) / U) := by ring
      _ = 2 * (1 + Real.log U) * U ^ (-(1 / 128 : Real)) := by
        rw [← Real.rpow_sub_one hUne]
        norm_num
      _ = coarsePNDSmoothSeries (coarsePNDDyadicExponent k) := by
        rw [coarsePNDDyadicUpper_rpow_neg_one_over_128]
        simp only [coarsePNDSmoothSeries]
        rw [hlogU]
  have hcombine :
      e * e ^ (-(7 / 2 : Real)) = e ^ (-(5 / 2 : Real)) := by
    calc
      e * e ^ (-(7 / 2 : Real)) = e ^ (1 : Real) * e ^ (-(7 / 2 : Real)) := by
        rw [Real.rpow_one]
      _ = e ^ ((1 : Real) + -(7 / 2 : Real)) := by
        rw [Real.rpow_add he]
      _ = e ^ (-(5 / 2 : Real)) := by norm_num
  have hpowerful :
      (U * e ^ (-(7 / 2 : Real)) * powerfulNineSixteenthsMass) *
          (2 * (1 + Real.log U) / U) <=
        coarsePNDPowerfulSeries (coarsePNDDyadicExponent k) := by
    have hfactor : 0 <= e ^ (-(7 / 2 : Real)) *
        powerfulNineSixteenthsMass :=
      mul_nonneg (Real.rpow_nonneg he.le _) powerfulNineSixteenthsMass_nonneg
    calc
      (U * e ^ (-(7 / 2 : Real)) * powerfulNineSixteenthsMass) *
          (2 * (1 + Real.log U) / U) =
          (2 * (1 + Real.log U)) *
            (e ^ (-(7 / 2 : Real)) * powerfulNineSixteenthsMass) := by
        field_simp
      _ <= (4 * e) *
          (e ^ (-(7 / 2 : Real)) * powerfulNineSixteenthsMass) :=
        mul_le_mul_of_nonneg_right hnum hfactor
      _ = coarsePNDPowerfulSeries (coarsePNDDyadicExponent k) := by
        simp only [coarsePNDPowerfulSeries]
        change (4 * e) * (e ^ (-(7 / 2 : Real)) *
          powerfulNineSixteenthsMass) =
          4 * powerfulNineSixteenthsMass * e ^ (-(5 / 2 : Real))
        rw [← hcombine]
        ring
  have hresidual :
      (U / e ^ 4) * (2 * (1 + Real.log U) / U) <=
        coarsePNDResidualSeries (coarsePNDDyadicExponent k) := by
    calc
      (U / e ^ 4) * (2 * (1 + Real.log U) / U) =
          (2 * (1 + Real.log U)) / e ^ 4 := by
        field_simp
      _ <= (4 * e) / e ^ 4 := by
        exact div_le_div_of_nonneg_right hnum (pow_nonneg he.le 4)
      _ = coarsePNDResidualSeries (coarsePNDDyadicExponent k) := by
        simp only [coarsePNDResidualSeries]
        change (4 * e) / e ^ 4 = 4 / e ^ 3
        field_simp
  rw [coarsePNDDyadicPointBound, if_neg hk]
  unfold coarsePNDDyadicCountBound coarsePNDSeries
  change (U ^ (127 / 128 : Real) +
      U * e ^ (-(7 / 2 : Real)) * powerfulNineSixteenthsMass + U / e ^ 4) *
      (2 * (1 + Real.log U) / U) <= _
  calc
    (U ^ (127 / 128 : Real) +
        U * e ^ (-(7 / 2 : Real)) * powerfulNineSixteenthsMass + U / e ^ 4) *
        (2 * (1 + Real.log U) / U) =
      U ^ (127 / 128 : Real) * (2 * (1 + Real.log U) / U) +
        (U * e ^ (-(7 / 2 : Real)) * powerfulNineSixteenthsMass) *
          (2 * (1 + Real.log U) / U) +
        (U / e ^ 4) * (2 * (1 + Real.log U) / U) := by ring
    _ <= coarsePNDSmoothSeries (coarsePNDDyadicExponent k) +
        coarsePNDPowerfulSeries (coarsePNDDyadicExponent k) +
        coarsePNDResidualSeries (coarsePNDDyadicExponent k) :=
      add_le_add (add_le_add hsmooth hpowerful) hresidual

/-! ## Block summation -/

/-- The block majorant has one finite initial term and the summable series on
all later blocks. -/
def coarsePNDDyadicBlockMajorant (k : Nat) : Real :=
  if k = 0 then
    coarsePNDDyadicCountBound k * coarsePNDDyadicPointBound k
  else
    coarsePNDSeries (coarsePNDDyadicExponent k)

theorem coarsePNDDyadicBlockMajorant_nonneg (k : Nat) :
    0 <= coarsePNDDyadicBlockMajorant k := by
  simp only [coarsePNDDyadicBlockMajorant]
  split
  · exact mul_nonneg (coarsePNDDyadicCountBound_nonneg k)
      (coarsePNDDyadicPointBound_nonneg k)
  · exact coarsePNDSeries_nonneg _

theorem coarsePNDDyadicBlockMajorant_summable :
    Summable coarsePNDDyadicBlockMajorant := by
  have hshift : Summable (fun k : Nat =>
      coarsePNDSeries (k + (coarsePNDDyadicBase + 1))) :=
    (summable_nat_add_iff
      (f := coarsePNDSeries) (coarsePNDDyadicBase + 1)).mpr
      coarsePNDSeries_summable
  have htail : Summable (fun k : Nat =>
      coarsePNDDyadicBlockMajorant (k + 1)) := by
    refine hshift.congr ?_
    intro k
    simp [coarsePNDDyadicBlockMajorant, coarsePNDDyadicExponent,
      Nat.add_left_comm]
  exact (summable_nat_add_iff (f := coarsePNDDyadicBlockMajorant) 1).mp htail

/-- Any finite part of one block is controlled by the endpoint count times
the pointwise weight bound. -/
theorem coarsePNDDyadicBlock_sum_le_count_mul_point (k : Nat)
    (s : Finset Nat) (hindex : ∀ n ∈ s, coarsePNDDyadicBlockIndex n = k) :
    s.sum weightedPND <=
      coarsePNDDyadicCountBound k * coarsePNDDyadicPointBound k := by
  classical
  have hfilter : (s.filter PND).sum weightedPND = s.sum weightedPND := by
    apply Finset.sum_filter_of_ne
    intro n _ hnzero
    by_contra hnot
    exact hnzero (by simp [weightedPND, hnot])
  have hcardNat : (s.filter PND).card <=
      pndCountThrough (coarsePNDDyadicUpper k) := by
    apply pndFiltered_card_le_countThrough
    intro n hn
    exact le_coarsePNDDyadicUpper_of_index (hindex n hn)
  have hcardReal : ((s.filter PND).card : Real) <=
      coarsePNDDyadicCountBound k := by
    have hcardCast : ((s.filter PND).card : Real) <=
        (pndCountThrough (coarsePNDDyadicUpper k) : Real) := by
      exact_mod_cast hcardNat
    exact hcardCast.trans (pndCountThrough_coarsePNDDyadicUpper_le k)
  calc
    s.sum weightedPND = (s.filter PND).sum weightedPND := hfilter.symm
    _ <= (s.filter PND).card • coarsePNDDyadicPointBound k := by
      exact Finset.sum_le_card_nsmul _ _ _ fun n hn => by
        have hnData := Finset.mem_filter.mp hn
        exact weightedPND_le_coarsePNDDyadicPointBound hnData.2
          (hindex n hnData.1)
    _ = ((s.filter PND).card : Real) * coarsePNDDyadicPointBound k := by
      simp [nsmul_eq_mul]
    _ <= coarsePNDDyadicCountBound k * coarsePNDDyadicPointBound k :=
      mul_le_mul_of_nonneg_right hcardReal
        (coarsePNDDyadicPointBound_nonneg k)

theorem coarsePNDDyadicBlock_sum_le_majorant (k : Nat) (s : Finset Nat)
    (hindex : ∀ n ∈ s, coarsePNDDyadicBlockIndex n = k) :
    s.sum weightedPND <= coarsePNDDyadicBlockMajorant k := by
  have hblock := coarsePNDDyadicBlock_sum_le_count_mul_point k s hindex
  by_cases hk : k = 0
  · simpa [coarsePNDDyadicBlockMajorant, hk] using hblock
  · exact hblock.trans (by
      simpa [coarsePNDDyadicBlockMajorant, hk] using
        coarsePNDDyadic_count_mul_point_le_series hk)

/-- The weighted primitive-nondeficient series is summable without any
external counting hypothesis. -/
theorem unconditionalWeightedPNDSummable : Summable weightedPND := by
  apply summable_of_block_bounds coarsePNDDyadicBlockIndex weightedPND_nonneg
    coarsePNDDyadicBlockMajorant_nonneg
    coarsePNDDyadicBlockMajorant_summable
  intro k s hs
  exact coarsePNDDyadicBlock_sum_le_majorant k s hs

end

end LeanProofs.E469.Main
