-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/SmoothRankinCounting.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.SmoothCounting
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rankin bounds for smooth PND integers

This module gives an elementary Rankin bound for finite smooth-number sets.
The completely multiplicative weight is evaluated by a finite Euler product,
and that product is bounded by a harmonic sum.  The result is designed for a
polylogarithmic largest-prime cutoff.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-! ## The multiplicative Rankin weight -/

/-- The real power of the natural-number embedding as a monoid homomorphism. -/
def natRpowMonoidHom (r : Real) : Nat →* Real where
  toFun n := (n : Real) ^ r
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

@[simp]
theorem natRpowMonoidHom_apply (r : Real) (n : Nat) :
    natRpowMonoidHom r n = (n : Real) ^ r := rfl

/-- The finite Euler product associated with the Rankin exponent
`delta - 1`. -/
def smoothRankinEulerProduct (delta : Real) (y : Nat) : Real :=
  ∏ p ∈ (y + 1).primesBelow, (1 - (p : Real) ^ (delta - 1))⁻¹

/-- For `0 < delta < 1`, the Rankin weight at every prime lies strictly
between zero and one. -/
theorem prime_rankinWeight_pos_lt_one {delta : Real}
    (_hdelta_pos : 0 < delta) (hdelta_lt_one : delta < 1)
    {p : Nat} (hp : p.Prime) :
    0 < (p : Real) ^ (delta - 1) ∧ (p : Real) ^ (delta - 1) < 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (sub_neg.mpr hdelta_lt_one)

/-- The finite Euler product is exactly the sum of the Rankin weight over all
positive `(y + 1)`-smooth integers. -/
theorem hasSum_rankinWeight_smoothNumbers {delta : Real}
    (hdelta_pos : 0 < delta) (hdelta_lt_one : delta < 1) (y : Nat) :
    HasSum
      (fun m : (y + 1).smoothNumbers => (m.1 : Real) ^ (delta - 1))
      (smoothRankinEulerProduct delta y) := by
  have hprime : ∀ {p : Nat}, p.Prime →
      ‖natRpowMonoidHom (delta - 1) p‖ < 1 := by
    intro p hp
    rw [natRpowMonoidHom_apply, Real.norm_eq_abs,
      abs_of_pos (prime_rankinWeight_pos_lt_one
        hdelta_pos hdelta_lt_one hp).1]
    exact (prime_rankinWeight_pos_lt_one
      hdelta_pos hdelta_lt_one hp).2
  simpa [smoothRankinEulerProduct] using
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := natRpowMonoidHom (delta - 1)) hprime (y + 1)).2

/-! ## Embedding a finite smooth set in the Euler-product subtype -/

/-- The smooth numbers through `x`, regarded as a finite set in the subtype
of all `k`-smooth positive integers. -/
def smoothNumbersUpToInSmooth (x k : Nat) : Finset k.smoothNumbers :=
  (Nat.smoothNumbersUpTo x k).attach.map
    { toFun := fun n =>
        ⟨n.1, (Nat.mem_smoothNumbersUpTo.mp n.2).2⟩
      inj' := by
        intro m n h
        apply Subtype.ext
        exact congrArg (fun z : k.smoothNumbers => z.1) h }

@[simp]
theorem card_smoothNumbersUpToInSmooth (x k : Nat) :
    (smoothNumbersUpToInSmooth x k).card =
      (Nat.smoothNumbersUpTo x k).card := by
  simp [smoothNumbersUpToInSmooth]

theorem mem_smoothNumbersUpToInSmooth_le {x k : Nat}
    {m : k.smoothNumbers} (hm : m ∈ smoothNumbersUpToInSmooth x k) :
    m.1 ≤ x := by
  simp only [smoothNumbersUpToInSmooth, Finset.mem_map] at hm
  obtain ⟨n, _, hn⟩ := hm
  subst m
  exact (Nat.mem_smoothNumbersUpTo.mp n.2).1

/-! ## The finite Rankin inequality -/

/-- The cardinality of a finite smooth-number set is bounded by the Rankin
power times its finite Euler product. -/
theorem card_smoothNumbersUpTo_rankin_le {x y : Nat} {delta : Real}
    (_hx : 0 < x) (hdelta_pos : 0 < delta) (hdelta_lt_one : delta < 1) :
    ((Nat.smoothNumbersUpTo x (y + 1)).card : Real) ≤
      (x : Real) ^ (1 - delta) * smoothRankinEulerProduct delta y := by
  let s : Real := 1 - delta
  let terms := smoothNumbersUpToInSmooth x (y + 1)
  have hs_pos : 0 < s := sub_pos.mpr hdelta_lt_one
  have hEuler := hasSum_rankinWeight_smoothNumbers
    hdelta_pos hdelta_lt_one y
  have hnonneg (m : (y + 1).smoothNumbers) :
      0 ≤ (m.1 : Real) ^ (delta - 1) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpoint (m : (y + 1).smoothNumbers) (hm : m ∈ terms) :
      1 ≤ (x : Real) ^ s * (m.1 : Real) ^ (delta - 1) := by
    have hmPos : 0 < m.1 :=
      Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers m.2)
    have hmx : m.1 ≤ x := mem_smoothNumbersUpToInSmooth_le hm
    have hpow : (m.1 : Real) ^ s ≤ (x : Real) ^ s := by
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hmx) hs_pos.le
    calc
      1 = (m.1 : Real) ^ s * (m.1 : Real) ^ (delta - 1) := by
        rw [← Real.rpow_add (by exact_mod_cast hmPos)]
        simp [s]
      _ ≤ (x : Real) ^ s * (m.1 : Real) ^ (delta - 1) :=
        mul_le_mul_of_nonneg_right hpow (hnonneg m)
  calc
    ((Nat.smoothNumbersUpTo x (y + 1)).card : Real) =
        ∑ m ∈ terms, (1 : Real) := by
      simp [terms]
    _ ≤ ∑ m ∈ terms,
        (x : Real) ^ s * (m.1 : Real) ^ (delta - 1) := by
      exact Finset.sum_le_sum fun m hm => hpoint m hm
    _ = (x : Real) ^ s *
        ∑ m ∈ terms, (m.1 : Real) ^ (delta - 1) := by
      rw [Finset.mul_sum]
    _ ≤ (x : Real) ^ s * smoothRankinEulerProduct delta y := by
      apply mul_le_mul_of_nonneg_left _
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (hEuler.summable.sum_le_tsum terms
        (fun m _ => hnonneg m)).trans_eq hEuler.tsum_eq
    _ = (x : Real) ^ (1 - delta) *
        smoothRankinEulerProduct delta y := rfl

/-- The corresponding finite Rankin inequality for the PND
small-largest-prime family. -/
theorem card_pndWithPrimeFactorsAtMost_rankin_le {x y : Nat} {delta : Real}
    (hx : 0 < x) (hdelta_pos : 0 < delta) (hdelta_lt_one : delta < 1) :
    ((pndWithPrimeFactorsAtMost x y).card : Real) ≤
      (x : Real) ^ (1 - delta) * smoothRankinEulerProduct delta y := by
  have hcard : ((pndWithPrimeFactorsAtMost x y).card : Real) ≤
      ((Nat.smoothNumbersUpTo x (y + 1)).card : Real) := by
    exact_mod_cast card_pndWithPrimeFactorsAtMost_le_smoothNumbersUpTo x y
  exact hcard.trans
    (card_smoothNumbersUpTo_rankin_le hx hdelta_pos hdelta_lt_one)

/-! ## An explicit Euler-product majorant -/

/-- A fixed bound for the geometric denominators when `delta ≤ 1 / 2`. -/
def rankinEulerConstant : Real :=
  (1 - (2 : Real) ^ (-(1 / 2 : Real)))⁻¹

theorem rankinEulerConstant_pos : 0 < rankinEulerConstant := by
  apply inv_pos.mpr
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by norm_num))

/-- A logarithmic majorant for a single geometric factor. -/
theorem inv_one_sub_le_exp_rankinEulerConstant_mul {u : Real}
    (hu_nonneg : 0 ≤ u)
    (hu_le : u ≤ (2 : Real) ^ (-(1 / 2 : Real))) :
    (1 - u)⁻¹ ≤ Real.exp (rankinEulerConstant * u) := by
  let c : Real := (2 : Real) ^ (-(1 / 2 : Real))
  have hc_lt_one : c < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hden_pos : 0 < 1 - u := sub_pos.mpr (hu_le.trans_lt hc_lt_one)
  have hcden_pos : 0 < 1 - c := sub_pos.mpr hc_lt_one
  have hlog : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
    linarith [Real.one_sub_inv_le_log_of_pos hden_pos]
  have hrewrite : (1 - u)⁻¹ - 1 = u * (1 - u)⁻¹ := by
    field_simp
    ring
  have hinv : (1 - u)⁻¹ ≤ (1 - c)⁻¹ := by
    exact (inv_le_inv₀ hden_pos hcden_pos).2 (sub_le_sub_left hu_le 1)
  have hexponent : -Real.log (1 - u) ≤ rankinEulerConstant * u := by
    calc
      -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := hlog
      _ = u * (1 - u)⁻¹ := hrewrite
      _ ≤ u * (1 - c)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hu_nonneg
      _ = rankinEulerConstant * u := by
        simp [rankinEulerConstant, c, mul_comm]
  calc
    (1 - u)⁻¹ = Real.exp (-Real.log (1 - u)) := by
      rw [Real.exp_neg, Real.exp_log hden_pos]
    _ ≤ Real.exp (rankinEulerConstant * u) :=
      Real.exp_le_exp.mpr hexponent

/-- A prime Rankin weight is bounded by the fixed half-power reference
weight whenever `delta ≤ 1 / 2`. -/
theorem prime_rankinWeight_le_half_reference {delta : Real}
    (hdelta_le_half : delta ≤ 1 / 2) {p : Nat} (hp : p.Prime) :
    (p : Real) ^ (delta - 1) ≤ (2 : Real) ^ (-(1 / 2 : Real)) := by
  calc
    (p : Real) ^ (delta - 1) ≤ (p : Real) ^ (-(1 / 2 : Real)) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast hp.one_le
      · linarith
    _ ≤ (2 : Real) ^ (-(1 / 2 : Real)) := by
      exact Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by exact_mod_cast hp.two_le) (by norm_num)

/-- The sum of prime Rankin weights below `y + 1` has an elementary
harmonic majorant. -/
theorem sum_prime_rankinWeight_le {y : Nat} {delta : Real}
    (hdelta_nonneg : 0 ≤ delta) :
    (∑ p ∈ (y + 1).primesBelow, (p : Real) ^ (delta - 1)) ≤
      (y : Real) ^ delta * (1 + Real.log (y : Real)) := by
  have hsubset : (y + 1).primesBelow ⊆ Finset.Icc 1 y := by
    intro p hp
    have hpData := Nat.mem_primesBelow.mp hp
    exact Finset.mem_Icc.mpr ⟨hpData.2.one_le, Nat.lt_succ_iff.mp hpData.1⟩
  calc
    (∑ p ∈ (y + 1).primesBelow, (p : Real) ^ (delta - 1)) ≤
        ∑ n ∈ Finset.Icc 1 y, (n : Real) ^ (delta - 1) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ∑ n ∈ Finset.Icc 1 y,
        (y : Real) ^ delta * (n : Real)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      have hnData := Finset.mem_Icc.mp hn
      have hnPos : 0 < (n : Real) := by exact_mod_cast hnData.1
      have hpow : (n : Real) ^ delta ≤ (y : Real) ^ delta := by
        exact Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast hnData.2) hdelta_nonneg
      rw [Real.rpow_sub_one (ne_of_gt hnPos), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hnPos.le)
    _ = (y : Real) ^ delta * (harmonic y : Real) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp only [Finset.mul_sum]
    _ ≤ (y : Real) ^ delta * (1 + Real.log (y : Real)) := by
      exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log y)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The finite Euler product has a fully explicit elementary majorant. -/
theorem smoothRankinEulerProduct_le {y : Nat} {delta : Real}
    (hdelta_nonneg : 0 ≤ delta) (hdelta_le_half : delta ≤ 1 / 2) :
    smoothRankinEulerProduct delta y ≤
      Real.exp (rankinEulerConstant * (y : Real) ^ delta *
        (1 + Real.log (y : Real))) := by
  calc
    smoothRankinEulerProduct delta y ≤
        ∏ p ∈ (y + 1).primesBelow,
          Real.exp (rankinEulerConstant * (p : Real) ^ (delta - 1)) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr
          (prime_rankinWeight_le_half_reference hdelta_le_half
            (Nat.prime_of_mem_primesBelow hp) |>.trans
              (Real.rpow_lt_one_of_one_lt_of_neg
                (by norm_num) (by norm_num)).le))
      · intro p hp
        have hpPrime := Nat.prime_of_mem_primesBelow hp
        exact inv_one_sub_le_exp_rankinEulerConstant_mul
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (prime_rankinWeight_le_half_reference hdelta_le_half hpPrime)
    _ = Real.exp
        (∑ p ∈ (y + 1).primesBelow,
          rankinEulerConstant * (p : Real) ^ (delta - 1)) := by
      rw [Real.exp_sum]
    _ ≤ Real.exp (rankinEulerConstant * (y : Real) ^ delta *
        (1 + Real.log (y : Real))) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left
          (sum_prime_rankinWeight_le (y := y) hdelta_nonneg)
          rankinEulerConstant_pos.le)

/-- Combined finite smooth-number bound with no external smooth-number
estimate. -/
theorem card_smoothNumbersUpTo_rankin_exp_le {x y : Nat} {delta : Real}
    (hx : 0 < x) (hdelta_pos : 0 < delta) (hdelta_le_half : delta ≤ 1 / 2) :
    ((Nat.smoothNumbersUpTo x (y + 1)).card : Real) ≤
      (x : Real) ^ (1 - delta) *
        Real.exp (rankinEulerConstant * (y : Real) ^ delta *
          (1 + Real.log (y : Real))) := by
  exact (card_smoothNumbersUpTo_rankin_le hx hdelta_pos
    (hdelta_le_half.trans_lt (by norm_num))).trans
      (mul_le_mul_of_nonneg_left
        (smoothRankinEulerProduct_le hdelta_pos.le hdelta_le_half)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Combined finite PND bound with no external smooth-number estimate. -/
theorem card_pndWithPrimeFactorsAtMost_rankin_exp_le
    {x y : Nat} {delta : Real}
    (hx : 0 < x) (hdelta_pos : 0 < delta) (hdelta_le_half : delta ≤ 1 / 2) :
    ((pndWithPrimeFactorsAtMost x y).card : Real) ≤
      (x : Real) ^ (1 - delta) *
        Real.exp (rankinEulerConstant * (y : Real) ^ delta *
          (1 + Real.log (y : Real))) := by
  exact (card_pndWithPrimeFactorsAtMost_rankin_le hx hdelta_pos
    (hdelta_le_half.trans_lt (by norm_num))).trans
      (mul_le_mul_of_nonneg_left
        (smoothRankinEulerProduct_le hdelta_pos.le hdelta_le_half)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-! ## A fixed polylogarithmic cutoff -/

/-- The eighth-power logarithmic cutoff used for the concrete Rankin
specialization. -/
def rankinPolylogCutoff (x : Nat) : Nat :=
  Nat.floor (Real.log (x : Real) ^ 8)

/-- Past two explicit inequalities on `log x`, the Euler-product exponent at
the eighth-power logarithmic cutoff is at most `log x / 32`. -/
theorem rankinPolylog_eulerExponent_le {x : Nat}
    (hlog : 1 ≤ Real.log (x : Real))
    (hroot : 1056 * rankinEulerConstant ≤
      Real.log (x : Real) ^ (1 / 4 : Real)) :
    rankinEulerConstant * (rankinPolylogCutoff x : Real) ^ (1 / 16 : Real) *
        (1 + Real.log (rankinPolylogCutoff x : Real)) ≤
      (1 / 32 : Real) * Real.log (x : Real) := by
  let L : Real := Real.log (x : Real)
  let Y : Nat := rankinPolylogCutoff x
  have hL : 1 ≤ L := hlog
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLnonneg : 0 ≤ L := hLpos.le
  have hLpow : 1 ≤ L ^ 8 := by
    exact one_le_pow₀ hL
  have hYpos : 0 < Y := by
    exact Nat.floor_pos.mpr hLpow
  have hYposReal : 0 < (Y : Real) := by exact_mod_cast hYpos
  have hYoneReal : 1 ≤ (Y : Real) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hYpos.ne')
  have hlogY_nonneg : 0 ≤ Real.log (Y : Real) :=
    Real.log_nonneg hYoneReal
  have hYle : (Y : Real) ≤ L ^ 8 := by
    simpa [Y, rankinPolylogCutoff, L] using
      (Nat.floor_le (pow_nonneg hLnonneg 8))
  have hYdelta : (Y : Real) ^ (1 / 16 : Real) ≤
      L ^ (1 / 2 : Real) := by
    calc
      (Y : Real) ^ (1 / 16 : Real) ≤
          (L ^ 8) ^ (1 / 16 : Real) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hYle (by norm_num)
      _ = L ^ (1 / 2 : Real) := by
        rw [← Real.rpow_natCast_mul hLnonneg]
        norm_num
  have hlogY : Real.log (Y : Real) ≤ 8 * Real.log L := by
    calc
      Real.log (Y : Real) ≤ Real.log (L ^ 8) :=
        Real.strictMonoOn_log.monotoneOn hYposReal (pow_pos hLpos 8) hYle
      _ = 8 * Real.log L := Real.log_pow L 8
  have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogL : Real.log L ≤ 4 * L ^ (1 / 4 : Real) := by
    calc
      Real.log L ≤ L ^ (1 / 4 : Real) / (1 / 4 : Real) :=
        Real.log_le_rpow_div hLnonneg (by norm_num)
      _ = 4 * L ^ (1 / 4 : Real) := by ring
  have hhalf_le_threeQuarter :
      L ^ (1 / 2 : Real) ≤ L ^ (3 / 4 : Real) := by
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hhalf_mul_quarter :
      L ^ (1 / 2 : Real) * L ^ (1 / 4 : Real) =
        L ^ (3 / 4 : Real) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hthreeQuarter_mul_quarter :
      L ^ (3 / 4 : Real) * L ^ (1 / 4 : Real) = L := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hcore :
      (Y : Real) ^ (1 / 16 : Real) * (1 + Real.log (Y : Real)) ≤
        33 * L ^ (3 / 4 : Real) := by
    have hlogY' :
        1 + Real.log (Y : Real) ≤ 1 + 8 * Real.log L := by
      linarith
    have hlogL' :
        8 * Real.log L ≤ 8 * (4 * L ^ (1 / 4 : Real)) := by
      exact mul_le_mul_of_nonneg_left hlogL (by norm_num)
    calc
      (Y : Real) ^ (1 / 16 : Real) * (1 + Real.log (Y : Real)) ≤
          L ^ (1 / 2 : Real) * (1 + 8 * Real.log L) := by
        exact mul_le_mul hYdelta hlogY'
          (add_nonneg zero_le_one hlogY_nonneg)
          (Real.rpow_nonneg hLnonneg _)
      _ ≤ L ^ (1 / 2 : Real) *
          (1 + 8 * (4 * L ^ (1 / 4 : Real))) := by
        exact mul_le_mul_of_nonneg_left
          (by linarith) (Real.rpow_nonneg hLnonneg _)
      _ = L ^ (1 / 2 : Real) +
          32 * (L ^ (1 / 2 : Real) * L ^ (1 / 4 : Real)) := by ring
      _ = L ^ (1 / 2 : Real) + 32 * L ^ (3 / 4 : Real) := by
        rw [hhalf_mul_quarter]
      _ ≤ 33 * L ^ (3 / 4 : Real) := by
        linarith
  have hroot' :
      1056 * rankinEulerConstant ≤ L ^ (1 / 4 : Real) := hroot
  have habsorb :
      rankinEulerConstant * (33 * L ^ (3 / 4 : Real)) ≤
        (1 / 32 : Real) * L := by
    have hmul := mul_le_mul_of_nonneg_right hroot'
      (Real.rpow_nonneg hLnonneg (3 / 4 : Real))
    have hquarter_mul_threeQuarter :
        L ^ (1 / 4 : Real) * L ^ (3 / 4 : Real) = L := by
      rw [mul_comm, hthreeQuarter_mul_quarter]
    rw [hquarter_mul_threeQuarter] at hmul
    nlinarith
  calc
    rankinEulerConstant * (Y : Real) ^ (1 / 16 : Real) *
        (1 + Real.log (Y : Real)) =
        rankinEulerConstant *
          ((Y : Real) ^ (1 / 16 : Real) *
            (1 + Real.log (Y : Real))) := by ring
    _ ≤ rankinEulerConstant * (33 * L ^ (3 / 4 : Real)) :=
      mul_le_mul_of_nonneg_left hcore rankinEulerConstant_pos.le
    _ ≤ (1 / 32 : Real) * L := habsorb

/-- The PND smooth family at the concrete polylogarithmic cutoff has a fixed
power saving once the two elementary logarithmic threshold inequalities
hold. -/
theorem card_pndWithPrimeFactorsAtMost_rankinPolylogCutoff_le
    {x : Nat} (hx : 0 < x)
    (hlog : 1 ≤ Real.log (x : Real))
    (hroot : 1056 * rankinEulerConstant ≤
      Real.log (x : Real) ^ (1 / 4 : Real)) :
    ((pndWithPrimeFactorsAtMost x (rankinPolylogCutoff x)).card : Real) ≤
      (x : Real) ^ (31 / 32 : Real) := by
  have hfinite := card_pndWithPrimeFactorsAtMost_rankin_exp_le
    (x := x) (y := rankinPolylogCutoff x) (delta := (1 / 16 : Real))
    hx (by norm_num) (by norm_num)
  have hEulerExponent := rankinPolylog_eulerExponent_le hlog hroot
  have hexp :
      Real.exp
          (rankinEulerConstant *
            (rankinPolylogCutoff x : Real) ^ (1 / 16 : Real) *
            (1 + Real.log (rankinPolylogCutoff x : Real))) ≤
        Real.exp ((1 / 32 : Real) * Real.log (x : Real)) :=
    Real.exp_le_exp.mpr hEulerExponent
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hexp_eq :
      Real.exp ((1 / 32 : Real) * Real.log (x : Real)) =
        (x : Real) ^ (1 / 32 : Real) := by
    rw [Real.rpow_def_of_pos hxReal]
    congr 1
    ring
  calc
    ((pndWithPrimeFactorsAtMost x (rankinPolylogCutoff x)).card : Real) ≤
        (x : Real) ^ (1 - (1 / 16 : Real)) *
          Real.exp
            (rankinEulerConstant *
              (rankinPolylogCutoff x : Real) ^ (1 / 16 : Real) *
              (1 + Real.log (rankinPolylogCutoff x : Real))) := hfinite
    _ ≤ (x : Real) ^ (1 - (1 / 16 : Real)) *
        Real.exp ((1 / 32 : Real) * Real.log (x : Real)) :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hxReal.le _)
    _ = (x : Real) ^ (1 - (1 / 16 : Real)) *
        (x : Real) ^ (1 / 32 : Real) := by rw [hexp_eq]
    _ = (x : Real) ^ (31 / 32 : Real) := by
      rw [← Real.rpow_add hxReal]
      norm_num

/-- A natural threshold beyond which both logarithmic conditions needed by
the concrete Rankin specialization hold. -/
theorem exists_rankinPolylogThreshold :
    ∃ X₀ : Nat, ∀ x : Nat, X₀ ≤ x →
      0 < x ∧
      1 ≤ Real.log (x : Real) ∧
      1056 * rankinEulerConstant ≤
        Real.log (x : Real) ^ (1 / 4 : Real) := by
  have hlogTendsto :
      Filter.Tendsto (fun x : Nat => Real.log (x : Real))
        Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrootTendsto :
      Filter.Tendsto
        (fun x : Nat => Real.log (x : Real) ^ (1 / 4 : Real))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlogTendsto
  have heventually : ∀ᶠ x : Nat in Filter.atTop,
      1 ≤ x ∧
      1 ≤ Real.log (x : Real) ∧
      1056 * rankinEulerConstant ≤
        Real.log (x : Real) ^ (1 / 4 : Real) :=
    (Filter.eventually_ge_atTop (1 : Nat)).and
      ((hlogTendsto.eventually_ge_atTop 1).and
        (hrootTendsto.eventually_ge_atTop
          (1056 * rankinEulerConstant)))
  rw [Filter.eventually_atTop] at heventually
  obtain ⟨X₀, hX₀⟩ := heventually
  exact ⟨X₀, fun x hx => by
    have h := hX₀ x hx
    exact ⟨Nat.zero_lt_of_lt h.1, h.2⟩⟩

/-- Eventual fixed power saving for the PND smooth family at the concrete
eighth-power logarithmic cutoff. -/
theorem eventually_card_pndWithPrimeFactorsAtMost_rankinPolylogCutoff_le :
    ∃ X₀ : Nat, ∀ x : Nat, X₀ ≤ x →
      ((pndWithPrimeFactorsAtMost x (rankinPolylogCutoff x)).card : Real) ≤
        (x : Real) ^ (31 / 32 : Real) := by
  obtain ⟨X₀, hX₀⟩ := exists_rankinPolylogThreshold
  exact ⟨X₀, fun x hx =>
    card_pndWithPrimeFactorsAtMost_rankinPolylogCutoff_le
      (hX₀ x hx).1 (hX₀ x hx).2.1 (hX₀ x hx).2.2⟩

/-! ## A thirty-second-power logarithmic cutoff -/

/-- The larger polylogarithmic cutoff used in the coarse final PND
decomposition. -/
def rankinPolylogCutoff32 (x : Nat) : Nat :=
  Nat.floor (Real.log (x : Real) ^ 32)

/-- At the thirty-second-power logarithmic cutoff, the Euler-product exponent
is at most `log x / 128` once an explicit fourth-root inequality holds. -/
theorem rankinPolylog32_eulerExponent_le {x : Nat}
    (hlog : 1 ≤ Real.log (x : Real))
    (hroot : 16512 * rankinEulerConstant ≤
      Real.log (x : Real) ^ (1 / 4 : Real)) :
    rankinEulerConstant * (rankinPolylogCutoff32 x : Real) ^ (1 / 64 : Real) *
        (1 + Real.log (rankinPolylogCutoff32 x : Real)) ≤
      (1 / 128 : Real) * Real.log (x : Real) := by
  let L : Real := Real.log (x : Real)
  let Y : Nat := rankinPolylogCutoff32 x
  have hL : 1 ≤ L := hlog
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLnonneg : 0 ≤ L := hLpos.le
  have hLpow : 1 ≤ L ^ 32 := one_le_pow₀ hL
  have hYpos : 0 < Y := Nat.floor_pos.mpr hLpow
  have hYposReal : 0 < (Y : Real) := by exact_mod_cast hYpos
  have hYoneReal : 1 ≤ (Y : Real) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hYpos.ne')
  have hlogY_nonneg : 0 ≤ Real.log (Y : Real) :=
    Real.log_nonneg hYoneReal
  have hYle : (Y : Real) ≤ L ^ 32 := by
    simpa [Y, rankinPolylogCutoff32, L] using
      (Nat.floor_le (pow_nonneg hLnonneg 32))
  have hYdelta : (Y : Real) ^ (1 / 64 : Real) ≤
      L ^ (1 / 2 : Real) := by
    calc
      (Y : Real) ^ (1 / 64 : Real) ≤
          (L ^ 32) ^ (1 / 64 : Real) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hYle (by norm_num)
      _ = L ^ (1 / 2 : Real) := by
        rw [← Real.rpow_natCast_mul hLnonneg]
        norm_num
  have hlogY : Real.log (Y : Real) ≤ 32 * Real.log L := by
    calc
      Real.log (Y : Real) ≤ Real.log (L ^ 32) :=
        Real.strictMonoOn_log.monotoneOn hYposReal (pow_pos hLpos 32) hYle
      _ = 32 * Real.log L := Real.log_pow L 32
  have hlogL : Real.log L ≤ 4 * L ^ (1 / 4 : Real) := by
    calc
      Real.log L ≤ L ^ (1 / 4 : Real) / (1 / 4 : Real) :=
        Real.log_le_rpow_div hLnonneg (by norm_num)
      _ = 4 * L ^ (1 / 4 : Real) := by ring
  have hhalf_le_threeQuarter :
      L ^ (1 / 2 : Real) ≤ L ^ (3 / 4 : Real) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hhalf_mul_quarter :
      L ^ (1 / 2 : Real) * L ^ (1 / 4 : Real) =
        L ^ (3 / 4 : Real) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hthreeQuarter_mul_quarter :
      L ^ (3 / 4 : Real) * L ^ (1 / 4 : Real) = L := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hlogY' :
      1 + Real.log (Y : Real) ≤ 1 + 32 * Real.log L := by
    linarith
  have hlogL' :
      32 * Real.log L ≤ 32 * (4 * L ^ (1 / 4 : Real)) :=
    mul_le_mul_of_nonneg_left hlogL (by norm_num)
  have hcore :
      (Y : Real) ^ (1 / 64 : Real) * (1 + Real.log (Y : Real)) ≤
        129 * L ^ (3 / 4 : Real) := by
    calc
      (Y : Real) ^ (1 / 64 : Real) * (1 + Real.log (Y : Real)) ≤
          L ^ (1 / 2 : Real) * (1 + 32 * Real.log L) := by
        exact mul_le_mul hYdelta hlogY'
          (add_nonneg zero_le_one hlogY_nonneg)
          (Real.rpow_nonneg hLnonneg _)
      _ ≤ L ^ (1 / 2 : Real) *
          (1 + 32 * (4 * L ^ (1 / 4 : Real))) := by
        exact mul_le_mul_of_nonneg_left (by linarith)
          (Real.rpow_nonneg hLnonneg _)
      _ = L ^ (1 / 2 : Real) +
          128 * (L ^ (1 / 2 : Real) * L ^ (1 / 4 : Real)) := by ring
      _ = L ^ (1 / 2 : Real) + 128 * L ^ (3 / 4 : Real) := by
        rw [hhalf_mul_quarter]
      _ ≤ 129 * L ^ (3 / 4 : Real) := by linarith
  have hroot' :
      16512 * rankinEulerConstant ≤ L ^ (1 / 4 : Real) := hroot
  have habsorb :
      rankinEulerConstant * (129 * L ^ (3 / 4 : Real)) ≤
        (1 / 128 : Real) * L := by
    have hmul := mul_le_mul_of_nonneg_right hroot'
      (Real.rpow_nonneg hLnonneg (3 / 4 : Real))
    have hquarter_mul_threeQuarter :
        L ^ (1 / 4 : Real) * L ^ (3 / 4 : Real) = L := by
      rw [mul_comm, hthreeQuarter_mul_quarter]
    rw [hquarter_mul_threeQuarter] at hmul
    nlinarith
  calc
    rankinEulerConstant * (Y : Real) ^ (1 / 64 : Real) *
        (1 + Real.log (Y : Real)) =
        rankinEulerConstant *
          ((Y : Real) ^ (1 / 64 : Real) *
            (1 + Real.log (Y : Real))) := by ring
    _ ≤ rankinEulerConstant * (129 * L ^ (3 / 4 : Real)) :=
      mul_le_mul_of_nonneg_left hcore rankinEulerConstant_pos.le
    _ ≤ (1 / 128 : Real) * L := habsorb

/-- Fixed power saving for the PND smooth family at the larger cutoff. -/
theorem card_pndWithPrimeFactorsAtMost_rankinPolylogCutoff32_le
    {x : Nat} (hx : 0 < x)
    (hlog : 1 ≤ Real.log (x : Real))
    (hroot : 16512 * rankinEulerConstant ≤
      Real.log (x : Real) ^ (1 / 4 : Real)) :
    ((pndWithPrimeFactorsAtMost x (rankinPolylogCutoff32 x)).card : Real) ≤
      (x : Real) ^ (127 / 128 : Real) := by
  have hfinite := card_pndWithPrimeFactorsAtMost_rankin_exp_le
    (x := x) (y := rankinPolylogCutoff32 x) (delta := (1 / 64 : Real))
    hx (by norm_num) (by norm_num)
  have hEulerExponent := rankinPolylog32_eulerExponent_le hlog hroot
  have hexp := Real.exp_le_exp.mpr hEulerExponent
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hexp_eq :
      Real.exp ((1 / 128 : Real) * Real.log (x : Real)) =
        (x : Real) ^ (1 / 128 : Real) := by
    rw [Real.rpow_def_of_pos hxReal]
    congr 1
    ring
  calc
    ((pndWithPrimeFactorsAtMost x (rankinPolylogCutoff32 x)).card : Real) ≤
        (x : Real) ^ (1 - (1 / 64 : Real)) *
          Real.exp
            (rankinEulerConstant *
              (rankinPolylogCutoff32 x : Real) ^ (1 / 64 : Real) *
              (1 + Real.log (rankinPolylogCutoff32 x : Real))) := hfinite
    _ ≤ (x : Real) ^ (1 - (1 / 64 : Real)) *
        Real.exp ((1 / 128 : Real) * Real.log (x : Real)) :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hxReal.le _)
    _ = (x : Real) ^ (1 - (1 / 64 : Real)) *
        (x : Real) ^ (1 / 128 : Real) := by rw [hexp_eq]
    _ = (x : Real) ^ (127 / 128 : Real) := by
      rw [← Real.rpow_add hxReal]
      norm_num

/-- A threshold beyond which the larger-cutoff Rankin estimate applies. -/
theorem exists_rankinPolylogThreshold32 :
    ∃ X₀ : Nat, ∀ x : Nat, X₀ ≤ x →
      0 < x ∧
      1 ≤ Real.log (x : Real) ∧
      16512 * rankinEulerConstant ≤
        Real.log (x : Real) ^ (1 / 4 : Real) := by
  have hlogTendsto :
      Filter.Tendsto (fun x : Nat => Real.log (x : Real))
        Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrootTendsto :
      Filter.Tendsto
        (fun x : Nat => Real.log (x : Real) ^ (1 / 4 : Real))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlogTendsto
  have heventually : ∀ᶠ x : Nat in Filter.atTop,
      1 ≤ x ∧
      1 ≤ Real.log (x : Real) ∧
      16512 * rankinEulerConstant ≤
        Real.log (x : Real) ^ (1 / 4 : Real) :=
    (Filter.eventually_ge_atTop (1 : Nat)).and
      ((hlogTendsto.eventually_ge_atTop 1).and
        (hrootTendsto.eventually_ge_atTop
          (16512 * rankinEulerConstant)))
  rw [Filter.eventually_atTop] at heventually
  obtain ⟨X₀, hX₀⟩ := heventually
  exact ⟨X₀, fun x hx => by
    have h := hX₀ x hx
    exact ⟨Nat.zero_lt_of_lt h.1, h.2⟩⟩

/-- Eventual fixed power saving at the thirty-second-power logarithmic
cutoff. -/
theorem eventually_card_pndWithPrimeFactorsAtMost_rankinPolylogCutoff32_le :
    ∃ X₀ : Nat, ∀ x : Nat, X₀ ≤ x →
      ((pndWithPrimeFactorsAtMost x (rankinPolylogCutoff32 x)).card : Real) ≤
        (x : Real) ^ (127 / 128 : Real) := by
  obtain ⟨X₀, hX₀⟩ := exists_rankinPolylogThreshold32
  exact ⟨X₀, fun x hx =>
    card_pndWithPrimeFactorsAtMost_rankinPolylogCutoff32_le
      (hX₀ x hx).1 (hX₀ x hx).2.1 (hX₀ x hx).2.2⟩

end

end LeanProofs.E469.Main
