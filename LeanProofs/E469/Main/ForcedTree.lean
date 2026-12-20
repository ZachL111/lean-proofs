-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ForcedTree.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ForcedExcursions
import Mathlib.Tactic

/-!
# Forced-state child bounds

This module connects the numeric forced recurrence to the child potentials
that are summed in Section 5.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The exact forced child threshold from equation (2.3). -/
def forcedChildTau (tau p : ℝ) : ℝ := tau * (p + 1) / (p - tau)

/-- The new frontier divided by the exact forced child threshold is the
recurrence `rhoNext`. -/
theorem frontier_div_forcedChildTau {tau p : ℝ}
    (htau : 0 < tau) (hp : tau < p) :
    p / forcedChildTau tau p = rhoNext tau p := by
  have htau0 : tau ≠ 0 := ne_of_gt htau
  have hdiff : p - tau ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hp1 : p + 1 ≠ 0 := by nlinarith
  simp only [forcedChildTau, rhoNext]
  field_simp [htau0, hdiff, hp1]

/-- The forced potential assigned to a child with prime frontier `p`. -/
def forcedChildPotential (A a sigma tau p : ℝ) : ℝ :=
  A * Real.exp (-a * rhoNext tau p) * forcedZ (sigma * (p + 1)) p

/-- Equation (5.6): the logarithmic child factor is at most twice its parent
factor. -/
theorem forcedZ_child_le_two {sigma frontier p : ℝ}
    (hsigma : 1 ≤ sigma) (hfrontier : 1 ≤ frontier)
    (hfp : frontier ≤ p) :
    forcedZ (sigma * (p + 1)) p ≤ 2 * forcedZ sigma frontier := by
  have hp : 1 ≤ p := hfrontier.trans hfp
  have hsigma0 : sigma ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hsigma)
  have hp10 : p + 1 ≠ 0 := by nlinarith
  have hlogFrontier : 0 < Real.log (2 * frontier) :=
    Real.log_pos (by nlinarith)
  have hlogP : 0 < Real.log (2 * p) := Real.log_pos (by nlinarith)
  have hlogSigma : 0 ≤ Real.log sigma := Real.log_nonneg hsigma
  have hlogDenom : Real.log (2 * frontier) ≤ Real.log (2 * p) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by show 0 < 2 * frontier; nlinarith)
      (by show 0 < 2 * p; nlinarith) (by nlinarith)
  have hsigmaRatio :
      Real.log sigma / Real.log (2 * p) ≤
        Real.log sigma / Real.log (2 * frontier) :=
    div_le_div_of_nonneg_left hlogSigma hlogFrontier hlogDenom
  have hlogStep : Real.log (p + 1) ≤ Real.log (2 * p) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by show 0 < p + 1; nlinarith)
      (by show 0 < 2 * p; nlinarith) (by nlinarith)
  have hstepRatio : Real.log (p + 1) / Real.log (2 * p) ≤ 1 := by
    rw [div_le_iff₀ hlogP]
    simpa using hlogStep
  rw [forcedZ, Real.log_mul hsigma0 hp10]
  have hparentOne : 1 ≤ forcedZ sigma frontier := by
    simp only [forcedZ]
    exact le_add_of_nonneg_right (div_nonneg hlogSigma hlogFrontier.le)
  dsimp [forcedZ] at hparentOne ⊢
  rw [add_div]
  nlinarith

/-- The recurrence lower bound and the child `Z` estimate give the pointwise
damped-tail majorant used for continuing forced children. -/
theorem forcedChildPotential_le_tailTerm
    {A a sigma tau frontier p : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hsigma : 1 ≤ sigma)
    (htau : 1 ≤ tau) (hfrontier : 1 ≤ frontier)
    (hfp : frontier ≤ p) :
    forcedChildPotential A a sigma tau p ≤
      2 * A * Real.exp (2 * a) * forcedZ sigma frontier *
        Real.exp (-a * p / tau) := by
  have hz := forcedZ_child_le_two hsigma hfrontier hfp
  have hpnonneg : 0 ≤ p := by linarith [hfrontier, hfp]
  have hrho := rhoNext_lower htau hpnonneg
  have hexponent : -a * rhoNext tau p ≤ -a * p / tau + 2 * a := by
    calc
      -a * rhoNext tau p ≤ -a * (p / tau - 2) :=
        mul_le_mul_of_nonpos_left hrho (by linarith)
      _ = -a * p / tau + 2 * a := by ring
  have hexp : Real.exp (-a * rhoNext tau p) ≤
      Real.exp (2 * a) * Real.exp (-a * p / tau) := by
    calc
      Real.exp (-a * rhoNext tau p) ≤
          Real.exp (-a * p / tau + 2 * a) := Real.exp_le_exp.mpr hexponent
      _ = Real.exp (2 * a) * Real.exp (-a * p / tau) := by
        rw [Real.exp_add]
        ring
  have hznonneg : 0 ≤ forcedZ (sigma * (p + 1)) p := by
    have hp : 1 ≤ p := hfrontier.trans hfp
    have hpone : 1 ≤ p + 1 := by linarith
    have hschild : 1 ≤ sigma * (p + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsigma) (sub_nonneg.mpr hpone)]
    have hlogPnonneg : 0 ≤ Real.log (2 * p) :=
      (Real.log_pos (by nlinarith : 1 < 2 * p)).le
    simp only [forcedZ]
    exact add_nonneg zero_le_one
      (div_nonneg (Real.log_nonneg hschild) hlogPnonneg)
  have hzparent : 0 ≤ forcedZ sigma frontier := by
    have hlogFrontierNonneg : 0 ≤ Real.log (2 * frontier) :=
      (Real.log_pos (by nlinarith : 1 < 2 * frontier)).le
    simp only [forcedZ]
    exact add_nonneg zero_le_one
      (div_nonneg (Real.log_nonneg hsigma) hlogFrontierNonneg)
  simp only [forcedChildPotential]
  calc
    A * Real.exp (-a * rhoNext tau p) * forcedZ (sigma * (p + 1)) p ≤
        A * (Real.exp (2 * a) * Real.exp (-a * p / tau)) *
          forcedZ (sigma * (p + 1)) p := by
      gcongr
    _ ≤ A * (Real.exp (2 * a) * Real.exp (-a * p / tau)) *
          (2 * forcedZ sigma frontier) := by
      gcongr
    _ = 2 * A * Real.exp (2 * a) * forcedZ sigma frontier *
          Real.exp (-a * p / tau) := by ring

/-- The damped reciprocal-prime term appearing in the packaged tail bound. -/
def forcedPrimeTailTerm (a tau frontier : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ frontier < (p : ℝ) then
    Real.exp (-a * p / tau) / p else 0

/-- A continuing forced child contributes its reciprocal-prime weighted
potential; all other natural indices contribute zero. -/
def continuingForcedTerm
    (A a sigma tau frontier : ℝ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ frontier < (p : ℝ) ∧ 1 ≤ rhoNext tau p then
    forcedChildPotential A a sigma tau p / p else 0

/-- Total cost of all continuing forced children. -/
def continuingForcedCost (A a sigma tau frontier : ℝ) : ℝ :=
  ∑' p : ℕ, continuingForcedTerm A a sigma tau frontier p

/-- Pointwise comparison of continuing children with the packaged damped
prime tail. -/
theorem continuingForcedTerm_le_tail
    {A a sigma tau frontier : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hsigma : 1 ≤ sigma) (htau : 1 ≤ tau) (hfrontier : 1 ≤ frontier)
    (p : ℕ) :
    continuingForcedTerm A a sigma tau frontier p ≤
      (2 * A * Real.exp (2 * a) * forcedZ sigma frontier) *
        forcedPrimeTailTerm a tau frontier p := by
  classical
  by_cases hchild : Nat.Prime p ∧ frontier < (p : ℝ) ∧ 1 ≤ rhoNext tau p
  · have hfp : frontier ≤ (p : ℝ) := hchild.2.1.le
    have hbound := forcedChildPotential_le_tailTerm hA ha hsigma htau hfrontier hfp
    have hpnonneg : (0 : ℝ) ≤ p := by positivity
    simp only [continuingForcedTerm, hchild, if_true, forcedPrimeTailTerm,
      and_self, if_true]
    calc
      forcedChildPotential A a sigma tau p / p ≤
          (2 * A * Real.exp (2 * a) * forcedZ sigma frontier *
            Real.exp (-a * p / tau)) / p :=
        div_le_div_of_nonneg_right hbound hpnonneg
      _ = (2 * A * Real.exp (2 * a) * forcedZ sigma frontier) *
          (Real.exp (-a * p / tau) / p) := by ring
  · have hcoefficient :
        0 ≤ 2 * A * Real.exp (2 * a) * forcedZ sigma frontier := by
      have hz : 0 ≤ forcedZ sigma frontier := by
        have hlog : 0 ≤ Real.log (2 * frontier) :=
          (Real.log_pos (by nlinarith : 1 < 2 * frontier)).le
        simp only [forcedZ]
        exact add_nonneg zero_le_one
          (div_nonneg (Real.log_nonneg hsigma) hlog)
      positivity
    simp only [continuingForcedTerm, hchild, if_false]
    exact mul_nonneg hcoefficient (by
      classical
      simp only [forcedPrimeTailTerm]
      split_ifs <;> positivity)

/-- The damped prime-tail function is summable by comparison with a geometric
exponential series. -/
theorem forcedPrimeTailTerm_summable
    {a tau frontier : ℝ} (ha : 0 < a) (htau : 0 < tau) :
    Summable (forcedPrimeTailTerm a tau frontier) := by
  have hrate : -a / tau < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) htau
  have hgeometric : Summable (fun p : ℕ => Real.exp (p * (-a / tau))) :=
    Real.summable_exp_nat_mul_iff.mpr hrate
  apply hgeometric.of_nonneg_of_le
  · intro p
    classical
    simp only [forcedPrimeTailTerm]
    split_ifs <;> positivity
  · intro p
    classical
    by_cases hp : Nat.Prime p ∧ frontier < (p : ℝ)
    · have hpone : (1 : ℝ) ≤ p := by
        exact_mod_cast hp.1.one_lt.le
      have hexponent : -a * (p : ℝ) / tau = (p : ℝ) * (-a / tau) := by
        ring
      simp only [forcedPrimeTailTerm, hp, hexponent]
      exact div_le_self (Real.exp_nonneg _) hpone
    · simp only [forcedPrimeTailTerm, hp, if_false]
      exact Real.exp_nonneg _

/-- The continuing-child sum is bounded by the exact packaged prime tail. -/
theorem continuingForcedCost_le (pkg : PrimeEstimatePackage)
    {A a sigma tau frontier : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hsigma : 1 ≤ sigma) (htau : 1 ≤ tau)
    (hforced : tau ≤ frontier) (hfrontier : 2 ≤ frontier) :
    continuingForcedCost A a sigma tau frontier ≤
      (2 * A * Real.exp (2 * a) * forcedZ sigma frontier) *
        (pkg.tailConstant a * Real.exp (-a * (frontier / tau)) /
          Real.log (2 * frontier)) := by
  let coefficient := 2 * A * Real.exp (2 * a) * forcedZ sigma frontier
  have htail := forcedPrimeTailTerm_summable (frontier := frontier) ha
    (lt_of_lt_of_le zero_lt_one htau)
  have hz : 0 ≤ forcedZ sigma frontier := by
    have hlog : 0 ≤ Real.log (2 * frontier) :=
      (Real.log_pos (by nlinarith : 1 < 2 * frontier)).le
    simp only [forcedZ]
    exact add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hsigma) hlog)
  have hcoefficient : 0 ≤ coefficient := by
    dsimp [coefficient]
    positivity
  have hupper : Summable fun p => coefficient * forcedPrimeTailTerm a tau frontier p :=
    htail.mul_left coefficient
  have htermNonneg : ∀ p, 0 ≤ continuingForcedTerm A a sigma tau frontier p := by
    intro p
    classical
    simp only [continuingForcedTerm]
    split_ifs
    · exact div_nonneg (by
        simp only [forcedChildPotential]
        have hzchild : 0 ≤ forcedZ (sigma * (p + 1)) p := by
          have hpprime : Nat.Prime p := ‹Nat.Prime p ∧ _›.1
          have hpone : (1 : ℝ) ≤ p := by exact_mod_cast hpprime.one_lt.le
          have hschild : 1 ≤ sigma * (p + 1) := by nlinarith
          have hlogp : 0 ≤ Real.log (2 * (p : ℝ)) :=
            (Real.log_pos (by nlinarith : 1 < 2 * (p : ℝ))).le
          simp only [forcedZ]
          exact add_nonneg zero_le_one
            (div_nonneg (Real.log_nonneg hschild) hlogp)
        positivity) (by positivity)
    · exact le_rfl
  have hpoint : ∀ p,
      continuingForcedTerm A a sigma tau frontier p ≤
        coefficient * forcedPrimeTailTerm a tau frontier p := by
    intro p
    exact continuingForcedTerm_le_tail hA ha hsigma htau
      (one_le_two.trans hfrontier) p
  have hcontinuing : Summable (continuingForcedTerm A a sigma tau frontier) :=
    hupper.of_nonneg_of_le htermNonneg hpoint
  have hsum := hcontinuing.tsum_le_tsum hpoint hupper
  have hratio : 1 ≤ frontier / tau :=
    (le_div_iff₀ (lt_of_lt_of_le zero_lt_one htau)).2
      (by simpa using hforced)
  have hmul : frontier / tau * tau = frontier := by
    field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one htau)]
  have hlogarg : 2 * (frontier / tau) * tau = 2 * frontier := by
    rw [mul_assoc, hmul]
  have htailBound := pkg.prime_tail_bound a tau (frontier / tau) ha
    (lt_of_lt_of_le zero_lt_one htau) hratio (by simpa [hmul] using hfrontier)
  rw [continuingForcedCost]
  calc
    ∑' p, continuingForcedTerm A a sigma tau frontier p ≤
        ∑' p, coefficient * forcedPrimeTailTerm a tau frontier p := hsum
    _ = coefficient * ∑' p, forcedPrimeTailTerm a tau frontier p :=
      htail.tsum_mul_left coefficient
    _ ≤ coefficient *
        (pkg.tailConstant a * Real.exp (-a * (frontier / tau)) /
          Real.log (2 * frontier)) := by
      apply mul_le_mul_of_nonneg_left _ hcoefficient
      rw [hlogarg] at htailBound
      simpa only [forcedPrimeTailTerm, hmul] using htailBound
    _ = (2 * A * Real.exp (2 * a) * forcedZ sigma frontier) *
        (pkg.tailConstant a * Real.exp (-a * (frontier / tau)) /
          Real.log (2 * frontier)) := rfl

end

end LeanProofs.E469.Main
