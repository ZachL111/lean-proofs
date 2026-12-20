-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ForcedFirstReturn.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ArithmeticTreeState
import LeanProofs.E469.Main.ForcedTree
import LeanProofs.E469.Main.ForcedExitBound
import LeanProofs.E469.Main.CandidateBoundary
import LeanProofs.E469.Main.TreeBoundary
import Mathlib.Tactic

/-!
# Finite forced first-return trees

This module turns the one-step forced Bellman inequality into a finite
first-return theorem. Terminal nodes represent first exits to candidate mode;
branch nodes represent states that remain forced.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-! ## Finite continuing-child sums -/

/-- Continuing forced terms are nonnegative under the range assumptions used
by the forced potential. -/
theorem continuingForcedTerm_nonneg
    {A a sigma tau frontier : Real}
    (hA : 0 <= A) (hsigma : 1 <= sigma) (hfrontier : 1 <= frontier)
    (p : Nat) :
    0 <= continuingForcedTerm A a sigma tau frontier p := by
  classical
  simp only [continuingForcedTerm]
  split_ifs with hchild
  · have hpOne : (1 : Real) <= p := by
      exact_mod_cast hchild.1.one_lt.le
    have hsigmaChild : 1 <= sigma * ((p : Real) + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsigma)
        (show 0 <= (p : Real) by positivity)]
    have hz : 0 <= forcedZ (sigma * ((p : Real) + 1)) (p : Real) :=
      forcedZ_nonneg_of_one_le hsigmaChild hpOne
    exact div_nonneg (by
      simp only [forcedChildPotential]
      positivity) (Nat.cast_nonneg p)
  · exact le_rfl

/-- The continuing forced term is summable by the same damped prime-tail
comparison used in `continuingForcedCost_le`. -/
theorem continuingForcedTerm_summable
    {A a sigma tau frontier : Real}
    (hA : 0 <= A) (ha : 0 < a) (hsigma : 1 <= sigma)
    (htau : 1 <= tau) (hfrontier : 2 <= frontier) :
    Summable (continuingForcedTerm A a sigma tau frontier) := by
  let coefficient := 2 * A * Real.exp (2 * a) * forcedZ sigma frontier
  have htail := forcedPrimeTailTerm_summable (frontier := frontier) ha
    (lt_of_lt_of_le zero_lt_one htau)
  have hz : 0 <= forcedZ sigma frontier :=
    forcedZ_nonneg_of_one_le hsigma (one_le_two.trans hfrontier)
  have hcoefficient : 0 <= coefficient := by
    dsimp [coefficient]
    positivity
  have hupper : Summable fun p =>
      coefficient * forcedPrimeTailTerm a tau frontier p :=
    htail.mul_left coefficient
  apply hupper.of_nonneg_of_le
  · exact continuingForcedTerm_nonneg hA hsigma
      (one_le_two.trans hfrontier)
  · intro p
    exact continuingForcedTerm_le_tail hA ha hsigma htau
      (one_le_two.trans hfrontier) p

/-- The reciprocal-weighted potential of an explicit finite set of
continuing forced children. -/
def finiteContinuingForcedCost
    (A a sigma tau : Real) (continuing : Finset Nat) : Real :=
  ∑ p ∈ continuing, forcedChildPotential A a sigma tau p / (p : Real)

/-- An actual finite continuing-child set costs no more than the full
continuing forced sum. -/
theorem finiteContinuingForcedCost_le
    {A a sigma tau : Real} {frontier : Nat}
    {continuing : Finset Nat}
    (hA : 0 <= A) (ha : 0 < a) (hsigma : 1 <= sigma)
    (htau : 1 <= tau) (hfrontier : 2 <= frontier)
    (hprime : ∀ p ∈ continuing, p.Prime)
    (hgt : ∀ p ∈ continuing, frontier < p)
    (hcontinue : ∀ p ∈ continuing,
      1 <= rhoNext tau (p : Real)) :
    finiteContinuingForcedCost A a sigma tau continuing <=
      continuingForcedCost A a sigma tau (frontier : Real) := by
  have hsummable := continuingForcedTerm_summable hA ha hsigma htau
    (show (2 : Real) <= frontier by exact_mod_cast hfrontier)
  have hnonneg : ∀ p,
      0 <= continuingForcedTerm A a sigma tau (frontier : Real) p :=
    continuingForcedTerm_nonneg hA hsigma
      (show (1 : Real) <= frontier by exact_mod_cast (one_le_two.trans hfrontier))
  rw [finiteContinuingForcedCost, continuingForcedCost]
  calc
    (∑ p ∈ continuing,
        forcedChildPotential A a sigma tau p / (p : Real)) =
        ∑ p ∈ continuing,
          continuingForcedTerm A a sigma tau (frontier : Real) p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpData : p.Prime ∧ (frontier : Real) < p ∧
          1 <= rhoNext tau (p : Real) := by
        exact ⟨hprime p hp, by exact_mod_cast hgt p hp, hcontinue p hp⟩
      rw [continuingForcedTerm, if_pos hpData]
    _ <= ∑' p, continuingForcedTerm A a sigma tau (frontier : Real) p :=
      hsummable.sum_le_tsum continuing (fun p _ => hnonneg p)

/-! ## One finite forced branch -/

/-- Total one-step cost of explicit exit and continuing child sets. -/
def finiteForcedBranchCost (pkg : PrimeEstimatePackage)
    (A a K : Real) (sigmaValue : Nat) (tau : Real)
    (exits continuing : Finset Nat) : Real :=
  forcedExitCandidateCost pkg K sigmaValue exits +
    finiteContinuingForcedCost A a sigmaValue tau continuing

/-- The packaged one-step forced inequality bounds every explicit finite
branch satisfying the exit and continuation classifications. -/
theorem finiteForcedBranchCost_le_parent_of_exit_conditions
    (pkg : PrimeEstimatePackage)
    {A a tau K : Real} {sigmaValue frontier : Nat}
    {exits continuing : Finset Nat}
    (hA0 : 0 <= A) (ha : 0 < a) (hsigma : 1 <= sigmaValue)
    (htau : 1 <= tau) (hforced : tau <= (frontier : Real))
    (hfrontier : 2 <= frontier)
    (hlog : 1 <= Real.log (2 * (frontier : Real)))
    (hcontinuingThreshold :
      8 * Real.exp (2 * a) * pkg.tailConstant a <=
        Real.log (2 * (frontier : Real)))
    (hA : 8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a) <= A)
    (hKH : pkg.H < K)
    (hcandidateThreshold : K + pkg.H + 1 <=
      Real.log (2 * (frontier : Real)))
    (hexitPrime : ∀ p ∈ exits, p.Prime)
    (hexitGt : ∀ p ∈ exits, frontier < p)
    (hexit : ∀ p ∈ exits, rhoNext tau (p : Real) < 1)
    (hcontinuePrime : ∀ p ∈ continuing, p.Prime)
    (hcontinueGt : ∀ p ∈ continuing, frontier < p)
    (hcontinue : ∀ p ∈ continuing,
      1 <= rhoNext tau (p : Real)) :
    finiteForcedBranchCost pkg A a K sigmaValue tau exits continuing <=
      forcedW A a (sigmaValue : Real) tau (frontier : Real) := by
  have honeStep := forcedBoundaryCost_le_parent_of_exit_conditions pkg
    hA0 ha hsigma htau hforced hfrontier hlog
    hcontinuingThreshold hA hKH hcandidateThreshold
    hexitPrime hexitGt hexit
  have hfinite := finiteContinuingForcedCost_le hA0 ha
    (show (1 : Real) <= sigmaValue by exact_mod_cast hsigma) htau hfrontier
    hcontinuePrime hcontinueGt hcontinue
  unfold finiteForcedBranchCost
  linarith

/-! ## A local PrefixTree adapter -/

/-- The finite one-step estimate gives `LocalChildBound` when exit and
continuing child budgets are identified with their arithmetic potentials. -/
theorem forcedLocalChildBound_of_exit_conditions
    (pkg : PrimeEstimatePackage)
    {A a tau K : Real} {sigmaValue frontier : Nat}
    {exits continuing : Finset Nat}
    (hdisjoint : Disjoint exits continuing)
    (hA0 : 0 <= A) (ha : 0 < a) (hsigma : 1 <= sigmaValue)
    (htau : 1 <= tau) (hforced : tau <= (frontier : Real))
    (hfrontier : 2 <= frontier)
    (hlog : 1 <= Real.log (2 * (frontier : Real)))
    (hcontinuingThreshold :
      8 * Real.exp (2 * a) * pkg.tailConstant a <=
        Real.log (2 * (frontier : Real)))
    (hA : 8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a) <= A)
    (hKH : pkg.H < K)
    (hcandidateThreshold : K + pkg.H + 1 <=
      Real.log (2 * (frontier : Real)))
    (hexitPrime : ∀ p ∈ exits, p.Prime)
    (hexitGt : ∀ p ∈ exits, frontier < p)
    (hexit : ∀ p ∈ exits, rhoNext tau (p : Real) < 1)
    (hcontinuePrime : ∀ p ∈ continuing, p.Prime)
    (hcontinueGt : ∀ p ∈ continuing, frontier < p)
    (hcontinue : ∀ p ∈ continuing,
      1 <= rhoNext tau (p : Real))
    (budget : List Nat -> Real) (stem : List Nat)
    (hexitBudget : ∀ p ∈ exits,
      budget (stem ++ [p]) =
        packagedCandidateTerminalPotential pkg K sigmaValue p)
    (hcontinueBudget : ∀ p ∈ continuing,
      budget (stem ++ [p]) =
        forcedChildPotential A a sigmaValue tau p)
    (hparentBudget : budget stem =
      forcedW A a (sigmaValue : Real) tau (frontier : Real)) :
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem
      (exits ∪ continuing) := by
  unfold PrefixTree.LocalChildBound
  rw [Finset.sum_union hdisjoint]
  have honeStep := finiteForcedBranchCost_le_parent_of_exit_conditions pkg
    hA0 ha hsigma htau hforced hfrontier hlog
    hcontinuingThreshold hA hKH hcandidateThreshold
    hexitPrime hexitGt hexit hcontinuePrime hcontinueGt hcontinue
  have hexitEq :
      (∑ p ∈ exits,
        reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p])) =
      forcedExitCandidateCost pkg K sigmaValue exits := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hexitBudget p hp]
    simp only [reciprocalPrimeEdgeWeight]
    ring
  have hcontinueEq :
      (∑ p ∈ continuing,
        reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p])) =
      finiteContinuingForcedCost A a sigmaValue tau continuing := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hcontinueBudget p hp]
    simp only [reciprocalPrimeEdgeWeight]
    ring
  rw [hexitEq, hcontinueEq]
  exact honeStep.trans_eq hparentBudget.symm

/-! ## Finite first-return validity and induction -/

/-- A finite prefix tree is a forced first-return tree when its terminal
nodes are candidate exits and its branch nodes remain in forced mode. -/
def ForcedFirstReturnValid
    (isCandidateExit isContinuingForced : List Nat -> Prop) :
    List Nat -> PrefixTree Nat -> Prop
  | stem, .terminal => isCandidateExit stem
  | stem, .branch children subtree =>
      isContinuingForced stem ∧
        ∀ p ∈ children,
          ForcedFirstReturnValid isCandidateExit isContinuingForced
            (stem ++ [p]) (subtree p)

/-- Every child of a valid forced branch is either a candidate exit or a
continuing forced state. -/
theorem ForcedFirstReturnValid.child_classification
    {isCandidateExit isContinuingForced : List Nat -> Prop}
    {stem : List Nat} {children : Finset Nat}
    {subtree : Nat -> PrefixTree Nat}
    (hvalid : ForcedFirstReturnValid isCandidateExit isContinuingForced
      stem (.branch children subtree))
    {p : Nat} (hp : p ∈ children) :
    isCandidateExit (stem ++ [p]) ∨
      isContinuingForced (stem ++ [p]) := by
  have hchild := hvalid.2 p hp
  cases htree : subtree p with
  | terminal =>
      exact Or.inl (by simpa [ForcedFirstReturnValid, htree] using hchild)
  | branch nextChildren nextSubtree =>
      have hbranch :
          isContinuingForced (stem ++ [p]) ∧
            ∀ q ∈ nextChildren,
              ForcedFirstReturnValid isCandidateExit isContinuingForced
                ((stem ++ [p]) ++ [q]) (nextSubtree q) := by
        simpa [ForcedFirstReturnValid, htree] using hchild
      exact Or.inr hbranch.1

/-- Potentials and one-step bounds for a family of finite first-return
trees. -/
structure ForcedFirstReturnPotentialPackage where
  isCandidateExit : List Nat -> Prop
  isContinuingForced : List Nat -> Prop
  exitPotential : List Nat -> Real
  forcedPotential : List Nat -> Real
  budget : List Nat -> Real
  exit_forced_disjoint : ∀ stem,
    isContinuingForced stem -> ¬isCandidateExit stem
  budget_at_exit : ∀ stem,
    isCandidateExit stem -> budget stem = exitPotential stem
  budget_at_forced : ∀ stem,
    isContinuingForced stem -> budget stem = forcedPotential stem
  local_forced : ∀ stem children,
    isContinuingForced stem ->
    (∀ p ∈ children,
      isCandidateExit (stem ++ [p]) ∨
        isContinuingForced (stem ++ [p])) ->
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem children

namespace ForcedFirstReturnPotentialPackage

/-- The package's structural first-return validity predicate. -/
def Valid (package : ForcedFirstReturnPotentialPackage) :
    List Nat -> PrefixTree Nat -> Prop :=
  ForcedFirstReturnValid package.isCandidateExit package.isContinuingForced

/-- Local forced inequalities at every branch produce the generic
`PrefixTree.Admissible` certificate. -/
theorem admissible (package : ForcedFirstReturnPotentialPackage)
    (stem : List Nat) (tree : PrefixTree Nat)
    (hvalid : package.Valid stem tree) :
    PrefixTree.Admissible reciprocalPrimeEdgeWeight package.exitPotential
      package.budget stem tree := by
  induction tree generalizing stem with
  | terminal =>
      change package.exitPotential stem <= package.budget stem
      rw [package.budget_at_exit stem hvalid]
  | branch children subtree ih =>
      refine ⟨?_, ?_⟩
      · exact package.local_forced stem children hvalid.1
          (fun p hp => hvalid.child_classification hp)
      · intro p hp
        exact ih p (stem ++ [p]) (hvalid.2 p hp)

/-- Finite PrefixTree induction bounds all candidate-exit potential at first
return by the budget at the starting node. -/
theorem firstReturnMass_le_budget
    (package : ForcedFirstReturnPotentialPackage)
    (stem : List Nat) (tree : PrefixTree Nat)
    (hvalid : package.Valid stem tree) :
    PrefixTree.terminalMass reciprocalPrimeEdgeWeight package.exitPotential
        stem tree <= package.budget stem := by
  exact PrefixTree.terminalMass_le_budget reciprocalPrimeEdgeWeight
    package.exitPotential package.budget stem tree
    (fun _ p => inv_nonneg.mpr (Nat.cast_nonneg p))
    (package.admissible stem tree hvalid)

/-- At a forced starting node, total first-return exit mass is bounded by the
starting forced potential. -/
theorem firstReturnMass_le_forcedPotential
    (package : ForcedFirstReturnPotentialPackage)
    (stem : List Nat) (tree : PrefixTree Nat)
    (hvalid : package.Valid stem tree)
    (hforced : package.isContinuingForced stem) :
    PrefixTree.terminalMass reciprocalPrimeEdgeWeight package.exitPotential
        stem tree <= package.forcedPotential stem := by
  rw [← package.budget_at_forced stem hforced]
  exact package.firstReturnMass_le_budget stem tree hvalid

/-- A fixed external Bellman budget equal to the starting forced potential
also bounds the complete finite first-return subtree. This comparison is
separate from the candidate parent's local child-sum inequality. -/
theorem firstReturnMass_le_externalBudget
    (package : ForcedFirstReturnPotentialPackage)
    (externalBudget : List Nat -> Real)
    (stem : List Nat) (tree : PrefixTree Nat)
    (hvalid : package.Valid stem tree)
    (hforced : package.isContinuingForced stem)
    (hbudget : externalBudget stem = package.forcedPotential stem) :
    PrefixTree.terminalMass reciprocalPrimeEdgeWeight package.exitPotential
        stem tree <= externalBudget stem := by
  rw [hbudget]
  exact package.firstReturnMass_le_forcedPotential stem tree hvalid hforced

/-- Summing the finite first-return theorem over an explicit set of forced
starts preserves the reciprocal-prime weights. -/
theorem weightedFirstReturnMass_le_forcedPotential
    (package : ForcedFirstReturnPotentialPackage)
    (stem : List Nat) (forcedStarts : Finset Nat)
    (subtree : Nat -> PrefixTree Nat)
    (hvalid : ∀ p ∈ forcedStarts,
      package.Valid (stem ++ [p]) (subtree p))
    (hforced : ∀ p ∈ forcedStarts,
      package.isContinuingForced (stem ++ [p])) :
    (∑ p ∈ forcedStarts,
      reciprocalPrimeEdgeWeight stem p *
        PrefixTree.terminalMass reciprocalPrimeEdgeWeight
          package.exitPotential (stem ++ [p]) (subtree p)) <=
      ∑ p ∈ forcedStarts,
        reciprocalPrimeEdgeWeight stem p *
          package.forcedPotential (stem ++ [p]) := by
  exact Finset.sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left
      (package.firstReturnMass_le_forcedPotential
        (stem ++ [p]) (subtree p) (hvalid p hp) (hforced p hp))
      (inv_nonneg.mpr (Nat.cast_nonneg p))

/-- A scalar bound on the starting forced potentials therefore bounds the
total candidate-exit mass at first return. -/
theorem weightedFirstReturnMass_le_residual
    (package : ForcedFirstReturnPotentialPackage)
    (stem : List Nat) (forcedStarts : Finset Nat)
    (subtree : Nat -> PrefixTree Nat)
    (hvalid : ∀ p ∈ forcedStarts,
      package.Valid (stem ++ [p]) (subtree p))
    (hforced : ∀ p ∈ forcedStarts,
      package.isContinuingForced (stem ++ [p]))
    {residual : Real}
    (hscalar :
      (∑ p ∈ forcedStarts,
        reciprocalPrimeEdgeWeight stem p *
          package.forcedPotential (stem ++ [p])) <= residual) :
    (∑ p ∈ forcedStarts,
      reciprocalPrimeEdgeWeight stem p *
        PrefixTree.terminalMass reciprocalPrimeEdgeWeight
          package.exitPotential (stem ++ [p]) (subtree p)) <= residual :=
  (package.weightedFirstReturnMass_le_forcedPotential stem forcedStarts
    subtree hvalid hforced).trans hscalar

end ForcedFirstReturnPotentialPackage

/-! ## Candidate residual adapter -/

namespace ArithmeticTreeState.FiniteCandidatePrimeScan

variable {ctx : ArithmeticTreeContext}

/-- The mixed candidate local bound with the first forced step split into
immediate candidate exits and genuinely continuing forced starts. -/
theorem localChildBound_with_firstReturnSplit
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : ArithmeticTreeState.FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K) (hKH : pkg.H < K)
    (firstReturn : ForcedFirstReturnPotentialPackage)
    (budget : List Nat -> Real) (stem : List Nat)
    (immediateExits continuingStarts : Finset Nat)
    (hscanExcursions :
      Disjoint scan.eligibleFinset (immediateExits ∪ continuingStarts))
    (hexitContinuing : Disjoint immediateExits continuingStarts)
    (hcandidateBudget : ∀ p ∈ scan.eligibleFinset,
      budget (stem ++ [p]) = costs.classifiedCost p)
    (hexitBudget : ∀ p ∈ immediateExits,
      budget (stem ++ [p]) = firstReturn.exitPotential (stem ++ [p]))
    (hcontinuingBudget : ∀ p ∈ continuingStarts,
      budget (stem ++ [p]) =
        firstReturn.forcedPotential (stem ++ [p]))
    (hscalar :
      (∑ p ∈ immediateExits,
          reciprocalPrimeEdgeWeight stem p *
            firstReturn.exitPotential (stem ++ [p])) +
        (∑ p ∈ continuingStarts,
          reciprocalPrimeEdgeWeight stem p *
            firstReturn.forcedPotential (stem ++ [p])) <=
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K
          (finalPrimeFrontier state.frontier scan.primes)).potential)
    (hparentBudget : budget stem =
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K state.frontier).potential) :
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem
      (scan.eligibleFinset ∪ (immediateExits ∪ continuingStarts)) := by
  apply scan.localChildBound_with_forcedResidual pkg hmatch state costs hKH
    budget stem (immediateExits ∪ continuingStarts) hscanExcursions
    hcandidateBudget
  · rw [Finset.sum_union hexitContinuing]
    calc
      (∑ p ∈ immediateExits,
          reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p])) +
          ∑ p ∈ continuingStarts,
            reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p]) =
        (∑ p ∈ immediateExits,
            reciprocalPrimeEdgeWeight stem p *
              firstReturn.exitPotential (stem ++ [p])) +
          ∑ p ∈ continuingStarts,
            reciprocalPrimeEdgeWeight stem p *
              firstReturn.forcedPotential (stem ++ [p]) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro p hp
          rw [hexitBudget p hp]
        · apply Finset.sum_congr rfl
          intro p hp
          rw [hcontinuingBudget p hp]
      _ <= (finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K
            (finalPrimeFrontier state.frontier scan.primes)).potential :=
        hscalar
  · exact hparentBudget

/-- The mixed candidate local bound pays each forced-start child by its fixed
forced potential. The finite first-return subtree is certified separately by
`ForcedFirstReturnPotentialPackage.firstReturnMass_le_externalBudget`; its
terminal set therefore cannot change this parent budget. -/
theorem localChildBound_with_forcedFirstReturn
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} (state : ArithmeticTreeState ctx)
    (scan : ArithmeticTreeState.FiniteCandidatePrimeScan state)
    (costs : state.CandidateChildCharges K) (hKH : pkg.H < K)
    (firstReturn : ForcedFirstReturnPotentialPackage)
    (budget : List Nat -> Real) (stem : List Nat)
    (forcedStarts : Finset Nat)
    (hdisjoint : Disjoint scan.eligibleFinset forcedStarts)
    (hcandidateBudget : ∀ p ∈ scan.eligibleFinset,
      budget (stem ++ [p]) = costs.classifiedCost p)
    (hforcedBudget : ∀ p ∈ forcedStarts,
      budget (stem ++ [p]) =
        firstReturn.forcedPotential (stem ++ [p]))
    (hscalar :
      (∑ p ∈ forcedStarts,
        reciprocalPrimeEdgeWeight stem p *
          firstReturn.forcedPotential (stem ++ [p])) <=
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K
          (finalPrimeFrontier state.frontier scan.primes)).potential)
    (hparentBudget : budget stem =
      (finiteCandidateFrontier
        (Real.log (sigma state.current : Real)) K state.frontier).potential) :
    PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight budget stem
      (scan.eligibleFinset ∪ forcedStarts) := by
  apply scan.localChildBound_with_forcedResidual pkg hmatch state costs hKH
    budget stem forcedStarts hdisjoint hcandidateBudget
  · calc
      (∑ p ∈ forcedStarts,
        reciprocalPrimeEdgeWeight stem p * budget (stem ++ [p])) =
          ∑ p ∈ forcedStarts,
            reciprocalPrimeEdgeWeight stem p *
              firstReturn.forcedPotential (stem ++ [p]) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hforcedBudget p hp]
      _ <= (finiteCandidateFrontier
          (Real.log (sigma state.current : Real)) K
            (finalPrimeFrontier state.frontier scan.primes)).potential :=
        hscalar
  · exact hparentBudget

end ArithmeticTreeState.FiniteCandidatePrimeScan

end

end LeanProofs.E469.Main
