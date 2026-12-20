-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/TreeBoundary.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.Bootstrap
import LeanProofs.E469.Main.CandidatePotential
import LeanProofs.E469.Main.ForcedTree
import LeanProofs.E469.Main.TreeInstantiation
import Mathlib.Tactic

/-!
# Bellman tree boundary

This module connects the proved candidate, forced, and bootstrap inequalities
to `PrefixTree.Admissible`. Numerical hypotheses that are not yet derived from
the arithmetic state are fields of an explicit boundary package.
-/

namespace LeanProofs.E469.Main

open scoped BigOperators

noncomputable section

/-- The forced logarithmic factor is nonnegative in the range used by the
large-frontier argument. -/
theorem forcedZ_nonneg_of_one_le {sigma frontier : ℝ}
    (hsigma : 1 ≤ sigma) (hfrontier : 1 ≤ frontier) :
    0 ≤ forcedZ sigma frontier := by
  have hlogFrontier : 0 ≤ Real.log (2 * frontier) :=
    (Real.log_pos (by nlinarith : 1 < 2 * frontier)).le
  simp only [forcedZ]
  exact add_nonneg zero_le_one
    (div_nonneg (Real.log_nonneg hsigma) hlogFrontier)

/-- The forced potential is nonnegative under its natural sign conditions. -/
theorem forcedW_nonneg {A a sigma tau frontier : ℝ}
    (hA : 0 ≤ A) (hsigma : 1 ≤ sigma) (hfrontier : 1 ≤ frontier) :
    0 ≤ forcedW A a sigma tau frontier := by
  simp only [forcedW]
  positivity [forcedZ_nonneg_of_one_le hsigma hfrontier]

/-- The packaged damped prime-tail estimate and the threshold inequality give
the continuing-child quarter bound from equation (5.8). -/
theorem continuingForcedCost_le_quarter_of_threshold
    (pkg : PrimeEstimatePackage) {A a sigma tau frontier : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hsigma : 1 ≤ sigma)
    (htau : 1 ≤ tau) (hforced : tau ≤ frontier)
    (hfrontier : 2 ≤ frontier)
    (hthreshold : 8 * Real.exp (2 * a) * pkg.tailConstant a ≤
      Real.log (2 * frontier)) :
    continuingForcedCost A a sigma tau frontier ≤
      forcedW A a sigma tau frontier / 4 := by
  have hcost := continuingForcedCost_le pkg hA ha hsigma htau hforced hfrontier
  have hlog : 0 < Real.log (2 * frontier) :=
    Real.log_pos (by nlinarith)
  have hparent : 0 ≤ forcedW A a sigma tau frontier :=
    forcedW_nonneg hA hsigma (one_le_two.trans hfrontier)
  apply continuingCost_le_quarter pkg hlog hthreshold hparent
  calc
    continuingForcedCost A a sigma tau frontier ≤
        (2 * A * Real.exp (2 * a) * forcedZ sigma frontier) *
          (pkg.tailConstant a * Real.exp (-a * (frontier / tau)) /
            Real.log (2 * frontier)) := hcost
    _ = (2 * Real.exp (2 * a) * pkg.tailConstant a /
          Real.log (2 * frontier)) *
        forcedW A a sigma tau frontier := by
      simp only [forcedW]
      ring

/-- If the current forced ratio is at most three, the parent forced potential
dominates the lower expression used for exit children. -/
theorem forcedW_lower_of_ratio_le_three
    {A a sigma tau frontier : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hsigma : 1 ≤ sigma) (hfrontier : 1 ≤ frontier)
    (hratio : frontier / tau ≤ 3) :
    A * Real.exp (-3 * a) * forcedZ sigma frontier ≤
      forcedW A a sigma tau frontier := by
  have hexponent : -3 * a ≤ -a * (frontier / tau) := by
    have hneg : -a ≤ 0 := by linarith
    have hmul := mul_le_mul_of_nonpos_left hratio hneg
    nlinarith
  have hexp : Real.exp (-3 * a) ≤
      Real.exp (-a * (frontier / tau)) := Real.exp_le_exp.mpr hexponent
  simp only [forcedW]
  gcongr
  exact forcedZ_nonneg_of_one_le hsigma hfrontier

/-- Full forced-state Bellman boundary. The continuing cost is the actual
infinite sum from `ForcedTree`; only the short-interval exit estimate is an
explicit input. -/
theorem forcedBoundaryCost_le_parent
    (pkg : PrimeEstimatePackage) {A a sigma tau frontier exiting : ℝ}
    (hA0 : 0 ≤ A) (ha : 0 < a) (hsigma : 1 ≤ sigma)
    (htau : 1 ≤ tau) (hforced : tau ≤ frontier)
    (hfrontier : 2 ≤ frontier)
    (hratio : frontier / tau ≤ 3)
    (hlog : 1 ≤ Real.log (2 * frontier))
    (hcontinuingThreshold :
      8 * Real.exp (2 * a) * pkg.tailConstant a ≤
        Real.log (2 * frontier))
    (hA : 8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a) ≤ A)
    (hexiting : exiting ≤
      2 * (pkg.cUpper * pkg.M3) / Real.log (2 * frontier) *
        forcedZ sigma frontier) :
    exiting + continuingForcedCost A a sigma tau frontier ≤
      forcedW A a sigma tau frontier := by
  have hparent : 0 ≤ forcedW A a sigma tau frontier :=
    forcedW_nonneg hA0 hsigma (one_le_two.trans hfrontier)
  have hcontinue : continuingForcedCost A a sigma tau frontier ≤
      forcedW A a sigma tau frontier / 4 :=
    continuingForcedCost_le_quarter_of_threshold pkg hA0 ha hsigma htau
      hforced hfrontier hcontinuingThreshold
  have hz : 0 ≤ forcedZ sigma frontier :=
    forcedZ_nonneg_of_one_le hsigma (one_le_two.trans hfrontier)
  have hparentLower :
      A * Real.exp (-3 * a) * forcedZ sigma frontier ≤
        forcedW A a sigma tau frontier :=
    forcedW_lower_of_ratio_le_three hA0 ha.le hsigma
      (one_le_two.trans hfrontier) hratio
  have hexit : exiting ≤ forcedW A a sigma tau frontier / 4 :=
    exitingCost_le_quarter pkg hlog hz hA hparentLower hexiting
  exact forced_bellman_of_quarter_bounds hparent hcontinue hexit

/-- A concrete forced child finset satisfies `LocalChildBound` once its sum is
dominated by the proved exit-plus-continuing boundary cost. -/
theorem forcedLocalChildBound_of_cost
    (pkg : PrimeEstimatePackage)
    {α : Type*} [DecidableEq α]
    {A a sigma tau frontier exiting : ℝ}
    (hA0 : 0 ≤ A) (ha : 0 < a) (hsigma : 1 ≤ sigma)
    (htau : 1 ≤ tau) (hforced : tau ≤ frontier)
    (hfrontier : 2 ≤ frontier)
    (hratio : frontier / tau ≤ 3)
    (hlog : 1 ≤ Real.log (2 * frontier))
    (hcontinuingThreshold :
      8 * Real.exp (2 * a) * pkg.tailConstant a ≤
        Real.log (2 * frontier))
    (hA : 8 * (pkg.cUpper * pkg.M3) * Real.exp (3 * a) ≤ A)
    (hexiting : exiting ≤
      2 * (pkg.cUpper * pkg.M3) / Real.log (2 * frontier) *
        forcedZ sigma frontier)
    (edgeWeight : List α → α → ℝ) (budget : List α → ℝ)
    (stem : List α) (children : Finset α)
    (hchildren :
      (∑ child ∈ children,
        edgeWeight stem child * budget (stem ++ [child])) ≤
          exiting + continuingForcedCost A a sigma tau frontier)
    (hbudget : budget stem = forcedW A a sigma tau frontier) :
    PrefixTree.LocalChildBound edgeWeight budget stem children := by
  unfold PrefixTree.LocalChildBound
  calc
    (∑ child ∈ children,
      edgeWeight stem child * budget (stem ++ [child])) ≤
        exiting + continuingForcedCost A a sigma tau frontier := hchildren
    _ ≤ forcedW A a sigma tau frontier :=
      forcedBoundaryCost_le_parent pkg hA0 ha hsigma htau hforced hfrontier
        hratio hlog hcontinuingThreshold hA hexiting
    _ = budget stem := hbudget.symm

namespace CandidateFrontier

/-- An actual candidate child charge accumulated along the same ordered
frontier path used by exact telescoping. -/
def actualPathCost (actualCost : CandidateFrontier → ℝ → ℝ) :
    CandidateFrontier → List ℝ → ℝ
  | _, [] => 0
  | state, p :: ps =>
      actualCost state p + actualPathCost actualCost (state.advance p) ps

/-- Pointwise domination by formal candidate edge costs gives domination of
the whole finite ordered candidate path. -/
theorem actualPathCost_le_pathCost
    (actualCost : CandidateFrontier → ℝ → ℝ)
    (state : CandidateFrontier) (primes : List ℝ)
    (hpositive : ∀ p ∈ primes, 0 < p)
    (hactual : ∀ s p, 0 < p → actualCost s p ≤ s.edgeCost p) :
    state.actualPathCost actualCost primes ≤ state.pathCost primes := by
  induction primes generalizing state with
  | nil => simp [actualPathCost, pathCost]
  | cons p primes ih =>
      have hp : 0 < p := hpositive p (by simp)
      have htail : ∀ q ∈ primes, 0 < q := by
        intro q hq
        exact hpositive q (by simp [hq])
      simp only [actualPathCost, pathCost]
      exact add_le_add (hactual state p hp)
        (ih (state := state.advance p) htail)

/-- Candidate boundary closure. Formal candidate child costs telescope, and
any forced-excursion charge below the residual potential fits in the exact
deficit. -/
theorem actualPathCost_add_excursion_le_potential
    (actualCost : CandidateFrontier → ℝ → ℝ)
    (state : CandidateFrontier) (primes : List ℝ) (excursionCost : ℝ)
    (hpositive : ∀ p ∈ primes, 0 < p)
    (hactual : ∀ s p, 0 < p → actualCost s p ≤ s.edgeCost p)
    (hexcursion : excursionCost ≤ (state.advancePath primes).potential) :
    state.actualPathCost actualCost primes + excursionCost ≤ state.potential := by
  have hpath := actualPathCost_le_pathCost actualCost state primes
    hpositive hactual
  rw [pathCost_eq_potential_sub_advancePath state primes hpositive] at hpath
  linarith

/-- A concrete candidate child finset satisfies `LocalChildBound` when its
sum is dominated by the exact candidate path plus the excursion charge. -/
theorem localChildBound_of_path
    {α : Type*} [DecidableEq α]
    (actualCost : CandidateFrontier → ℝ → ℝ)
    (state : CandidateFrontier) (primes : List ℝ) (excursionCost : ℝ)
    (hpositive : ∀ p ∈ primes, 0 < p)
    (hactual : ∀ s p, 0 < p → actualCost s p ≤ s.edgeCost p)
    (hexcursion : excursionCost ≤ (state.advancePath primes).potential)
    (edgeWeight : List α → α → ℝ) (budget : List α → ℝ)
    (stem : List α) (children : Finset α)
    (hchildren :
      (∑ child ∈ children,
        edgeWeight stem child * budget (stem ++ [child])) ≤
          state.actualPathCost actualCost primes + excursionCost)
    (hbudget : budget stem = state.potential) :
    PrefixTree.LocalChildBound edgeWeight budget stem children := by
  unfold PrefixTree.LocalChildBound
  calc
    (∑ child ∈ children,
      edgeWeight stem child * budget (stem ++ [child])) ≤
        state.actualPathCost actualCost primes + excursionCost := hchildren
    _ ≤ state.potential :=
      actualPathCost_add_excursion_le_potential actualCost state primes
        excursionCost hpositive hactual hexcursion
    _ = budget stem := hbudget.symm

end CandidateFrontier

/-- A certified bootstrap row bounds its affine child cost at every
nonnegative logarithmic state. -/
theorem BootstrapCertificate.head_eval_le
    {row : BootstrapRow} {rows : List BootstrapRow}
    {a : ℝ} {later : List ℝ}
    (hcert : BootstrapCertificate (row :: rows) (a :: later))
    {y : ℝ} (hy : 0 ≤ y) :
    (row later).eval y ≤ a * (1 + y) := by
  cases hcert with
  | cons ha hc hl _ => exact AffineCost.eval_le_mul_one_add hy hc hl

/-- A bootstrap row upper bound discharges a concrete local child budget. -/
theorem bootstrapLocalChildBound_of_row
    {α : Type*} [DecidableEq α]
    {row : BootstrapRow} {rows : List BootstrapRow}
    {a y : ℝ} {later : List ℝ}
    (hcert : BootstrapCertificate (row :: rows) (a :: later))
    (hy : 0 ≤ y)
    (edgeWeight : List α → α → ℝ) (budget : List α → ℝ)
    (stem : List α) (children : Finset α)
    (hchildren :
      (∑ child ∈ children,
        edgeWeight stem child * budget (stem ++ [child])) ≤
          (row later).eval y)
    (hbudget : a * (1 + y) <= budget stem) :
    PrefixTree.LocalChildBound edgeWeight budget stem children := by
  unfold PrefixTree.LocalChildBound
  calc
    (∑ child ∈ children,
      edgeWeight stem child * budget (stem ++ [child])) ≤
        (row later).eval y := hchildren
    _ ≤ a * (1 + y) := hcert.head_eval_le hy
    _ <= budget stem := hbudget

/-- The three arithmetic branch regimes and an inactive empty-fiber mode. -/
inductive BellmanMode where
  | candidate
  | forced
  | bootstrap
  | inactive
  deriving DecidableEq

/-- Proof-producing data for a branch that has no active arithmetic state.
Its child set is empty, so budget nonnegativity is the only scalar fact needed
for the local Bellman inequality. -/
structure InactiveBoundaryWitness
    {α : Type*} [DecidableEq α]
    (budget : List α -> Real) (stem : List α) (children : Finset α) where
  children_eq_empty : children = ∅
  budget_nonneg : 0 <= budget stem

namespace InactiveBoundaryWitness

/-- An inactive empty-child witness generates its local Bellman bound. -/
theorem localChildBound
    {α : Type*} [DecidableEq α]
    {edgeWeight : List α -> α -> Real} {budget : List α -> Real}
    {stem : List α} {children : Finset α}
    (witness : InactiveBoundaryWitness budget stem children) :
    PrefixTree.LocalChildBound edgeWeight budget stem children := by
  unfold PrefixTree.LocalChildBound
  rw [witness.children_eq_empty]
  simpa using witness.budget_nonneg

end InactiveBoundaryWitness

/-- Explicit local boundary obligations. `validChildren` records eligibility
and any arithmetic state constraints for the active child finset. -/
structure BellmanBoundaryPackage (α : Type*) [DecidableEq α] where
  edgeWeight : List α → α → ℝ
  terminalCharge : List α → ℝ
  budget : List α → ℝ
  mode : List α → BellmanMode
  validTerminal : List α → Prop
  validChildren : List α → Finset α → Prop
  edgeWeight_nonneg : ∀ stem child, 0 ≤ edgeWeight stem child
  terminal_bound : ∀ stem, validTerminal stem →
    terminalCharge stem ≤ budget stem
  candidate_bound : ∀ stem children, mode stem = .candidate →
    validChildren stem children →
    PrefixTree.LocalChildBound edgeWeight budget stem children
  forced_bound : ∀ stem children, mode stem = .forced →
    validChildren stem children →
    PrefixTree.LocalChildBound edgeWeight budget stem children
  bootstrap_bound : ∀ stem children, mode stem = .bootstrap →
    validChildren stem children →
    PrefixTree.LocalChildBound edgeWeight budget stem children
  inactiveWitness : ∀ stem children, mode stem = .inactive →
    validChildren stem children →
    InactiveBoundaryWitness budget stem children

namespace BellmanBoundaryPackage

variable {α : Type*} [DecidableEq α]

/-- A finite prefix tree satisfies the arithmetic boundary conditions at each
of its active nodes. -/
def ValidTree (package : BellmanBoundaryPackage α) :
    List α → PrefixTree α → Prop
  | stem, .terminal => package.validTerminal stem
  | stem, .branch children subtree =>
      package.validChildren stem children ∧
      ∀ child ∈ children,
        ValidTree package (stem ++ [child]) (subtree child)

/-- Valid boundary data produce the recursive `PrefixTree.Admissible`
certificate required by the finite mass induction. -/
theorem admissible_of_validTree (package : BellmanBoundaryPackage α)
    (stem : List α) (tree : PrefixTree α)
    (hvalid : package.ValidTree stem tree) :
    PrefixTree.Admissible package.edgeWeight package.terminalCharge
      package.budget stem tree := by
  induction tree generalizing stem with
  | terminal => exact package.terminal_bound stem hvalid
  | branch children subtree ih =>
      refine ⟨?_, ?_⟩
      · cases hmode : package.mode stem with
        | candidate =>
            exact package.candidate_bound stem children hmode hvalid.1
        | forced =>
            exact package.forced_bound stem children hmode hvalid.1
        | bootstrap =>
            exact package.bootstrap_bound stem children hmode hvalid.1
        | inactive =>
            exact (package.inactiveWitness stem children hmode hvalid.1).localChildBound
      · intro child hchild
        exact ih child (stem ++ [child]) (hvalid.2 child hchild)

/-- A validated indexed word family yields the prefix-closure model consumed
by the countable artificial-frontier theorem. -/
def toPrefixClosureModel {ι : Type*} [DecidableEq ι]
    (package : BellmanBoundaryPackage α)
    (word : ι → List α) (hinjective : Function.Injective word)
    (hprefix : ∀ i j, word i <+: word j → word i = word j)
    (hvalid : ∀ terminals : Finset ι,
      package.ValidTree []
        (PrefixTree.prefixTrie (terminals.image word))) :
    PrefixClosureModel ι α where
  word := word
  word_injective := hinjective
  word_prefixFree := hprefix
  edgeWeight := package.edgeWeight
  terminalCharge := package.terminalCharge
  budget := package.budget
  edgeWeight_nonneg := package.edgeWeight_nonneg
  admissible := fun terminals =>
    package.admissible_of_validTree [] _ (hvalid terminals)

end BellmanBoundaryPackage

end

end LeanProofs.E469.Main
