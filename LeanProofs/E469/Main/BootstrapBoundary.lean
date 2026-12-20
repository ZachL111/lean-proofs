-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/BootstrapBoundary.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ForcedExitBound
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Concrete finite bootstrap boundary

This module turns the four low-frontier child alternatives from Section 6
into an explicit affine `BootstrapRow`, combines such rows by backward
induction, and connects the resulting certificate to the local Bellman bound.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-! ## Typed child classification -/

/-- The four disjoint low-frontier alternatives from Section 6. -/
inductive LowFrontierChildKind where
  | terminalHit
  | laterLow
  | largeCandidate
  | largeForced
  deriving DecidableEq

-- port: the original derives `Fintype` here. Mathlib v4.33.1's enum `Fintype` deriving handler fails on this type
-- (and on a fresh 4-constructor enum; its generated `rw [Finset.mem_mk, ...]` no longer matches), so the instance is written out
-- with the same element list, in constructor order, as the handler generates.
instance : Fintype LowFrontierChildKind where
  elems := ⟨↑[LowFrontierChildKind.terminalHit, .laterLow, .largeCandidate, .largeForced], by decide⟩
  complete := by intro x; cases x <;> decide

/-- Data carried by each low-frontier alternative.

For `terminalHit` and `largeCandidate`, the constructor carries the complete
affine edge cost. For `laterLow`, `laterIndex` selects an already computed
coefficient, `edgeWeight` is the reciprocal-prime path weight, and `logStep`
is the increment `log (p + 1)`. Large forced children are handled by the
separate high-prime coefficient package below. -/
inductive LowFrontierChildAlternative where
  | terminalHit (cost : AffineCost)
  | laterLow (laterIndex : Nat) (edgeWeight logStep : Real)
      (baseCost : AffineCost)
  | largeCandidate (cost : AffineCost)
  | largeForced

namespace LowFrontierChildAlternative

/-- The constructor tag of an alternative. -/
def kind : LowFrontierChildAlternative -> LowFrontierChildKind
  | .terminalHit _ => .terminalHit
  | .laterLow _ _ _ _ => .laterLow
  | .largeCandidate _ => .largeCandidate
  | .largeForced => .largeForced

/-- Affine cost of alternatives 1 through 3. Alternative 4 is supplied by
the high-prime coefficient package. -/
def finiteAffineCost (later : List Real) :
    LowFrontierChildAlternative -> AffineCost
  | .terminalHit cost => cost
  | .laterLow laterIndex edgeWeight logStep baseCost =>
      let a := later.getD laterIndex 0
      { constant := baseCost.constant + edgeWeight * a * (1 + logStep)
        logCoeff := baseCost.logCoeff + edgeWeight * a }
  | .largeCandidate cost => cost
  | .largeForced => { constant := 0, logCoeff := 0 }

end LowFrontierChildAlternative

/-- Children in one constructor fiber. -/
def bootstrapChildrenOfKind {α : Type*} [DecidableEq α]
    (children : Finset α) (classify : α -> LowFrontierChildAlternative)
    (target : LowFrontierChildKind) : Finset α :=
  children.filter fun child => (classify child).kind = target

/-- Every child belongs to exactly one constructor fiber. This is the formal
disjointness and exhaustiveness statement for the classification. -/
theorem mem_bootstrapChildrenOfKind_existsUnique
    {α : Type*} [DecidableEq α]
    (children : Finset α) (classify : α -> LowFrontierChildAlternative)
    {child : α} (hchild : child ∈ children) :
    ∃! target : LowFrontierChildKind,
      child ∈ bootstrapChildrenOfKind children classify target := by
  refine ⟨(classify child).kind, ?_, ?_⟩
  · simp [bootstrapChildrenOfKind, hchild]
  · intro target htarget
    exact (Finset.mem_filter.mp htarget).2.symm

/-- Distinct constructor fibers are disjoint. -/
theorem bootstrapChildrenOfKind_disjoint
    {α : Type*} [DecidableEq α]
    (children : Finset α) (classify : α -> LowFrontierChildAlternative)
    {left right : LowFrontierChildKind} (hne : left ≠ right) :
    Disjoint (bootstrapChildrenOfKind children classify left)
      (bootstrapChildrenOfKind children classify right) := by
  rw [Finset.disjoint_left]
  intro child hleft hright
  have hl := (Finset.mem_filter.mp hleft).2
  have hr := (Finset.mem_filter.mp hright).2
  exact hne (hl.symm.trans hr)

/-- A sum over children is the sum of its four disjoint constructor fibers. -/
theorem bootstrap_sum_partition
    {α : Type*} [DecidableEq α]
    (children : Finset α) (classify : α -> LowFrontierChildAlternative)
    (f : α -> Real) :
    (∑ child ∈ children, f child) =
      (∑ child ∈ bootstrapChildrenOfKind children classify .terminalHit,
        f child) +
      (∑ child ∈ bootstrapChildrenOfKind children classify .laterLow,
        f child) +
      (∑ child ∈ bootstrapChildrenOfKind children classify .largeCandidate,
        f child) +
      (∑ child ∈ bootstrapChildrenOfKind children classify .largeForced,
        f child) := by
  classical
  symm
  have huniv : (Finset.univ : Finset LowFrontierChildKind) =
      {.terminalHit, .laterLow, .largeCandidate, .largeForced} := by
    decide
  have hpartition :=
    Finset.sum_fiberwise_of_maps_to
      (s := children) (t := Finset.univ)
      (g := fun child => (classify child).kind)
      (fun _ _ => Finset.mem_univ _) f
  rw [huniv] at hpartition
  simpa [bootstrapChildrenOfKind, add_assoc] using hpartition

/-! ## Affine aggregation -/

/-- Sum a finite family of affine costs coefficientwise. -/
def sumAffineCost {α : Type*} (children : Finset α)
    (cost : α -> AffineCost) : AffineCost where
  constant := ∑ child ∈ children, (cost child).constant
  logCoeff := ∑ child ∈ children, (cost child).logCoeff

/-- Coefficientwise affine aggregation agrees with summing evaluations. -/
theorem sumAffineCost_eval {α : Type*} (children : Finset α)
    (cost : α -> AffineCost) (y : Real) :
    (sumAffineCost children cost).eval y =
      ∑ child ∈ children, (cost child).eval y := by
  simp only [sumAffineCost, AffineCost.eval, Finset.sum_add_distrib,
    Finset.sum_mul]

/-! ## High-prime coefficient series -/

/-- The unresolved quantitative high-prime tail is isolated into its two
coefficient series. This package does not assume a completed local Bellman
bound. -/
structure HighPrimeTailCoefficientPackage where
  constantTerm : Nat -> Real
  logCoeffTerm : Nat -> Real
  constantTerm_nonneg : forall p, 0 <= constantTerm p
  logCoeffTerm_nonneg : forall p, 0 <= logCoeffTerm p
  constantTerm_summable : Summable constantTerm
  logCoeffTerm_summable : Summable logCoeffTerm

namespace HighPrimeTailCoefficientPackage

/-- The affine cost formed by summing the two coefficient series. -/
def affineCost (package : HighPrimeTailCoefficientPackage) : AffineCost where
  constant := ∑' p, package.constantTerm p
  logCoeff := ∑' p, package.logCoeffTerm p

/-- Pointwise affine majorant associated with the coefficient terms. -/
def termMajorant (package : HighPrimeTailCoefficientPackage)
    (y : Real) (p : Nat) : Real :=
  package.constantTerm p + package.logCoeffTerm p * y

/-- The coefficient majorant is nonnegative for nonnegative logarithmic
state. -/
theorem termMajorant_nonneg (package : HighPrimeTailCoefficientPackage)
    {y : Real} (hy : 0 <= y) (p : Nat) :
    0 <= package.termMajorant y p := by
  exact add_nonneg (package.constantTerm_nonneg p)
    (mul_nonneg (package.logCoeffTerm_nonneg p) hy)

/-- The coefficient majorant is summable. -/
theorem termMajorant_summable (package : HighPrimeTailCoefficientPackage)
    (y : Real) : Summable (package.termMajorant y) := by
  exact package.constantTerm_summable.add
    (package.logCoeffTerm_summable.mul_right y)

/-- The sum of the coefficient majorant is exactly the affine evaluation. -/
theorem tsum_termMajorant (package : HighPrimeTailCoefficientPackage)
    (y : Real) :
    (∑' p, package.termMajorant y p) = package.affineCost.eval y := by
  simp only [termMajorant]
  rw [package.constantTerm_summable.tsum_add
    (package.logCoeffTerm_summable.mul_right y)]
  rw [package.logCoeffTerm_summable.tsum_mul_right]
  rfl

/-- A pointwise coefficient decomposition bounds every finite high-prime
subfamily by the total affine coefficient cost. -/
theorem finite_sum_le_affineCost
    (package : HighPrimeTailCoefficientPackage)
    (actualCost : Nat -> Real) (highPrimes : Finset Nat)
    {y : Real} (hy : 0 <= y)
    (hpoint : forall p, p ∈ highPrimes ->
      actualCost p <= package.termMajorant y p) :
    (∑ p ∈ highPrimes, actualCost p) <= package.affineCost.eval y := by
  have hsum := package.termMajorant_summable y
  calc
    (∑ p ∈ highPrimes, actualCost p) <=
        ∑ p ∈ highPrimes, package.termMajorant y p :=
      Finset.sum_le_sum fun p hp => hpoint p hp
    _ <= ∑' p, package.termMajorant y p :=
      hsum.sum_le_tsum highPrimes
        (fun p _ => package.termMajorant_nonneg hy p)
    _ = package.affineCost.eval y := package.tsum_termMajorant y

end HighPrimeTailCoefficientPackage

/-! ## Concrete bootstrap rows -/

/-- Add two affine costs coefficientwise. -/
def addAffineCost (left right : AffineCost) : AffineCost where
  constant := left.constant + right.constant
  logCoeff := left.logCoeff + right.logCoeff

/-- Evaluation respects coefficientwise addition. -/
theorem addAffineCost_eval (left right : AffineCost) (y : Real) :
    (addAffineCost left right).eval y = left.eval y + right.eval y := by
  simp only [addAffineCost, AffineCost.eval]
  ring

/-- One finite low-frontier row together with the uniform high-prime
coefficient series used by its large-forced children. -/
structure ConcreteBootstrapRow where
  children : Finset Nat
  classify : Nat -> LowFrontierChildAlternative
  highTail : HighPrimeTailCoefficientPackage

namespace ConcreteBootstrapRow

/-- The explicit `BootstrapRow` computed from finite alternatives 1 through
3 and the two high-prime coefficient sums. -/
def toBootstrapRow (row : ConcreteBootstrapRow) : BootstrapRow :=
  fun later =>
    addAffineCost
      (sumAffineCost row.children fun child =>
        (row.classify child).finiteAffineCost later)
      row.highTail.affineCost

/-- Large-forced alternatives contribute zero to the finite part because
their full coefficient series is added separately. -/
theorem largeForced_finiteAffineCost_eval_eq_zero
    (row : ConcreteBootstrapRow) (later : List Real) (y : Real) :
    (∑ child ∈ bootstrapChildrenOfKind row.children row.classify
        .largeForced,
      ((row.classify child).finiteAffineCost later).eval y) = 0 := by
  apply Finset.sum_eq_zero
  intro child hchild
  have hkind := (Finset.mem_filter.mp hchild).2
  cases hclass : row.classify child <;>
    simp [hclass, LowFrontierChildAlternative.kind,
      LowFrontierChildAlternative.finiteAffineCost, AffineCost.eval] at hkind ⊢

/-- Exact coefficient aggregation for one row, grouped by its four disjoint
constructor fibers. -/
theorem toBootstrapRow_eval_eq_partition
    (row : ConcreteBootstrapRow) (later : List Real) (y : Real) :
    (row.toBootstrapRow later).eval y =
      (∑ child ∈ bootstrapChildrenOfKind row.children row.classify
          .terminalHit,
        ((row.classify child).finiteAffineCost later).eval y) +
      (∑ child ∈ bootstrapChildrenOfKind row.children row.classify
          .laterLow,
        ((row.classify child).finiteAffineCost later).eval y) +
      (∑ child ∈ bootstrapChildrenOfKind row.children row.classify
          .largeCandidate,
        ((row.classify child).finiteAffineCost later).eval y) +
      row.highTail.affineCost.eval y := by
  rw [toBootstrapRow, addAffineCost_eval, sumAffineCost_eval]
  rw [bootstrap_sum_partition row.children row.classify]
  rw [row.largeForced_finiteAffineCost_eval_eq_zero later y]
  ring

/-- Disjoint and exhaustive aggregation of actual costs into the affine row.
The three finite alternatives are bounded directly; the large-forced fiber is
bounded from the pointwise high-prime coefficient terms. -/
theorem actual_sum_le_toBootstrapRow
    (row : ConcreteBootstrapRow) (later : List Real)
    (actualCost : Nat -> Real) {y : Real} (hy : 0 <= y)
    (hfinite : forall child, child ∈ row.children ->
      (row.classify child).kind ≠ .largeForced ->
      actualCost child <=
        ((row.classify child).finiteAffineCost later).eval y)
    (hforced : forall child,
      child ∈ bootstrapChildrenOfKind row.children row.classify .largeForced ->
      actualCost child <= row.highTail.termMajorant y child) :
    (∑ child ∈ row.children, actualCost child) <=
      (row.toBootstrapRow later).eval y := by
  let terminalChildren :=
    bootstrapChildrenOfKind row.children row.classify .terminalHit
  let laterChildren :=
    bootstrapChildrenOfKind row.children row.classify .laterLow
  let candidateChildren :=
    bootstrapChildrenOfKind row.children row.classify .largeCandidate
  let forcedChildren :=
    bootstrapChildrenOfKind row.children row.classify .largeForced
  have hterminal :
      (∑ child ∈ terminalChildren, actualCost child) <=
        ∑ child ∈ terminalChildren,
          ((row.classify child).finiteAffineCost later).eval y := by
    apply Finset.sum_le_sum
    intro child hchild
    apply hfinite child (Finset.mem_filter.mp hchild).1
    have hkind := (Finset.mem_filter.mp hchild).2
    rw [hkind]
    decide
  have hlater :
      (∑ child ∈ laterChildren, actualCost child) <=
        ∑ child ∈ laterChildren,
          ((row.classify child).finiteAffineCost later).eval y := by
    apply Finset.sum_le_sum
    intro child hchild
    apply hfinite child (Finset.mem_filter.mp hchild).1
    have hkind := (Finset.mem_filter.mp hchild).2
    rw [hkind]
    decide
  have hcandidate :
      (∑ child ∈ candidateChildren, actualCost child) <=
        ∑ child ∈ candidateChildren,
          ((row.classify child).finiteAffineCost later).eval y := by
    apply Finset.sum_le_sum
    intro child hchild
    apply hfinite child (Finset.mem_filter.mp hchild).1
    have hkind := (Finset.mem_filter.mp hchild).2
    rw [hkind]
    decide
  have hforcedBound :
      (∑ child ∈ forcedChildren, actualCost child) <=
        row.highTail.affineCost.eval y := by
    apply row.highTail.finite_sum_le_affineCost actualCost forcedChildren hy
    intro child hchild
    exact hforced child hchild
  rw [bootstrap_sum_partition row.children row.classify actualCost]
  rw [row.toBootstrapRow_eval_eq_partition later y]
  exact add_le_add (add_le_add (add_le_add hterminal hlater) hcandidate)
    hforcedBound

end ConcreteBootstrapRow

/-! ## Backward table and local boundary -/

/-- Convert a concrete finite table to the rows consumed by
`backwardBootstrap`. -/
def concreteBootstrapRows (rows : List ConcreteBootstrapRow) :
    List BootstrapRow :=
  rows.map ConcreteBootstrapRow.toBootstrapRow

/-- Coefficients selected by backward induction for a concrete table. -/
def concreteBootstrapCoefficients (rows : List ConcreteBootstrapRow) :
    List Real :=
  backwardBootstrap (concreteBootstrapRows rows)

/-- The explicit coefficients of every concrete table are certified. -/
theorem concreteBootstrapRows_certified (rows : List ConcreteBootstrapRow) :
    BootstrapCertificate (concreteBootstrapRows rows)
      (concreteBootstrapCoefficients rows) :=
  backwardBootstrap_certified (concreteBootstrapRows rows)

/-- The certified head of a concrete table discharges `LocalChildBound` once
the classified child sum has been aggregated into its row. -/
theorem bootstrapLocalChildBound_of_concreteTable
    (row : ConcreteBootstrapRow) (laterRows : List ConcreteBootstrapRow)
    {y : Real} (hy : 0 <= y)
    (edgeWeight : List Nat -> Nat -> Real)
    (budget : List Nat -> Real) (stem : List Nat)
    (hchildren :
      (∑ child ∈ row.children,
        edgeWeight stem child * budget (stem ++ [child])) <=
          (row.toBootstrapRow
            (backwardBootstrap (concreteBootstrapRows laterRows))).eval y)
    (hbudget :
      chooseBootstrapCoefficient
          (row.toBootstrapRow
            (backwardBootstrap (concreteBootstrapRows laterRows))) *
        (1 + y) <= budget stem) :
    PrefixTree.LocalChildBound edgeWeight budget stem row.children := by
  let abstractLater := concreteBootstrapRows laterRows
  let later := backwardBootstrap abstractLater
  let currentRow := row.toBootstrapRow
  let a := chooseBootstrapCoefficient (currentRow later)
  have hcert : BootstrapCertificate (currentRow :: abstractLater)
      (a :: later) := by
    simpa [a, later, currentRow, abstractLater, backwardBootstrap] using
      (backwardBootstrap_certified (currentRow :: abstractLater))
  apply bootstrapLocalChildBound_of_row hcert hy edgeWeight budget stem
    row.children
  · simpa [currentRow, later, abstractLater] using hchildren
  · simpa [a, currentRow, later, abstractLater] using hbudget

/-- Full concrete bootstrap boundary from typed child classification and
pointwise affine coefficient bounds. -/
theorem bootstrapLocalChildBound_of_classification
    (row : ConcreteBootstrapRow) (laterRows : List ConcreteBootstrapRow)
    {y : Real} (hy : 0 <= y)
    (actualCost : Nat -> Real)
    (hfinite : forall child, child ∈ row.children ->
      (row.classify child).kind ≠ .largeForced ->
      actualCost child <=
        ((row.classify child).finiteAffineCost
          (backwardBootstrap (concreteBootstrapRows laterRows))).eval y)
    (hforced : forall child,
      child ∈ bootstrapChildrenOfKind row.children row.classify .largeForced ->
      actualCost child <= row.highTail.termMajorant y child)
    (edgeWeight : List Nat -> Nat -> Real)
    (budget : List Nat -> Real) (stem : List Nat)
    (hactual : forall child, child ∈ row.children ->
      edgeWeight stem child * budget (stem ++ [child]) <= actualCost child)
    (hbudget :
      chooseBootstrapCoefficient
          (row.toBootstrapRow
            (backwardBootstrap (concreteBootstrapRows laterRows))) *
        (1 + y) <= budget stem) :
    PrefixTree.LocalChildBound edgeWeight budget stem row.children := by
  have hactualSum :
      (∑ child ∈ row.children,
        edgeWeight stem child * budget (stem ++ [child])) <=
          ∑ child ∈ row.children, actualCost child :=
    Finset.sum_le_sum fun child hchild => hactual child hchild
  have hrow := row.actual_sum_le_toBootstrapRow
    (backwardBootstrap (concreteBootstrapRows laterRows))
    actualCost hy hfinite hforced
  apply bootstrapLocalChildBound_of_concreteTable row laterRows hy
    edgeWeight budget stem
  · exact hactualSum.trans hrow
  · exact hbudget

end

end LeanProofs.E469.Main
