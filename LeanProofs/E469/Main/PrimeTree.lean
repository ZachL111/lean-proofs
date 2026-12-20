-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PrimeTree.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite weighted prefix trees

This module isolates the finite combinatorial induction used in Section 7 of
the manuscript.  Labels are abstract, so later modules may instantiate them
with eligible primes without importing the unfinished arithmetic state.

A `PrefixTree` has finitely many active child labels at every branch.  Its
terminal words are prefix-free.  Edge weights may depend on the complete
prefix, which is needed for the candidate, forced, and bootstrap potentials.
The main theorem says that nonnegative edge weights, local child-budget
inequalities, and terminal charge bounds imply a global terminal-mass bound
at the root.
-/

namespace LeanProofs.E469.Main

open scoped BigOperators

/-- A rooted prefix tree with finitely many active child labels at each branch. -/
inductive PrefixTree (α : Type*) [DecidableEq α] where
  | terminal : PrefixTree α
  | branch (children : Finset α) (subtree : α → PrefixTree α) : PrefixTree α

namespace PrefixTree

variable {α : Type*} [DecidableEq α]
variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- `IsTerminalWord t w` means that following the labels in `w` reaches a
terminal node of `t`. -/
inductive IsTerminalWord : PrefixTree α → List α → Prop where
  | terminal : IsTerminalWord .terminal []
  | branch {children : Finset α} {subtree : α → PrefixTree α} {a : α}
      {word : List α} (ha : a ∈ children)
      (hword : IsTerminalWord (subtree a) word) :
      IsTerminalWord (.branch children subtree) (a :: word)

/-- The terminal words of a finite prefix tree are prefix-free. -/
theorem terminalWords_prefixFree {t : PrefixTree α} {u v : List α}
    (hu : IsTerminalWord t u) (hv : IsTerminalWord t v)
    (hprefix : u <+: v) : u = v := by
  induction hu generalizing v with
  | terminal =>
      cases hv
      rfl
  | @branch children subtree a word ha hword ih =>
      cases hv with
      | @branch _ _ b tail hb htail =>
          have hab : a = b := (List.cons_prefix_cons.mp hprefix).1
          subst b
          have htailPrefix : word <+: tail :=
            (List.cons_prefix_cons.mp hprefix).2
          exact congrArg (List.cons a) (ih htail htailPrefix)

/-- A finite family of words is prefix-free when no member is a proper prefix
of another member. -/
def IsPrefixFree (words : Finset (List α)) : Prop :=
  ∀ ⦃u⦄, u ∈ words → ∀ ⦃v⦄, v ∈ words → u <+: v → u = v

/-- A finite subfamily of the terminal words of a prefix tree. -/
def IsTerminalFamily (t : PrefixTree α) (words : Finset (List α)) : Prop :=
  ∀ ⦃word⦄, word ∈ words → IsTerminalWord t word

/-- Every finite family selected from the terminal words is prefix-free. -/
theorem IsTerminalFamily.prefixFree {t : PrefixTree α}
    {words : Finset (List α)} (hfamily : IsTerminalFamily t words) :
    IsPrefixFree words := by
  intro u hu v hv hprefix
  exact terminalWords_prefixFree (hfamily hu) (hfamily hv) hprefix

/-- The multiplicative weight of a word starting from `stem`.  Edge weights
may depend on the full word stem already traversed. -/
def pathWeight (edgeWeight : List α → α → R) :
    List α → List α → R
  | _, [] => 1
  | stem, a :: word =>
      edgeWeight stem a * pathWeight edgeWeight (stem ++ [a]) word

/-- The recursively aggregated mass of all terminal nodes below a prefix. -/
def terminalMass (edgeWeight : List α → α → R)
    (terminalCharge : List α → R) :
    List α → PrefixTree α → R
  | stem, .terminal => terminalCharge stem
  | stem, .branch children subtree =>
      ∑ a ∈ children,
        edgeWeight stem a *
          terminalMass edgeWeight terminalCharge (stem ++ [a]) (subtree a)

/-- The explicit local Bellman or Kraft inequality at one branch. -/
def LocalChildBound (edgeWeight : List α → α → R)
    (budget : List α → R) (stem : List α) (children : Finset α) : Prop :=
  (∑ a ∈ children,
      edgeWeight stem a * budget (stem ++ [a])) ≤ budget stem

/-- Local conditions sufficient for a potential to bound terminal mass.
At a terminal node the terminal charge is at most the budget.  At a branch,
the edge-weighted child budgets sum to at most the parent budget, and the same
conditions hold recursively in every active child. -/
def Admissible (edgeWeight : List α → α → R)
    (terminalCharge budget : List α → R) :
    List α → PrefixTree α → Prop
  | stem, .terminal => terminalCharge stem ≤ budget stem
  | stem, .branch children subtree =>
      LocalChildBound edgeWeight budget stem children ∧
      ∀ a ∈ children,
        Admissible edgeWeight terminalCharge budget
          (stem ++ [a]) (subtree a)

/-- Finite-tree mass induction: nonnegative edge weights and explicit local
child inequalities imply that the total weighted terminal charge is at most
the budget at the root. -/
theorem terminalMass_le_budget (edgeWeight : List α → α → R)
    (terminalCharge budget : List α → R) (stem : List α)
    (t : PrefixTree α) (hedge : ∀ p a, 0 ≤ edgeWeight p a)
    (h : Admissible edgeWeight terminalCharge budget stem t) :
    terminalMass edgeWeight terminalCharge stem t ≤ budget stem := by
  induction t generalizing stem with
  | terminal =>
      exact h
  | branch children subtree ih =>
      rw [terminalMass]
      calc
        (∑ a ∈ children,
            edgeWeight stem a *
              terminalMass edgeWeight terminalCharge
                (stem ++ [a]) (subtree a))
            ≤ ∑ a ∈ children,
                edgeWeight stem a * budget (stem ++ [a]) := by
              exact Finset.sum_le_sum fun a ha =>
                mul_le_mul_of_nonneg_left
                  (ih a (stem ++ [a]) (h.2 a ha))
                  (hedge stem a)
        _ ≤ budget stem := h.1

/-- Root form of `terminalMass_le_budget`. -/
theorem terminalMass_le_rootBudget (edgeWeight : List α → α → R)
    (terminalCharge budget : List α → R) (t : PrefixTree α)
    (hedge : ∀ p a, 0 ≤ edgeWeight p a)
    (h : Admissible edgeWeight terminalCharge budget [] t) :
    terminalMass edgeWeight terminalCharge [] t ≤ budget [] :=
  terminalMass_le_budget edgeWeight terminalCharge budget [] t hedge h

end PrefixTree

end LeanProofs.E469.Main
