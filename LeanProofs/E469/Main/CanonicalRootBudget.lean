-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalRootBudget.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.BootstrapRealization
import LeanProofs.E469.Main.CanonicalScanBudget
import LeanProofs.E469.Main.CanonicalBoundaryAssembly

/-!
# Uniform canonical root budget

This module bounds the concrete scan-aware canonical budget at the empty
prefix.  The bound is uniform in the decorated root key.  An active root is
either in the two-coordinate bootstrap range or is a high candidate root.
An inactive root is either a terminal empty word or has zero fallback cost.
-/

namespace LeanProofs.E469.Main

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The two explicit root coefficients -/

/-- The finite prime set through the sentinel-one root is empty. -/
theorem primesThrough_one : primesThrough 1 = Finset.empty := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have htwo : 2 <= p := (mem_primesThrough.mp hp).1.two_le
  have hone : p <= 1 := (mem_primesThrough.mp hp).2
  omega

@[simp]
theorem finitePrimeC_one : finitePrimeC 1 = 1 := by
  rw [finitePrimeC, primesThrough_one]
  rfl

@[simp]
theorem finitePrimeS_one : finitePrimeS 1 = 0 := by
  rw [finitePrimeS, primesThrough_one]
  rfl

/-- The candidate potential at the sentinel-one root is exactly
`log (sigma value) + K`. -/
theorem canonicalCandidateBudget_nil_eq
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (key : DecoratedRootKey) :
    canonicalCandidateBudget selection key [] =
      Real.log (sigma key.value : Real) + selection.K := by
  unfold canonicalCandidateBudget
  simp only [canonicalNodeCurrent, List.prod_nil, Nat.mul_one,
    canonicalNodeFrontier, artificialFrontier_nil]
  rw [finiteCandidateFrontier_potential]
  simp [finitePrimeR]

/-- A single explicit coefficient covers both the root bootstrap table and
the root candidate potential. -/
def canonicalRootBudgetConstant
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) : Real :=
  max (uniformBootstrapCoefficient selection 1) (1 + |selection.K|)

theorem canonicalRootBudgetConstant_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) :
    0 <= canonicalRootBudgetConstant selection := by
  have hcandidate : 0 <= (1 : Real) + |selection.K| :=
    add_nonneg zero_le_one (abs_nonneg selection.K)
  exact hcandidate.trans (le_max_right _ _)

theorem canonicalCandidateBudget_nil_le
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (key : DecoratedRootKey) :
    canonicalCandidateBudget selection key [] <=
      canonicalRootBudgetConstant selection *
        (1 + Real.log (sigma key.value : Real)) := by
  have hy : 0 <= Real.log (sigma key.value : Real) :=
    Real.log_natCast_nonneg _
  have habs : 0 <= |selection.K| := abs_nonneg selection.K
  have hproduct :
      0 <= |selection.K| * Real.log (sigma key.value : Real) :=
    mul_nonneg habs hy
  rw [canonicalCandidateBudget_nil_eq]
  calc
    Real.log (sigma key.value : Real) + selection.K <=
        Real.log (sigma key.value : Real) + |selection.K| :=
      add_le_add_right (le_abs_self selection.K) _
    _ <= (1 + |selection.K|) *
        (1 + Real.log (sigma key.value : Real)) := by
      nlinarith
    _ <= canonicalRootBudgetConstant selection *
        (1 + Real.log (sigma key.value : Real)) := by
      apply mul_le_mul_of_nonneg_right
      · exact le_max_right _ _
      · linarith

/-! ## Active, terminal, and inactive roots -/

/-- Every active empty prefix is in candidate mode.  Its arithmetic root is
weird, hence its tau value is greater than two, while the stored root
frontier is one. -/
theorem canonicalNodeInCandidateMode_nil_of_active
    {key : DecoratedRootKey}
    (active : CanonicalProperPrefix key []) :
    canonicalNodeInCandidateMode key [] := by
  rw [active.canonicalNodeInCandidateMode_iff]
  unfold ArithmeticTreeState.InCandidateMode
  have hfrontier :
      (active.state active.fiber_nonempty).frontier = 1 := by
    unfold ArithmeticTreeState.frontier
    rw [CanonicalProperPrefix.state_word active.fiber_nonempty active]
    rfl
  rw [hfrontier]
  exact (show (1 : Rat) < 2 by norm_num).trans
    (active.state active.fiber_nonempty).weird.tau_gt_two

/-- At the empty prefix the scan-aware fallback is the base fallback. -/
@[simp]
theorem canonicalScanFallback_nil
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (baseFallback : DecoratedRootKey -> List Nat -> Real)
    (key : DecoratedRootKey) :
    canonicalScanFallback selection baseFallback key [] =
      baseFallback key [] := by
  simp [canonicalScanFallback, canonicalPredecessor]

/-- The concrete bootstrap fallback at the root satisfies the same uniform
bound.  This includes an active bootstrap root, a terminal empty word, and an
inactive root with no terminal. -/
theorem canonicalBootstrapFallback_nil_le
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (key : DecoratedRootKey) :
    canonicalBootstrapFallback selection key [] <=
      canonicalRootBudgetConstant selection *
        (1 + Real.log (sigma key.value : Real)) := by
  have hy : 0 <= Real.log (sigma key.value : Real) :=
    Real.log_natCast_nonneg _
  have honeY : 0 <= 1 + Real.log (sigma key.value : Real) := by
    linarith
  by_cases active : CanonicalProperPrefix key []
  · rw [canonicalBootstrapFallback_of_active selection active]
    simp only [canonicalNodeFrontier, artificialFrontier_nil,
      canonicalNodeCurrent, List.prod_nil, Nat.mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) honeY
  · by_cases terminal : CanonicalTerminalPrefix key []
    · rw [canonicalBootstrapFallback_of_terminal selection terminal]
      exact canonicalCandidateBudget_nil_le selection key
    · rw [show canonicalBootstrapFallback selection key [] = 0 by
        simp [canonicalBootstrapFallback, active, terminal]]
      exact mul_nonneg (canonicalRootBudgetConstant_nonneg selection) honeY

/-! ## The uniform scan-aware root theorem -/

/-- The complete concrete scan/bootstrap budget at the empty prefix has a
key-independent coefficient.  The high-forced case cannot occur at the root:
every active root is a candidate root. -/
theorem canonicalScanBudget_nil_le
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (key : DecoratedRootKey) :
    canonicalScanBudget selection (canonicalBootstrapFallback selection)
        key [] <=
      canonicalRootBudgetConstant selection *
        (1 + Real.log (sigma key.value : Real)) := by
  unfold canonicalScanBudget
  by_cases active : CanonicalProperPrefix key []
  · by_cases low : canonicalNodeInBootstrapRange selection key []
    · rw [CanonicalSelectedBudget.eq_fallback_of_active_of_low_range
        selection
        (canonicalScanFallback selection
          (canonicalBootstrapFallback selection)) active low.1 low.2]
      rw [canonicalScanFallback_nil]
      exact canonicalBootstrapFallback_nil_le selection key
    · have candidate := canonicalNodeInCandidateMode_nil_of_active active
      rw [CanonicalSelectedBudget.eq_candidate_of_active_of_not_bootstrap_of_candidate
        selection
        (canonicalScanFallback selection
          (canonicalBootstrapFallback selection)) active low candidate]
      exact canonicalCandidateBudget_nil_le selection key
  · rw [CanonicalSelectedBudget.eq_fallback_of_not_active selection
      (canonicalScanFallback selection
        (canonicalBootstrapFallback selection)) active]
    rw [canonicalScanFallback_nil]
    exact canonicalBootstrapFallback_nil_le selection key

/-! ## Adapter for the exact-fiber certificate -/

/-- The structural identity needed to connect an abstract exact-fiber
certificate to the concrete canonical budget.  A certificate constructed
with `canonicalScanBudget` proves this field by reflexivity. -/
structure CanonicalConcreteRootBudgetIdentity
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    (certificate :
      CanonicalExactFiberBoundaryCertificate matched selection) where
  root_budget_eq : forall key,
    (certificate.constructors key).budget [] =
      canonicalScanBudget selection (canonicalBootstrapFallback selection)
        key []

namespace CanonicalConcreteRootBudgetIdentity

/-- Construct the old generic root-budget record from the exact concrete
budget identity and the uniform theorem above.  No root inequality remains as
an input. -/
def toCanonicalBellmanRootBudgetInputs
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {certificate :
      CanonicalExactFiberBoundaryCertificate matched selection}
    (identity : CanonicalConcreteRootBudgetIdentity certificate) :
    CanonicalBellmanRootBudgetInputs certificate where
  budgetConstant := canonicalRootBudgetConstant selection
  budgetConstant_nonneg := canonicalRootBudgetConstant_nonneg selection
  budget_le := by
    intro key
    change (certificate.constructors key).budget [] <=
      canonicalRootBudgetConstant selection *
        (1 + Real.log (sigma key.value : Real))
    rw [identity.root_budget_eq key]
    exact canonicalScanBudget_nil_le selection key

end CanonicalConcreteRootBudgetIdentity

end

end LeanProofs.E469.Main
