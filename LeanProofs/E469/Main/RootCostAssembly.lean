-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/RootCostAssembly.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.DecoratedAssembly
import LeanProofs.E469.Main.RootChargeSummation
import LeanProofs.E469.Main.PNDBlocks

/-!
# Exact decorated-root cost assembly

This module replaces the generic decorated-root majorant comparison by the
exact manuscript charge `rawRootCharge w a c`. It expands the finite overlap
sum, embeds validated root keys into that series, and converts a uniform local
tree budget estimate into the final decorated contribution.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-! ## Expanding the finite overlap sum -/

/-- The root-charge summand extended by zero away from the finite powerset of
the prime factors of `w`. -/
def expandedRootCharge (parameter : (ℕ × ℕ) × Finset ℕ) : ℝ :=
  if parameter.2 ∈ parameter.1.1.primeFactors.powerset then
    rootChargeChoice parameter.1.1 parameter.1.2 parameter.2
  else 0

/-- Expanded root charges are nonnegative. -/
theorem expandedRootCharge_nonneg (parameter : (ℕ × ℕ) × Finset ℕ) :
    0 ≤ expandedRootCharge parameter := by
  simp only [expandedRootCharge]
  split
  · exact rootChargeChoice_nonneg _ _ _
  · norm_num

/-- For fixed outer parameters, the expanded series has finite support. -/
theorem expandedRootCharge_fiber_summable (parameter : ℕ × ℕ) :
    Summable fun choice : Finset ℕ =>
      expandedRootCharge (parameter, choice) := by
  apply summable_of_hasFiniteSupport
  exact parameter.1.primeFactors.powerset.finite_toSet.subset (by
    intro choice hsupport
    by_contra hchoice
    have hnsubset : ¬choice ⊆ parameter.1.primeFactors := by
      intro hsubset
      exact hchoice (Finset.mem_powerset.mpr hsubset)
    exact hsupport (by simp [expandedRootCharge, hnsubset]))

/-- The expanded fiber `tsum` is exactly the finite root charge. -/
theorem expandedRootCharge_fiber_tsum_eq (parameter : ℕ × ℕ) :
    (∑' choice : Finset ℕ, expandedRootCharge (parameter, choice)) =
      rootCharge parameter := by
  rw [tsum_eq_sum (s := parameter.1.primeFactors.powerset) (by
    intro choice hchoice
    simp [expandedRootCharge, hchoice])]
  rw [rootCharge, rootChargeInner]
  apply Finset.sum_congr rfl
  intro choice hchoice
  rw [expandedRootCharge, if_pos hchoice]

/-- Summability of the outer root charge implies summability of its finite
overlap expansion. -/
theorem expandedRootCharge_summable (hweighted : Summable weightedPND) :
    Summable expandedRootCharge := by
  rw [summable_prod_of_nonneg expandedRootCharge_nonneg]
  refine ⟨expandedRootCharge_fiber_summable, ?_⟩
  simpa only [expandedRootCharge_fiber_tsum_eq] using
    rootCharge_summable hweighted

/-! ## Validated keys as an injective subseries -/

/-- A validated exact root key in the expanded finite-choice parameter
space. -/
def rawRootKeyEncoding (key : DecoratedRootKey) :
    (ℕ × ℕ) × Finset ℕ :=
  ((key.w, key.a), key.c.primeFactors)

/-- The validated-key encoding is injective. -/
theorem rawRootKeyEncoding_injective : Function.Injective rawRootKeyEncoding := by
  intro x y hxy
  have hw : x.w = y.w := congrArg (fun parameter => parameter.1.1) hxy
  have ha : x.a = y.a := congrArg (fun parameter => parameter.1.2) hxy
  have hprimeFactors : x.c.primeFactors = y.c.primeFactors :=
    congrArg Prod.snd hxy
  have hc : x.c = y.c := by
    calc
      x.c = overlapChoiceValue x.c.primeFactors :=
        x.overlapChoiceValue_primeFactors.symm
      _ = overlapChoiceValue y.c.primeFactors :=
        congrArg overlapChoiceValue hprimeFactors
      _ = y.c := y.overlapChoiceValue_primeFactors
  cases x with
  | mk xw xa xc xwpnd xapowerful xapos xcsquarefree xcpos xcdvd =>
      cases y with
      | mk yw ya yc ywpnd yapowerful yapos ycsquarefree ycpos ycdvd =>
          simp only at hw ha hc
          subst yw
          subst ya
          subst yc
          rfl

/-- On a validated key, the expanded summand is exactly the manuscript root
charge at `(w,a,c)`. -/
theorem expandedRootCharge_rawRootKeyEncoding (key : DecoratedRootKey) :
    expandedRootCharge (rawRootKeyEncoding key) =
      rawRootCharge key.w key.a key.c := by
  -- port: the original `simp only [expandedRootCharge, rawRootKeyEncoding]` now leaves the `Decidable`
  -- instance of the `if` unsimplified, so the following `rw [if_pos _]` failed; state the unfolded goal by `show`.
  show (if key.c.primeFactors ∈ key.w.primeFactors.powerset then
      rootChargeChoice key.w key.a key.c.primeFactors else 0) = _
  rw [if_pos (Finset.mem_powerset.mpr key.c_primeFactors_subset)]
  simp only [rootChargeChoice, if_pos key.w_pnd,
    if_pos key.a_powerful, if_pos key.a_pos.ne']
  rw [key.overlapChoiceValue_primeFactors]

/-- The exact raw root charge is summable on validated canonical keys. -/
theorem validatedRawRootCharge_summable
    (hweighted : Summable weightedPND) :
    Summable fun key : DecoratedRootKey =>
      rawRootCharge key.w key.a key.c := by
  have hexpanded := expandedRootCharge_summable hweighted
  have hsubseries :=
    hexpanded.comp_injective rawRootKeyEncoding_injective
  exact hsubseries.congr expandedRootCharge_rawRootKeyEncoding

/-! ## From manuscript root budgets to exact raw charges -/

/-- The exact root charge written using the numerical value of a validated
key. -/
theorem rawRootCharge_eq_keyValue_div (key : DecoratedRootKey) :
    rawRootCharge key.w key.a key.c =
      (1 + Real.log (sigma key.value : ℝ)) / (key.value : ℝ) := by
  simpa [DecoratedRootKey.value] using
    rawRootCharge_eq_div key.w key.a key.c

/-- The narrow local root-budget hypotheses used in the manuscript. The tree
package already contains the finite-trie `Admissible` proofs and terminal
charge inequalities. -/
structure DecoratedRootBudgetPackage
    (tree : DecoratedTreeChargePackage) where
  budgetConstant : ℝ
  lowerConstant : ℝ
  budgetConstant_nonneg : 0 ≤ budgetConstant
  lowerConstant_pos : 0 < lowerConstant
  budget_le : ∀ key,
    tree.budget key [] ≤
      budgetConstant * (1 + Real.log (sigma key.value : ℝ))
  lower_le : ∀ key,
    lowerConstant ≤ tree.terminalLowerBound key

namespace DecoratedRootBudgetPackage

/-- The explicit constant multiplying the exact raw root charge. -/
def rootChargeConstant {tree : DecoratedTreeChargePackage}
    (budget : DecoratedRootBudgetPackage tree) : ℝ :=
  1 + budget.budgetConstant / budget.lowerConstant

/-- The explicit root-charge constant is nonnegative. -/
theorem rootChargeConstant_nonneg
    {tree : DecoratedTreeChargePackage}
    (budget : DecoratedRootBudgetPackage tree) :
    0 ≤ budget.rootChargeConstant :=
  add_nonneg zero_le_one
    (div_nonneg budget.budgetConstant_nonneg budget.lowerConstant_pos.le)

/-- The manuscript budget and uniform terminal lower bound put the local tree
cost below an explicit multiple of the exact raw root charge. The leading one
in the constant pays for the direct empty-decoration charge. -/
theorem rootCost_le_rawRootCharge
    {tree : DecoratedTreeChargePackage}
    (budget : DecoratedRootBudgetPackage tree)
    (key : DecoratedRootKey) :
    tree.rootCost key ≤ budget.rootChargeConstant *
      rawRootCharge key.w key.a key.c := by
  let numerator : ℝ := 1 + Real.log (sigma key.value : ℝ)
  have hnum : 0 ≤ numerator := by
    have hlog : 0 ≤ Real.log (sigma key.value : ℝ) :=
      Real.log_natCast_nonneg _
    simp only [numerator]
    linarith
  have hnumOne : 1 ≤ numerator := by
    have hlog : 0 ≤ Real.log (sigma key.value : ℝ) :=
      Real.log_natCast_nonneg _
    simp only [numerator]
    linarith
  have hscaled : 0 ≤ budget.budgetConstant * numerator :=
    mul_nonneg budget.budgetConstant_nonneg hnum
  have hlowerPos : 0 < tree.terminalLowerBound key :=
    tree.terminalLowerBound_pos key
  have hvaluePos : (0 : ℝ) < key.value := by
    exact_mod_cast key.value_pos
  calc
    tree.rootCost key =
        (1 + tree.budget key [] / tree.terminalLowerBound key) /
          (key.value : ℝ) := by
      simp only [DecoratedTreeChargePackage.rootCost, div_eq_mul_inv]
      ring
    _ ≤ (1 + budget.budgetConstant * numerator /
          tree.terminalLowerBound key) / (key.value : ℝ) := by
      apply div_le_div_of_nonneg_right _ hvaluePos.le
      have hquotient :
          tree.budget key [] / tree.terminalLowerBound key ≤
            budget.budgetConstant * numerator /
              tree.terminalLowerBound key :=
        div_le_div_of_nonneg_right (by
          simpa only [numerator] using budget.budget_le key) hlowerPos.le
      linarith
    _ ≤ (1 + budget.budgetConstant * numerator / budget.lowerConstant) /
          (key.value : ℝ) := by
      apply div_le_div_of_nonneg_right _ hvaluePos.le
      have hquotient :
          budget.budgetConstant * numerator /
              tree.terminalLowerBound key ≤
            budget.budgetConstant * numerator / budget.lowerConstant :=
        div_le_div_of_nonneg_left hscaled budget.lowerConstant_pos
          (budget.lower_le key)
      linarith
    _ ≤ ((1 + budget.budgetConstant / budget.lowerConstant) * numerator) /
          (key.value : ℝ) := by
      apply div_le_div_of_nonneg_right _ hvaluePos.le
      have hratio : 0 ≤ budget.budgetConstant / budget.lowerConstant :=
        div_nonneg budget.budgetConstant_nonneg budget.lowerConstant_pos.le
      have hproduct :
          0 ≤ (budget.budgetConstant / budget.lowerConstant) *
            (numerator - 1) :=
        mul_nonneg hratio (sub_nonneg.mpr hnumOne)
      calc
        1 + budget.budgetConstant * numerator / budget.lowerConstant =
            1 + (budget.budgetConstant / budget.lowerConstant) * numerator := by
          ring
        _ ≤ (1 + budget.budgetConstant / budget.lowerConstant) * numerator := by
          nlinarith
    _ = budget.rootChargeConstant *
          rawRootCharge key.w key.a key.c := by
      rw [rawRootCharge_eq_keyValue_div]
      simp only [rootChargeConstant, numerator]
      ring

/-- The exact raw-charge series supplies the root majorant required by the
global decorated assembly. -/
def toRootMajorant
    {tree : DecoratedTreeChargePackage}
    (budget : DecoratedRootBudgetPackage tree)
    (hweighted : Summable weightedPND) :
    DecoratedRootMajorantPackage tree where
  majorant := fun key => budget.rootChargeConstant *
    rawRootCharge key.w key.a key.c
  summable := (validatedRawRootCharge_summable hweighted).mul_left
    budget.rootChargeConstant
  rootCost_le := budget.rootCost_le_rawRootCharge

end DecoratedRootBudgetPackage

/-! ## Final contribution and counting boundary -/

/-- A weighted PND estimate and the manuscript-shaped root budget discharge
the decorated contribution. -/
def DecoratedContributionPackage.ofRootBudget
    (tree : DecoratedTreeChargePackage)
    (budget : DecoratedRootBudgetPackage tree)
    (hweighted : Summable weightedPND) :
    DecoratedContributionPackage :=
  DecoratedContributionPackage.ofTreeAndMajorant tree
    (budget.toRootMajorant hweighted)

/-- Final theorem boundary using the cited PND counting package and the local
tree root-budget certificate. -/
theorem main_of_counting_and_root_budget
    (counting : PNDCountingPackage)
    (tree : DecoratedTreeChargePackage)
    (budget : DecoratedRootBudgetPackage tree) :
    Summable (fun N : {N : ℕ // PrimitiveSemiperfect N} =>
      (N.1 : ℝ)⁻¹) := by
  have hweighted : Summable weightedPND :=
    weightedPND_summable_of_counting counting
  exact main_of_counting_estimate counting
    (DecoratedContributionPackage.ofRootBudget tree budget hweighted)

end

end LeanProofs.E469.Main
