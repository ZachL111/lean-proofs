-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/DecoratedAssembly.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.DecorationTree
import LeanProofs.E469.Main.MainConditional
import LeanProofs.E469.Main.PowerfulSummation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global assembly of decorated endpoints

This module reindexes canonical non-PND primitive semiperfect endpoints by
their exact decorated root data. It combines each fixed-root prefix-tree
bound with an analytic majorant on the root parameters.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-! ## Nonnegative summation over exact fibers -/

/-- The mass in one exact fiber of an indexing map. -/
def fiberMass {α β : Type*} (key : α → β) (f : α → ℝ) (b : β) : ℝ :=
  ∑' x : {x // key x = b}, f x.1

/-- Reindex a nonnegative series over the exact fibers of `key`. The proof
uses `Equiv.sigmaFiberEquiv`, so no disjointness or exhaustiveness condition is
left implicit. -/
theorem summable_fiber_partition_of_nonneg
    {α β : Type*} (key : α → β) (f : α → ℝ) (majorant : β → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (hfiber : ∀ b, Summable fun x : {x // key x = b} => f x.1)
    (hmajorant : Summable majorant)
    (hbound : ∀ b, fiberMass key f b ≤ majorant b) :
    Summable f ∧ ∑' x, f x ≤ ∑' b, majorant b := by
  let e := Equiv.sigmaFiberEquiv key
  have hmass_nonneg : ∀ b, 0 ≤ fiberMass key f b := by
    intro b
    exact tsum_nonneg fun x => hf x.1
  have hmass : Summable (fiberMass key f) :=
    hmajorant.of_nonneg_of_le hmass_nonneg hbound
  have hsigma : Summable (fun z : Σ b, {x // key x = b} => f (e z)) := by
    rw [summable_sigma_of_nonneg (fun z => hf (e z))]
    constructor
    · intro b
      simpa [e] using hfiber b
    · change Summable (fiberMass key f)
      exact hmass
  have hsum : Summable f := by
    exact e.summable_iff.mp hsigma
  refine ⟨hsum, ?_⟩
  calc
    (∑' x, f x) = ∑' z : Σ b, {x // key x = b}, f (e z) :=
      (e.tsum_eq f).symm
    _ = ∑' b, fiberMass key f b := by
      rw [hsigma.tsum_sigma]
      rfl
    _ ≤ ∑' b, majorant b := hmass.tsum_le_tsum hbound hmajorant

/-- A nonnegative summable series dominates every injectively reindexed
subseries. -/
theorem tsum_comp_le_tsum_of_injective_of_nonneg
    {α β : Type*} (f : β → ℝ) (map : α → β)
    (hf : ∀ b, 0 ≤ f b) (hsum : Summable f)
    (hmap : Function.Injective map) :
    (∑' a, f (map a)) ≤ ∑' b, f b := by
  classical
  apply Real.tsum_le_of_sum_le (fun a => hf (map a))
  intro terms
  calc
    (∑ a ∈ terms, f (map a)) =
        ∑ b ∈ terms.image map, f b := by
          symm
          rw [Finset.sum_image]
          exact fun x _ y _ hxy => hmap hxy
    _ ≤ ∑' b, f b :=
      hsum.sum_le_tsum (terms.image map) (fun b _ => hf b)

/-! ## Canonical exact root keys -/

/-- Non-PND primitive semiperfect endpoints as a subtype. -/
def NonPNDPrimitiveEndpoint : Type :=
  {N : ℕ // PrimitiveSemiperfect N ∧ ¬PND N}

/-- A validated decorated root parameter. The proof fields ensure that every
key has a positive value and that its overlap factor is one of the finitely
many divisors of the radical of `w`. -/
structure DecoratedRootKey where
  w : ℕ
  a : ℕ
  c : ℕ
  w_pnd : PND w
  a_powerful : Powerful a
  a_pos : 0 < a
  c_squarefree : Squarefree c
  c_pos : 0 < c
  c_dvd_radical : c ∣ radical w

noncomputable instance : DecidableEq DecoratedRootKey := Classical.decEq _

namespace DecoratedRootKey

/-- The numerical decorated root represented by a key. -/
def value (key : DecoratedRootKey) : ℕ := key.w * key.a * key.c

/-- Every validated decorated root is positive. -/
theorem value_pos (key : DecoratedRootKey) : 0 < key.value :=
  Nat.mul_pos (Nat.mul_pos key.w_pnd.1.1 key.a_pos) key.c_pos

end DecoratedRootKey

/-- The exact validated key selected by the canonical decoration of an
endpoint. -/
def canonicalDecoratedRootKey
    (endpoint : NonPNDPrimitiveEndpoint) : DecoratedRootKey := by
  let data := canonicalDecoration endpoint.1
  have hvpos : 0 < data.v :=
    canonicalDecoration_v_pos endpoint.2.1 endpoint.2.2
  have hproduct : 0 < data.w * data.a * data.c := by
    simpa [data, canonicalDecoration_v_eq] using hvpos
  have hapos : 0 < data.a :=
    Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hproduct)
  have hcpos : 0 < data.c := Nat.pos_of_mul_pos_left hproduct
  exact
    { w := data.w
      a := data.a
      c := data.c
      w_pnd := by
        simpa [data, canonicalDecoration] using
          canonicalPNDRoot_pnd endpoint.2.1 endpoint.2.2
      a_powerful := canonicalDecoration_a_powerful endpoint.1
      a_pos := hapos
      c_squarefree := Squarefree.squarefree_of_dvd
        (canonicalDecoration_c_dvd_b endpoint.1)
        (canonicalDecoration_b_squarefree endpoint.2.1 endpoint.2.2)
      c_pos := hcpos
      c_dvd_radical := canonicalDecoration_c_dvd_radical endpoint.1 }

/-- The numerical value of the canonical key is the canonical decorated
root. -/
theorem canonicalDecoratedRootKey_value
    (endpoint : NonPNDPrimitiveEndpoint) :
    (canonicalDecoratedRootKey endpoint).value =
      (canonicalDecoration endpoint.1).v := by
  rw [canonicalDecoration_v_eq]
  rfl

/-! ## A concrete summable root majorant -/

/-- The integer represented by an overlap choice. -/
def rootOverlapChoiceValue (choice : Finset ℕ) : ℕ :=
  overlapChoiceValue choice

/-- The analytic overlap weight attached to `w` and one overlap choice. The
first term carries the constant, `log w`, and `log a` contributions. The
second term carries the finite `log c` contribution. -/
def rootOverlapWeight (w : ℕ) (choice : Finset ℕ) : ℝ :=
  if choice ⊆ w.primeFactors then
    weightedPND w * ((rootOverlapChoiceValue choice : ℕ) : ℝ)⁻¹ +
      reciprocalPND w * Real.log (rootOverlapChoiceValue choice : ℝ) *
        ((rootOverlapChoiceValue choice : ℕ) : ℝ)⁻¹
  else 0

/-- Overlap weights are nonnegative. -/
theorem rootOverlapWeight_nonneg (w : ℕ) (choice : Finset ℕ) :
    0 ≤ rootOverlapWeight w choice := by
  by_cases hchoice : choice ⊆ w.primeFactors
  · rw [rootOverlapWeight, if_pos hchoice]
    have hlog : 0 ≤ Real.log (rootOverlapChoiceValue choice : ℝ) :=
      Real.log_natCast_nonneg _
    exact add_nonneg
      (mul_nonneg (weightedPND_nonneg w) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (mul_nonneg
        (mul_nonneg (reciprocalPND_nonneg w) hlog)
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
  · simp [rootOverlapWeight, hchoice]

/-- For fixed `w`, only the finite powerset of its prime factors contributes
to the overlap series. -/
theorem rootOverlapWeight_summable (w : ℕ) :
    Summable (rootOverlapWeight w) := by
  apply summable_of_hasFiniteSupport
  exact w.primeFactors.powerset.finite_toSet.subset (by
    intro choice hsupport
    by_contra hmem
    have hnsubset : ¬choice ⊆ w.primeFactors := by
      simpa [Finset.mem_powerset] using hmem
    exact hsupport (by simp [rootOverlapWeight, hnsubset]))

/-- The exact finite inner sum separates into the reciprocal overlap sum and
the logarithmic overlap sum. -/
theorem rootOverlapWeight_tsum_eq (w : ℕ) :
    (∑' choice : Finset ℕ, rootOverlapWeight w choice) =
      weightedPND w * overlapReciprocalSum w +
        reciprocalPND w * overlapLogSum w := by
  rw [tsum_eq_sum (s := w.primeFactors.powerset) (by
    intro choice hchoice
    have hnsubset : ¬choice ⊆ w.primeFactors := by
      simpa [Finset.mem_powerset] using hchoice
    simp [rootOverlapWeight, hnsubset])]
  calc
    (∑ choice ∈ w.primeFactors.powerset,
        rootOverlapWeight w choice) =
        ∑ choice ∈ w.primeFactors.powerset,
          (weightedPND w * ((overlapChoiceValue choice : ℕ) : ℝ)⁻¹ +
            reciprocalPND w * Real.log (overlapChoiceValue choice : ℝ) *
              ((overlapChoiceValue choice : ℕ) : ℝ)⁻¹) := by
          apply Finset.sum_congr rfl
          intro choice hchoice
          rw [rootOverlapWeight, if_pos (Finset.mem_powerset.mp hchoice)]
          rfl
    _ = weightedPND w * overlapReciprocalSum w +
          reciprocalPND w * overlapLogSum w := by
      simp only [overlapReciprocalSum, overlapLogSum,
        Finset.sum_add_distrib, Finset.mul_sum]
      ring_nf

/-- The logarithmic part already present in `weightedPND` dominates the
corresponding reciprocal PND logarithm. -/
theorem reciprocalPND_mul_log_le_weightedPND (w : ℕ) :
    reciprocalPND w * Real.log (w : ℝ) ≤ weightedPND w := by
  by_cases hw : PND w
  · have hwreal : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw.1.1
    simp only [reciprocalPND, weightedPND, if_pos hw, inv_eq_one_div]
    calc
      1 / (w : ℝ) * Real.log (w : ℝ) =
          Real.log (w : ℝ) / (w : ℝ) := by ring
      _ ≤ (1 + Real.log (w : ℝ)) / (w : ℝ) :=
        (div_le_div_iff_of_pos_right hwreal).2 (by linarith)
  · simp [reciprocalPND, weightedPND, hw]

/-- The two finite overlap estimates give a uniform factor-six bound for the
whole overlap weight at a PND root. -/
theorem rootOverlapWeight_tsum_le_six_weighted (w : ℕ)
    (hreciprocal : PND w → overlapReciprocalSum w ≤ 3) :
    (∑' choice : Finset ℕ, rootOverlapWeight w choice) ≤
      6 * weightedPND w := by
  by_cases hw : PND w
  · have hlog := overlapLogSum_le_three_log w hw.1.1 (hreciprocal hw)
    rw [rootOverlapWeight_tsum_eq]
    calc
      weightedPND w * overlapReciprocalSum w +
          reciprocalPND w * overlapLogSum w ≤
        weightedPND w * 3 +
          reciprocalPND w * (3 * Real.log (w : ℝ)) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hreciprocal hw)
                (weightedPND_nonneg w))
              (mul_le_mul_of_nonneg_left hlog (reciprocalPND_nonneg w))
      _ = 3 * weightedPND w +
          3 * (reciprocalPND w * Real.log (w : ℝ)) := by ring
      _ ≤ 3 * weightedPND w + 3 * weightedPND w := by
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (reciprocalPND_mul_log_le_weightedPND w)
            (show (0 : ℝ) ≤ 3 by norm_num))
      _ = 6 * weightedPND w := by ring
  · have hzero : rootOverlapWeight w = 0 := by
      funext choice
      simp [rootOverlapWeight, reciprocalPND, weightedPND, hw]
    simp [hzero, weightedPND, hw]

/-- An ambient parameter space containing every validated root key. The
overlap weight has finite support in the third coordinate once `w` is fixed. -/
def DecoratedRootAmbient : Type :=
  Σ _w : ℕ, ℕ × Finset ℕ

/-- The ambient analytic weight. -/
def decoratedRootAmbientWeight (parameter : DecoratedRootAmbient) : ℝ :=
  powerfulLogMoment 1 parameter.2.1 *
    rootOverlapWeight parameter.1 parameter.2.2

/-- Ambient root weights are nonnegative. -/
theorem decoratedRootAmbientWeight_nonneg
    (parameter : DecoratedRootAmbient) :
    0 ≤ decoratedRootAmbientWeight parameter :=
  mul_nonneg (powerfulLogMoment_nonneg 1 parameter.2.1)
    (rootOverlapWeight_nonneg parameter.1 parameter.2.2)

/-- Weighted PND summability and the finite overlap bound make the full
ambient root majorant summable. The powerful logarithmic moment is discharged
by `PowerfulSummation.lean`. -/
theorem decoratedRootAmbientWeight_summable
    (hweighted : Summable weightedPND)
    (hreciprocal : ∀ w, PND w → overlapReciprocalSum w ≤ 3) :
    Summable decoratedRootAmbientWeight := by
  have hpowerful : Summable (powerfulLogMoment 1) :=
    powerfulLogMoment_one_summable
  have hfiber : ∀ w, Summable fun parameter : ℕ × Finset ℕ =>
      decoratedRootAmbientWeight ⟨w, parameter⟩ := by
    intro w
    have hoverlap : Summable (rootOverlapWeight w) :=
      rootOverlapWeight_summable w
    change Summable fun parameter : ℕ × Finset ℕ =>
      powerfulLogMoment 1 parameter.1 * rootOverlapWeight w parameter.2
    exact hpowerful.mul_of_nonneg hoverlap
      (powerfulLogMoment_nonneg 1) (rootOverlapWeight_nonneg w)
  have htotalPowerful : 0 ≤ ∑' a, powerfulLogMoment 1 a :=
    tsum_nonneg (powerfulLogMoment_nonneg 1)
  let outerMajorant : ℕ → ℝ := fun w =>
    (∑' a, powerfulLogMoment 1 a) * (6 * weightedPND w)
  have houterMajorant : Summable outerMajorant := by
    have hscaled := hweighted.mul_left
      ((∑' a, powerfulLogMoment 1 a) * 6)
    exact hscaled.congr fun w => by
      simp only [outerMajorant]
      ring
  have houterMass : Summable fun w =>
      ∑' parameter : ℕ × Finset ℕ,
        decoratedRootAmbientWeight ⟨w, parameter⟩ := by
    apply houterMajorant.of_nonneg_of_le
    · intro w
      exact tsum_nonneg fun parameter =>
        decoratedRootAmbientWeight_nonneg ⟨w, parameter⟩
    · intro w
      have hoverlap : Summable (rootOverlapWeight w) :=
        rootOverlapWeight_summable w
      have hproduct := hfiber w
      calc
        (∑' parameter : ℕ × Finset ℕ,
            decoratedRootAmbientWeight ⟨w, parameter⟩) =
            (∑' a, powerfulLogMoment 1 a) *
              ∑' choice : Finset ℕ,
                rootOverlapWeight w choice := by
                  exact (hpowerful.tsum_mul_tsum hoverlap hproduct).symm
        _ ≤ (∑' a, powerfulLogMoment 1 a) *
              (6 * weightedPND w) :=
            mul_le_mul_of_nonneg_left
              (rootOverlapWeight_tsum_le_six_weighted w
                (hreciprocal w)) htotalPowerful
        _ = outerMajorant w := rfl
  change Summable (fun parameter : Σ _w, ℕ × Finset ℕ =>
    decoratedRootAmbientWeight parameter)
  exact (summable_sigma_of_nonneg decoratedRootAmbientWeight_nonneg).2
    ⟨hfiber, houterMass⟩

/-! ## Embedding validated keys into the analytic parameter space -/

/-- The prime-factor set of `c` is an allowed overlap choice for a validated
key. -/
theorem DecoratedRootKey.c_primeFactors_subset (key : DecoratedRootKey) :
    key.c.primeFactors ⊆ key.w.primeFactors := by
  exact Nat.primeFactors_mono
    (key.c_dvd_radical.trans (radical_dvd key.w)) key.w_pnd.1.1.ne'

/-- A validated root key as an ambient triple. -/
def rootKeyEncoding (key : DecoratedRootKey) : DecoratedRootAmbient :=
  ⟨key.w, key.a, key.c.primeFactors⟩

/-- Numeric coordinates recovered from an ambient parameter. -/
def ambientRootCoordinates (parameter : DecoratedRootAmbient) :
    ℕ × ℕ × ℕ :=
  (parameter.1, parameter.2.1, overlapChoiceValue parameter.2.2)

/-- A squarefree overlap factor is recovered from its prime-factor choice. -/
theorem DecoratedRootKey.overlapChoiceValue_primeFactors
    (key : DecoratedRootKey) :
    overlapChoiceValue key.c.primeFactors = key.c := by
  simpa [overlapChoiceValue] using
    Nat.prod_primeFactors_of_squarefree key.c_squarefree

/-- The ambient encoding retains all three numeric key coordinates. -/
theorem ambientRootCoordinates_rootKeyEncoding (key : DecoratedRootKey) :
    ambientRootCoordinates (rootKeyEncoding key) = (key.w, key.a, key.c) := by
  simp only [ambientRootCoordinates, rootKeyEncoding]
  rw [key.overlapChoiceValue_primeFactors]

/-- Validated root keys embed injectively into the ambient parameter space. -/
theorem rootKeyEncoding_injective : Function.Injective rootKeyEncoding := by
  intro x y hxy
  have hcoordinates := congrArg ambientRootCoordinates hxy
  rw [ambientRootCoordinates_rootKeyEncoding x,
    ambientRootCoordinates_rootKeyEncoding y] at hcoordinates
  have hw : x.w = y.w := congrArg Prod.fst hcoordinates
  have ha : x.a = y.a := congrArg (fun coordinates => coordinates.2.1) hcoordinates
  have hc : x.c = y.c := congrArg (fun coordinates => coordinates.2.2) hcoordinates
  cases x with
  | mk xw xa xc xwpnd xapowerful xapos xcsquarefree xcpos xcdvd =>
      cases y with
      | mk yw ya yc ywpnd yapowerful yapos ycsquarefree ycpos ycdvd =>
          simp only at hw ha hc
          subst yw
          subst ya
          subst yc
          rfl

/-- The concrete analytic majorant on validated keys. -/
def decoratedRootAnalyticWeight (key : DecoratedRootKey) : ℝ :=
  decoratedRootAmbientWeight (rootKeyEncoding key)

/-- Expanded formula for the validated-key analytic weight. -/
theorem decoratedRootAnalyticWeight_eq (key : DecoratedRootKey) :
    decoratedRootAnalyticWeight key =
      powerfulLogMoment 1 key.a *
        (weightedPND key.w * (key.c : ℝ)⁻¹ +
          reciprocalPND key.w * Real.log (key.c : ℝ) * (key.c : ℝ)⁻¹) := by
  rw [decoratedRootAnalyticWeight, decoratedRootAmbientWeight,
    rootKeyEncoding, rootOverlapWeight,
    if_pos key.c_primeFactors_subset, rootOverlapChoiceValue,
    key.overlapChoiceValue_primeFactors]

/-- Validated-key analytic weights are nonnegative. -/
theorem decoratedRootAnalyticWeight_nonneg (key : DecoratedRootKey) :
    0 ≤ decoratedRootAnalyticWeight key :=
  decoratedRootAmbientWeight_nonneg (rootKeyEncoding key)

/-- The concrete analytic majorant is summable on exact validated keys. -/
theorem decoratedRootAnalyticWeight_summable
    (hweighted : Summable weightedPND)
    (hreciprocal : ∀ w, PND w → overlapReciprocalSum w ≤ 3) :
    Summable decoratedRootAnalyticWeight := by
  have hambient := decoratedRootAmbientWeight_summable hweighted hreciprocal
  exact (hambient.comp_injective rootKeyEncoding_injective).congr fun _ => rfl

/-! ## Exact fibers and fixed-root tree estimates -/

/-- The exact fiber of canonical endpoints assigned to one validated key. -/
def CanonicalRootFiber (key : DecoratedRootKey) : Type :=
  {endpoint : NonPNDPrimitiveEndpoint //
    canonicalDecoratedRootKey endpoint = key}

noncomputable instance (key : DecoratedRootKey) :
    DecidableEq (CanonicalRootFiber key) := Classical.decEq _

namespace CanonicalRootFiber

/-- An exact key fiber embeds into the larger family of all canonical
terminals with the same numerical decorated root. -/
def toTerminal {key : DecoratedRootKey} (fiber : CanonicalRootFiber key) :
    CanonicalDecorationTerminal key.value where
  N := fiber.1.1
  primitive := fiber.1.2.1
  nonPND := fiber.1.2.2
  root_eq := by
    calc
      (canonicalDecoration fiber.1.1).v =
          (canonicalDecoratedRootKey fiber.1).value :=
        (canonicalDecoratedRootKey_value fiber.1).symm
      _ = key.value := congrArg DecoratedRootKey.value fiber.2

/-- The exact-fiber terminal embedding is injective. -/
theorem toTerminal_injective (key : DecoratedRootKey) :
    Function.Injective (@toTerminal key) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg CanonicalDecorationTerminal.N hxy

/-- The prime word attached to an endpoint in one exact root-key fiber. -/
def word {key : DecoratedRootKey} (fiber : CanonicalRootFiber key) : List Nat :=
  fiber.toTerminal.word

/-- Exact-fiber prime words determine their endpoints. -/
theorem word_injective (key : DecoratedRootKey) :
    Function.Injective (@word key) := by
  intro x y hword
  apply toTerminal_injective key
  exact CanonicalDecorationTerminal.word_injective key.value hword

/-- Exact-fiber prime words are prefix-free. -/
theorem word_prefixFree {key : DecoratedRootKey}
    (x y : CanonicalRootFiber key) (hprefix : x.word <+: y.word) :
    x.word = y.word :=
  CanonicalDecorationTerminal.word_prefixFree key.value_pos
    x.toTerminal y.toTerminal hprefix

/-- The product of an exact-fiber word is its squarefree decoration. -/
@[simp]
theorem word_prod {key : DecoratedRootKey} (fiber : CanonicalRootFiber key) :
    fiber.word.prod = fiber.toTerminal.decoration :=
  fiber.toTerminal.word_prod

end CanonicalRootFiber

/-- The reciprocal carried by a non-PND primitive endpoint. -/
def nonPNDEndpointReciprocal (endpoint : NonPNDPrimitiveEndpoint) : ℝ :=
  (endpoint.1 : ℝ)⁻¹

/-- Endpoint reciprocals are nonnegative. -/
theorem nonPNDEndpointReciprocal_nonneg
    (endpoint : NonPNDPrimitiveEndpoint) :
    0 ≤ nonPNDEndpointReciprocal endpoint :=
  inv_nonneg.mpr (Nat.cast_nonneg endpoint.1)

/-- The local data needed to run the fixed-root prefix tree. No summability
statement is included in this package. -/
structure DecoratedTreeChargePackage where
  terminalCharge : DecoratedRootKey → List ℕ → ℝ
  budget : DecoratedRootKey → List ℕ → ℝ
  terminalLowerBound : DecoratedRootKey → ℝ
  terminalLowerBound_pos : ∀ key, 0 < terminalLowerBound key
  admissible : ∀ key
      (terminals : Finset (CanonicalRootFiber key)),
    PrefixTree.Admissible reciprocalPrimeEdgeWeight (terminalCharge key)
      (budget key) []
      (PrefixTree.prefixTrie
        (terminals.image CanonicalRootFiber.word))
  terminalCharge_lower : ∀ key
      (terminal : CanonicalRootFiber key), terminal.word ≠ [] →
    terminalLowerBound key ≤ terminalCharge key terminal.word

namespace DecoratedTreeChargePackage

/-- The explicit root cost produced by the fixed-root tree, including the
direct charge for the exceptional empty decoration word. -/
def rootCost (tree : DecoratedTreeChargePackage)
    (key : DecoratedRootKey) : ℝ :=
  (key.value : ℝ)⁻¹ *
    (1 + tree.budget key [] / tree.terminalLowerBound key)

/-- Admissibility of the empty terminal family forces every root budget to be
nonnegative. -/
theorem rootBudget_nonneg (tree : DecoratedTreeChargePackage)
    (key : DecoratedRootKey) : 0 ≤ tree.budget key [] := by
  have hadmissible := tree.admissible key ∅
  change PrefixTree.LocalChildBound reciprocalPrimeEdgeWeight
    (tree.budget key) [] ∅ ∧ _ at hadmissible
  simpa [PrefixTree.LocalChildBound] using hadmissible.1

/-- The exact `(w,a,c)` fiber has a prefix-closure model with no larger
fixed-`v` terminal family in the certificate interface. The empty decoration
word is unique when it occurs and is charged directly by `1 / key.value`;
only nonempty words use the uniform candidate-terminal potential. -/
theorem exactFiber_bound (tree : DecoratedTreeChargePackage)
    (key : DecoratedRootKey) :
    Summable (fun fiber : CanonicalRootFiber key =>
      nonPNDEndpointReciprocal fiber.1) ∧
      (∑' fiber : CanonicalRootFiber key,
        nonPNDEndpointReciprocal fiber.1) ≤ tree.rootCost key := by
  have hbudgetRatio :
      0 ≤ tree.budget key [] / tree.terminalLowerBound key :=
    div_nonneg (tree.rootBudget_nonneg key)
      (tree.terminalLowerBound_pos key).le
  by_cases hexists : ∃ terminal : CanonicalRootFiber key, terminal.word = []
  · rcases hexists with ⟨emptyTerminal, hempty⟩
    have hallEq : ∀ terminal : CanonicalRootFiber key,
        terminal = emptyTerminal := by
      intro terminal
      apply CanonicalRootFiber.word_injective key
      have hprefix : emptyTerminal.word <+: terminal.word := by
        simp [hempty]
      have hword := CanonicalRootFiber.word_prefixFree
        emptyTerminal terminal hprefix
      rw [hempty] at hword
      rw [hword.symm, hempty]
    have hsummable : Summable (fun fiber : CanonicalRootFiber key =>
        nonPNDEndpointReciprocal fiber.1) := by
      apply summable_of_hasFiniteSupport
      exact (Set.finite_singleton emptyTerminal).subset (by
        intro terminal _
        simp [hallEq terminal])
    refine ⟨hsummable, ?_⟩
    calc
      (∑' fiber : CanonicalRootFiber key,
          nonPNDEndpointReciprocal fiber.1) =
          nonPNDEndpointReciprocal emptyTerminal.1 := by
        apply tsum_eq_single emptyTerminal
        intro terminal hne
        exact (hne (hallEq terminal)).elim
      _ = (key.value : Real)⁻¹ := by
        have hdecoration : emptyTerminal.toTerminal.decoration = 1 := by
          calc
            emptyTerminal.toTerminal.decoration = emptyTerminal.word.prod :=
              (CanonicalRootFiber.word_prod emptyTerminal).symm
            _ = 1 := by simp [hempty]
        have hendpoint : emptyTerminal.1.1 = key.value := by
          calc
            emptyTerminal.1.1 =
                key.value * emptyTerminal.toTerminal.decoration :=
              emptyTerminal.toTerminal.root_mul_decoration.symm
            _ = key.value := by simp [hdecoration]
        simp only [nonPNDEndpointReciprocal]
        rw [hendpoint]
      _ ≤ (key.value : Real)⁻¹ *
          (1 + tree.budget key [] / tree.terminalLowerBound key) := by
        have hvalueInv : 0 ≤ (key.value : Real)⁻¹ :=
          inv_nonneg.mpr (Nat.cast_nonneg key.value)
        calc
          (key.value : Real)⁻¹ = (key.value : Real)⁻¹ * 1 := by ring
          _ ≤ (key.value : Real)⁻¹ *
              (1 + tree.budget key [] / tree.terminalLowerBound key) :=
            mul_le_mul_of_nonneg_left (by linarith) hvalueInv
      _ = tree.rootCost key := rfl
  · let model : PrefixClosureModel (CanonicalRootFiber key) Nat :=
      { word := CanonicalRootFiber.word
        word_injective := CanonicalRootFiber.word_injective key
        word_prefixFree := CanonicalRootFiber.word_prefixFree
        edgeWeight := reciprocalPrimeEdgeWeight
        terminalCharge := tree.terminalCharge key
        budget := tree.budget key
        edgeWeight_nonneg := fun _ p =>
          inv_nonneg.mpr (Nat.cast_nonneg p)
        admissible := tree.admissible key }
    obtain ⟨hdecorationSummable, hdecorationBound⟩ :=
      reciprocalPrimeProduct_summable_of_prefixClosure model rfl
        (tree.terminalLowerBound key) (tree.terminalLowerBound_pos key)
        (fun terminal => tree.terminalCharge_lower key terminal (by
          intro hword
          exact hexists ⟨terminal, hword⟩))
    have hscaled : Summable (fun fiber : CanonicalRootFiber key =>
        (key.value : Real)⁻¹ *
          (((fiber.word.prod : Nat) : Real)⁻¹)) :=
      hdecorationSummable.mul_left (key.value : Real)⁻¹
    refine ⟨hscaled.congr (fun fiber => ?_), ?_⟩
    · simpa [nonPNDEndpointReciprocal, CanonicalRootFiber.word,
        CanonicalRootFiber.toTerminal] using
        fiber.toTerminal.endpoint_reciprocal.symm
    calc
      (∑' fiber : CanonicalRootFiber key,
          nonPNDEndpointReciprocal fiber.1) =
          ∑' fiber : CanonicalRootFiber key,
            (key.value : Real)⁻¹ *
              (((fiber.word.prod : Nat) : Real)⁻¹) := by
        apply tsum_congr
        intro fiber
        simpa [nonPNDEndpointReciprocal, CanonicalRootFiber.word,
          CanonicalRootFiber.toTerminal] using
          fiber.toTerminal.endpoint_reciprocal
      _ = (key.value : Real)⁻¹ *
            ∑' fiber : CanonicalRootFiber key,
              (((fiber.word.prod : Nat) : Real)⁻¹) := tsum_mul_left
      _ ≤ (key.value : Real)⁻¹ *
            (tree.budget key [] / tree.terminalLowerBound key) :=
        mul_le_mul_of_nonneg_left hdecorationBound
          (inv_nonneg.mpr (Nat.cast_nonneg key.value))
      _ ≤ (key.value : Real)⁻¹ *
            (1 + tree.budget key [] / tree.terminalLowerBound key) := by
        exact mul_le_mul_of_nonneg_left (by linarith)
          (inv_nonneg.mpr (Nat.cast_nonneg key.value))
      _ = tree.rootCost key := rfl

end DecoratedTreeChargePackage

/-! ## Global root majorants and the decorated contribution -/

/-- A summable root majorant together with a pointwise comparison from the
explicit local tree cost. This is strictly weaker than assuming summability
of the decorated endpoint sequence. -/
structure DecoratedRootMajorantPackage
    (tree : DecoratedTreeChargePackage) where
  majorant : DecoratedRootKey → ℝ
  summable : Summable majorant
  rootCost_le : ∀ key, tree.rootCost key ≤ majorant key

namespace DecoratedRootMajorantPackage

/-- Build a root-majorant package from the concrete arithmetic root weight. -/
def ofAnalytic (tree : DecoratedTreeChargePackage) (C : ℝ)
    (hweighted : Summable weightedPND)
    (hreciprocal : ∀ w, PND w → overlapReciprocalSum w ≤ 3)
    (hrootCost : ∀ key,
      tree.rootCost key ≤ C * decoratedRootAnalyticWeight key) :
    DecoratedRootMajorantPackage tree where
  majorant := fun key => C * decoratedRootAnalyticWeight key
  summable :=
    (decoratedRootAnalyticWeight_summable hweighted hreciprocal).mul_left C
  rootCost_le := hrootCost

end DecoratedRootMajorantPackage

/-- Exact fiber reindexing plus the local tree and root majorant prove
summability on the subtype of non-PND primitive semiperfect endpoints. -/
theorem nonPNDEndpointReciprocal_summable
    (tree : DecoratedTreeChargePackage)
    (roots : DecoratedRootMajorantPackage tree) :
    Summable nonPNDEndpointReciprocal := by
  have hpartition := summable_fiber_partition_of_nonneg
    canonicalDecoratedRootKey nonPNDEndpointReciprocal roots.majorant
    nonPNDEndpointReciprocal_nonneg
    (fun key => (tree.exactFiber_bound key).1)
    roots.summable
    (fun key => by
      change (∑' fiber : CanonicalRootFiber key,
        nonPNDEndpointReciprocal fiber.1) ≤ roots.majorant key
      exact (tree.exactFiber_bound key).2.trans (roots.rootCost_le key))
  exact hpartition.1

/-- The natural-number set underlying `NonPNDPrimitiveEndpoint`. -/
def nonPNDPrimitiveSet : Set ℕ :=
  {N | PrimitiveSemiperfect N ∧ ¬PND N}

/-- Subtype summability is exactly summability of the decorated indicator
sequence used by the conditional main theorem. -/
theorem decoratedPrimitiveReciprocal_summable_of_endpoints
    (hendpoints : Summable nonPNDEndpointReciprocal) :
    Summable decoratedPrimitiveReciprocal := by
  have hindicator : Summable
      (nonPNDPrimitiveSet.indicator fun N : ℕ => (N : ℝ)⁻¹) := by
    rw [← summable_subtype_iff_indicator]
    change Summable (fun endpoint : {N : ℕ //
      PrimitiveSemiperfect N ∧ ¬PND N} => (endpoint.1 : ℝ)⁻¹)
    change Summable (fun endpoint : NonPNDPrimitiveEndpoint =>
      (endpoint.1 : ℝ)⁻¹)
    exact hendpoints
  apply hindicator.congr
  intro N
  by_cases hN : PrimitiveSemiperfect N ∧ ¬PND N
  · simp [nonPNDPrimitiveSet, decoratedPrimitiveReciprocal, hN]
  · simp [nonPNDPrimitiveSet, decoratedPrimitiveReciprocal, hN]

/-- Assemble the local fixed-root proof and a summable root majorant into the
decorated contribution required by `main_of_contribution_packages`. -/
def DecoratedContributionPackage.ofTreeAndMajorant
    (tree : DecoratedTreeChargePackage)
    (roots : DecoratedRootMajorantPackage tree) :
    DecoratedContributionPackage where
  summable := decoratedPrimitiveReciprocal_summable_of_endpoints
    (nonPNDEndpointReciprocal_summable tree roots)

/-- Concrete final bridge: weighted PND summability, the finite overlap
estimate, and one per-root comparison discharge the decorated contribution. -/
def DecoratedContributionPackage.ofTreeAndAnalytic
    (tree : DecoratedTreeChargePackage) (C : ℝ)
    (hweighted : Summable weightedPND)
    (hreciprocal : ∀ w, PND w → overlapReciprocalSum w ≤ 3)
    (hrootCost : ∀ key,
      tree.rootCost key ≤ C * decoratedRootAnalyticWeight key) :
    DecoratedContributionPackage :=
  DecoratedContributionPackage.ofTreeAndMajorant tree
    (DecoratedRootMajorantPackage.ofAnalytic tree C hweighted
      hreciprocal hrootCost)

/-- The assembled conditional main theorem with the remaining arithmetic and
local tree inputs exposed explicitly. The same weighted PND series discharges
the direct PND family and the decorated-root summation. -/
theorem main_of_tree_and_analytic
    (tree : DecoratedTreeChargePackage) (C : ℝ)
    (hweighted : Summable weightedPND)
    (hreciprocal : ∀ w, PND w → overlapReciprocalSum w ≤ 3)
    (hrootCost : ∀ key,
      tree.rootCost key ≤ C * decoratedRootAnalyticWeight key) :
    Summable (fun N : {N : ℕ // PrimitiveSemiperfect N} =>
      (N.1 : ℝ)⁻¹) :=
  main_of_contribution_packages
    (PNDContributionPackage.ofWeightedPND hweighted)
    (DecoratedContributionPackage.ofTreeAndAnalytic tree C hweighted
      hreciprocal hrootCost)

end

end LeanProofs.E469.Main
