-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/BootstrapRealization.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.BoundaryConstructors
import LeanProofs.E469.Main.CanonicalGlobalBoundary

/-!
# Concrete bootstrap tail realization

This module constructs the summable large-forced coefficient package used in
the finite bootstrap.  The construction is uniform over every low state with
`1 <= tau <= T`.  It also packages the exact remaining finite data into a
constructor for `BootstrapBoundaryWitness`.

No summability assertion or large-prime pointwise estimate remains in the
finite-data interface.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ## A uniform geometric coefficient package -/

/-- Constant coefficient in the uniform low-state forced-tail majorant. -/
def bootstrapTailConstantTerm
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (p : Nat) : Real :=
  2 * selection.A * Real.exp (2 * selection.a) *
    forcedPrimeTailTerm selection.a (selection.T : Real) 0 p

/-- Logarithmic coefficient in the same majorant.  Replacing
`log (2p)` by the smaller fixed denominator `log 2` gives a slightly larger
but still summable coefficient and makes the bound uniform in the parent
frontier. -/
def bootstrapTailLogCoeffTerm
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (p : Nat) : Real :=
  bootstrapTailConstantTerm selection p / Real.log 2

theorem bootstrapTailConstantTerm_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (p : Nat) :
    0 <= bootstrapTailConstantTerm selection p := by
  unfold bootstrapTailConstantTerm
  have hcoefficient :
      0 <= 2 * selection.A * Real.exp (2 * selection.a) := by
    exact mul_nonneg (mul_nonneg (by norm_num) selection.A_nonneg)
      (Real.exp_nonneg _)
  apply mul_nonneg hcoefficient
  unfold forcedPrimeTailTerm
  split_ifs <;> positivity

theorem bootstrapTailLogCoeffTerm_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (p : Nat) :
    0 <= bootstrapTailLogCoeffTerm selection p := by
  exact div_nonneg (bootstrapTailConstantTerm_nonneg selection p)
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le

theorem bootstrapTailConstantTerm_summable
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) :
    Summable (bootstrapTailConstantTerm selection) := by
  have hTPos : (0 : Real) < selection.T := by
    exact_mod_cast (show 0 < selection.T by
      exact (by omega : 0 < 2).trans_le selection.T_two_le)
  have htail :
      Summable (forcedPrimeTailTerm selection.a (selection.T : Real) 0) :=
    forcedPrimeTailTerm_summable selection.a_pos hTPos
  change Summable fun p =>
    2 * selection.A * Real.exp (2 * selection.a) *
      forcedPrimeTailTerm selection.a (selection.T : Real) 0 p
  exact htail.mul_left (2 * selection.A * Real.exp (2 * selection.a))

theorem bootstrapTailLogCoeffTerm_summable
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) :
    Summable (bootstrapTailLogCoeffTerm selection) := by
  change Summable fun p => bootstrapTailConstantTerm selection p / Real.log 2
  simpa only [div_eq_mul_inv] using
    (bootstrapTailConstantTerm_summable selection).mul_right (Real.log 2)⁻¹

/-- The explicit coefficient package for every low-frontier row. -/
def bootstrapHighPrimeTailPackage
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) :
    HighPrimeTailCoefficientPackage where
  constantTerm := bootstrapTailConstantTerm selection
  logCoeffTerm := bootstrapTailLogCoeffTerm selection
  constantTerm_nonneg := bootstrapTailConstantTerm_nonneg selection
  logCoeffTerm_nonneg := bootstrapTailLogCoeffTerm_nonneg selection
  constantTerm_summable := bootstrapTailConstantTerm_summable selection
  logCoeffTerm_summable := bootstrapTailLogCoeffTerm_summable selection

/-! ## Pointwise large-forced comparison -/

/-- A forced child of a low state is bounded by the explicit uniform
coefficient terms.  The proof uses the existing child `Z` estimate at the
fixed frontier one and the inequality `tau <= T`. -/
theorem forcedChildPotential_div_le_bootstrapTailMajorant
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {sigmaValue p : Nat} {tauValue : Real}
    (hsigma : 1 <= sigmaValue) (hp : p.Prime)
    (htau : 1 <= tauValue) (htauT : tauValue <= (selection.T : Real)) :
    forcedChildPotential selection.A selection.a sigmaValue tauValue p /
        (p : Real) <=
      (bootstrapHighPrimeTailPackage selection).termMajorant
        (Real.log (sigmaValue : Real)) p := by
  have hsigmaReal : (1 : Real) <= sigmaValue := by exact_mod_cast hsigma
  have hpOne : (1 : Real) <= p := by exact_mod_cast hp.one_lt.le
  have hpNonneg : (0 : Real) <= p := zero_le_one.trans hpOne
  have htauPos : 0 < tauValue := zero_lt_one.trans_le htau
  have hratio : (p : Real) / (selection.T : Real) <= p / tauValue :=
    div_le_div_of_nonneg_left hpNonneg htauPos htauT
  have hexponent :
      -selection.a * (p : Real) / tauValue <=
        -selection.a * (p : Real) / (selection.T : Real) := by
    calc
      -selection.a * (p : Real) / tauValue =
          (-selection.a) * ((p : Real) / tauValue) := by ring
      _ <= (-selection.a) * ((p : Real) / (selection.T : Real)) :=
        mul_le_mul_of_nonpos_left hratio (by linarith [selection.a_pos])
      _ = -selection.a * (p : Real) / (selection.T : Real) := by ring
  have hexp : Real.exp (-selection.a * (p : Real) / tauValue) <=
      Real.exp (-selection.a * (p : Real) / (selection.T : Real)) :=
    Real.exp_le_exp.mpr hexponent
  have hpotential := forcedChildPotential_le_tailTerm
    selection.A_nonneg selection.a_pos hsigmaReal htau
    (show (1 : Real) <= 1 by norm_num) hpOne
  have hz : 0 <= forcedZ (sigmaValue : Real) 1 :=
    forcedZ_nonneg_of_one_le hsigmaReal (by norm_num)
  have hcoefficient :
      0 <= 2 * selection.A * Real.exp (2 * selection.a) *
        forcedZ (sigmaValue : Real) 1 := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) selection.A_nonneg)
        (Real.exp_nonneg _)) hz
  have hconstant :
      bootstrapTailConstantTerm selection p =
        2 * selection.A * Real.exp (2 * selection.a) *
          Real.exp (-selection.a * (p : Real) / (selection.T : Real)) /
            (p : Real) := by
    simp only [bootstrapTailConstantTerm, forcedPrimeTailTerm]
    rw [if_pos]
    · ring
    · exact ⟨hp, by positivity⟩
  have hlogTwo : Real.log (2 : Real) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  calc
    forcedChildPotential selection.A selection.a sigmaValue tauValue p /
        (p : Real) <=
      (2 * selection.A * Real.exp (2 * selection.a) *
          forcedZ (sigmaValue : Real) 1 *
            Real.exp (-selection.a * (p : Real) / tauValue)) /
        (p : Real) :=
      div_le_div_of_nonneg_right hpotential hpNonneg
    _ <=
      (2 * selection.A * Real.exp (2 * selection.a) *
          forcedZ (sigmaValue : Real) 1 *
            Real.exp (-selection.a * (p : Real) /
              (selection.T : Real))) /
        (p : Real) := by
      apply div_le_div_of_nonneg_right _ hpNonneg
      exact mul_le_mul_of_nonneg_left hexp hcoefficient
    _ = bootstrapTailConstantTerm selection p +
        bootstrapTailLogCoeffTerm selection p *
          Real.log (sigmaValue : Real) := by
      simp only [bootstrapTailLogCoeffTerm, forcedZ]
      rw [hconstant]
      field_simp [hlogTwo, ne_of_gt (by exact_mod_cast hp.pos : (0 : Real) < p)]
    _ = (bootstrapHighPrimeTailPackage selection).termMajorant
        (Real.log (sigmaValue : Real)) p := rfl

/-! ## The finite exceptional range -/

/-- All terminal, low, and immediate-return cases lie in this finite prime
range.  The complement can be assigned to the uniform forced tail. -/
def bootstrapFinitePrimeSet (T : Nat) : Finset Nat :=
  Nat.primesBelow (2 * T + 1)

/-- A conservative finite list of low frontiers.  It contains the sentinel
one and every prime frontier below `T`; composite entries are harmless and
make the backward index arithmetic direct. -/
def bootstrapFrontierFinset (T : Nat) : Finset Nat :=
  (Finset.range T).filter fun frontier => 1 <= frontier

@[simp]
theorem mem_bootstrapFrontierFinset {T frontier : Nat} :
    frontier ∈ bootstrapFrontierFinset T <->
      1 <= frontier ∧ frontier < T := by
  simp [bootstrapFrontierFinset, and_comm]

/-- Zero-based position of a strictly larger frontier in the tail beginning
immediately after `frontier`. -/
def bootstrapLaterIndex (frontier p : Nat) : Nat :=
  p - frontier - 1

theorem bootstrapLaterIndex_lt
    {frontier p T : Nat} (hfp : frontier < p) (hpT : p < T) :
    bootstrapLaterIndex frontier p < T - frontier - 1 := by
  unfold bootstrapLaterIndex
  omega

/-- Finite prime alternatives at one low frontier. -/
def bootstrapFiniteChildren (T frontier : Nat) : Finset Nat :=
  (bootstrapFinitePrimeSet T).filter (frontier < ·)

@[simp]
theorem mem_bootstrapFinitePrimeSet {T p : Nat} :
    p ∈ bootstrapFinitePrimeSet T <-> p.Prime ∧ p < 2 * T + 1 := by
  unfold bootstrapFinitePrimeSet
  constructor
  · intro hp
    have hdata := Nat.mem_primesBelow.mp hp
    exact ⟨hdata.2, hdata.1⟩
  · rintro ⟨hprime, hbound⟩
    exact Nat.mem_primesBelow.mpr ⟨hbound, hprime⟩

/-- The forced recurrence exit range is finite uniformly for `tau <= T`. -/
theorem mem_bootstrapFinitePrimeSet_of_forced_exit
    {T p : Nat} {tauValue : Real}
    (hT : tauValue <= (T : Real)) (hp : p.Prime)
    (htau : 0 < tauValue) (hexit : rhoNext tauValue (p : Real) < 1) :
    p ∈ bootstrapFinitePrimeSet T := by
  rw [mem_bootstrapFinitePrimeSet]
  refine ⟨hp, ?_⟩
  have hpRange := exit_range htau (show (0 : Real) <= p by positivity) hexit
  have hpReal : (p : Real) < 2 * (T : Real) + 1 := by linarith
  exact_mod_cast hpReal

/-- A candidate-range prime at a low state also lies in the finite bootstrap
range. -/
theorem mem_bootstrapFinitePrimeSet_of_candidate
    {T p : Nat} {tauValue : Real}
    (htauT : tauValue < (T : Real)) (hp : p.Prime)
    (hcandidate : (p : Real) <= tauValue) :
    p ∈ bootstrapFinitePrimeSet T := by
  rw [mem_bootstrapFinitePrimeSet]
  refine ⟨hp, ?_⟩
  have hpTReal : (p : Real) < T := hcandidate.trans_lt htauT
  have hpT : p < T := by exact_mod_cast hpTReal
  omega

/-! ## Exact finite candidate coefficients -/

/-- Reciprocal-edge candidate cost written as an affine function of the
parent value `log sigma`. -/
def bootstrapCandidateEdgeAffine (K : Real) (p : Nat) : AffineCost where
  constant := finitePrimeC p / (p : Real) *
    (Real.log ((p + 1 : Nat) : Real) + finitePrimeR K p)
  logCoeff := finitePrimeC p / (p : Real)

/-- The affine expression is exactly the reciprocal-weighted candidate child
potential. -/
theorem bootstrapCandidateEdgeAffine_eval
    {K : Real} {sigmaValue p : Nat}
    (hsigma : 1 <= sigmaValue) :
    (bootstrapCandidateEdgeAffine K p).eval
        (Real.log (sigmaValue : Real)) =
      finiteCandidateTerminalPotential K sigmaValue p / (p : Real) := by
  have hsigmaPos : (0 : Real) < sigmaValue := by exact_mod_cast hsigma
  have hpSuccPos : (0 : Real) < (p + 1 : Nat) := by positivity
  have hlog :
      Real.log ((sigmaValue * (p + 1) : Nat) : Real) =
        Real.log (sigmaValue : Real) +
          Real.log ((p + 1 : Nat) : Real) := by
    simp only [Nat.cast_mul]
    rw [Real.log_mul hsigmaPos.ne' hpSuccPos.ne']
  unfold bootstrapCandidateEdgeAffine AffineCost.eval
  unfold finiteCandidateTerminalPotential finiteCandidateFrontier
  unfold CandidateFrontier.potential
  rw [hlog]
  ring

/-! ## Uniform ambient rows and fallback coefficients -/

/-- The uniform finite envelope at a frontier.  For a prime below `T` it
adds both the candidate edge cost and the later-low fallback cost.  For a
prime at least `T` only the finite candidate edge cost is needed; the forced
possibility is already included in the full geometric tail. -/
def uniformBootstrapAlternative
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (frontier p : Nat) :
    LowFrontierChildAlternative :=
  let candidateCost := bootstrapCandidateEdgeAffine selection.K p
  if p < selection.T then
    .laterLow (bootstrapLaterIndex frontier p) ((p : Real)⁻¹)
      (Real.log ((p + 1 : Nat) : Real)) candidateCost
  else
    .largeCandidate candidateCost

/-- One trie-independent ambient row at a low frontier. -/
def uniformBootstrapRow
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (frontier : Nat) :
    ConcreteBootstrapRow where
  children := bootstrapFiniteChildren selection.T frontier
  classify := uniformBootstrapAlternative selection frontier
  highTail := bootstrapHighPrimeTailPackage selection

/-- Increasing frontier list beginning at `frontier` and stopping before
`T`. -/
def bootstrapFrontiersFrom (T frontier : Nat) : List Nat :=
  List.range' frontier (T - frontier)

theorem bootstrapFrontiersFrom_eq_cons
    {T frontier : Nat} (hfrontier : frontier < T) :
    bootstrapFrontiersFrom T frontier =
      frontier :: bootstrapFrontiersFrom T (frontier + 1) := by
  unfold bootstrapFrontiersFrom
  have hsub : T - frontier = T - (frontier + 1) + 1 := by omega
  rw [hsub, List.range'_succ]

/-- Uniform ambient rows beginning at one frontier. -/
def uniformBootstrapRowsFrom
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (frontier : Nat) :
    List ConcreteBootstrapRow :=
  (bootstrapFrontiersFrom selection.T frontier).map
    (uniformBootstrapRow selection)

theorem uniformBootstrapRowsFrom_eq_cons
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) {frontier : Nat}
    (hfrontier : frontier < selection.T) :
    uniformBootstrapRowsFrom selection frontier =
      uniformBootstrapRow selection frontier ::
        uniformBootstrapRowsFrom selection (frontier + 1) := by
  unfold uniformBootstrapRowsFrom
  rw [bootstrapFrontiersFrom_eq_cons hfrontier]
  rfl

/-- Coefficient selected by the uniform backward table at one frontier. -/
def uniformBootstrapCoefficient
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (frontier : Nat) : Real :=
  (concreteBootstrapCoefficients
    (uniformBootstrapRowsFrom selection frontier)).headD 0

/-- A prefix which is exactly a canonical terminal word. -/
def CanonicalTerminalPrefix (key : DecoratedRootKey)
    (stem : List Nat) : Prop :=
  ∃ terminal : CanonicalRootFiber key, terminal.word = stem

/-- A terminal prefix cannot simultaneously be a proper canonical prefix. -/
theorem not_canonicalProperPrefix_of_terminalPrefix
    {key : DecoratedRootKey} {stem : List Nat}
    (terminal : CanonicalTerminalPrefix key stem) :
    ¬CanonicalProperPrefix key stem := by
  intro active
  obtain ⟨endpoint, hendpoint⟩ := terminal
  have hprefix : endpoint.word <+: active.witness.terminal.word := by
    rw [hendpoint]
    exact active.witness.isPrefix
  have heq := CanonicalRootFiber.word_prefixFree endpoint
    active.witness.terminal hprefix
  apply active.witness.isProper
  exact hendpoint.symm.trans heq

/-- Trie-independent fallback.  Active low prefixes receive the uniform
backward coefficient, terminal prefixes receive their exact candidate
potential, and all other inactive prefixes receive zero. -/
def canonicalBootstrapFallback
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (key : DecoratedRootKey) (stem : List Nat) : Real :=
  if _active : CanonicalProperPrefix key stem then
    uniformBootstrapCoefficient selection (canonicalNodeFrontier stem) *
      (1 + Real.log (sigma (canonicalNodeCurrent key stem) : Real))
  else if CanonicalTerminalPrefix key stem then
    canonicalCandidateBudget selection key stem
  else
    0

theorem canonicalBootstrapFallback_of_active
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} {stem : List Nat}
    (active : CanonicalProperPrefix key stem) :
    canonicalBootstrapFallback selection key stem =
      uniformBootstrapCoefficient selection (canonicalNodeFrontier stem) *
        (1 + Real.log (sigma (canonicalNodeCurrent key stem) : Real)) := by
  simp [canonicalBootstrapFallback, active]

theorem canonicalBootstrapFallback_of_terminal
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey} {stem : List Nat}
    (terminal : CanonicalTerminalPrefix key stem) :
    canonicalBootstrapFallback selection key stem =
      canonicalCandidateBudget selection key stem := by
  simp [canonicalBootstrapFallback,
    not_canonicalProperPrefix_of_terminalPrefix terminal, terminal]

/-- Multiplying the exact candidate child budget by its reciprocal edge
weight gives the candidate affine expression. -/
theorem reciprocalPrimeEdgeWeight_mul_candidatePotential
    {K : Real} {sigmaValue p : Nat}
    (hsigma : 1 <= sigmaValue) (stem : List Nat) :
    reciprocalPrimeEdgeWeight stem p *
        finiteCandidateTerminalPotential K sigmaValue p =
      (bootstrapCandidateEdgeAffine K p).eval
        (Real.log (sigmaValue : Real)) := by
  rw [bootstrapCandidateEdgeAffine_eval hsigma]
  simp only [reciprocalPrimeEdgeWeight, inv_mul_eq_div]

/-- The later-low alternative is exactly the reciprocal-weighted fallback
budget after the divisor-sum update `sigma' = sigma * (p + 1)`. -/
theorem laterLow_finiteAffineCost_eval
    (later : List Real) (laterIndex sigmaValue p : Nat)
    (hsigma : 1 <= sigmaValue) :
    ((LowFrontierChildAlternative.laterLow laterIndex ((p : Real)⁻¹)
      (Real.log ((p + 1 : Nat) : Real))
      { constant := 0, logCoeff := 0 }).finiteAffineCost later).eval
        (Real.log (sigmaValue : Real)) =
      (p : Real)⁻¹ *
        (later.getD laterIndex 0 *
          (1 + Real.log ((sigmaValue * (p + 1) : Nat) : Real))) := by
  have hsigmaPos : (0 : Real) < sigmaValue := by exact_mod_cast hsigma
  have hpSuccPos : (0 : Real) < (p + 1 : Nat) := by positivity
  have hlog :
      Real.log ((sigmaValue * (p + 1) : Nat) : Real) =
        Real.log (sigmaValue : Real) +
          Real.log ((p + 1 : Nat) : Real) := by
    simp only [Nat.cast_mul]
    rw [Real.log_mul hsigmaPos.ne' hpSuccPos.ne']
  simp only [LowFrontierChildAlternative.finiteAffineCost, AffineCost.eval]
  rw [hlog]
  ring

/-! ## Actual canonical low nodes -/

/-- A represented nonterminal canonical node in the genuine two-coordinate
bootstrap range. -/
structure CanonicalBootstrapNode
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey}
    (terminals : Finset (CanonicalRootFiber key))
    (stem : List Nat) (words : Finset (List Nat)) where
  representation :
    CanonicalRootFiber.TailRepresentation terminals stem words
  wordsNonempty : words.Nonempty
  nilNotMem : [] ∉ words
  frontier_lt :
    (representation.state wordsNonempty nilNotMem).frontier < selection.T
  realTau_lt :
    ((tau (representation.state wordsNonempty nilNotMem).current : Rat) : Real) <
      (selection.T : Real)

namespace CanonicalBootstrapNode

variable {matched : MatchedPrimeEstimatePackage}
  {selection : ConstantSelection matched}
  {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

def active (node : CanonicalBootstrapNode selection terminals stem words) :
    CanonicalProperPrefix key stem :=
  node.representation.active node.wordsNonempty node.nilNotMem

def fiberExists
    (node : CanonicalBootstrapNode selection terminals stem words) :
    ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [] :=
  node.representation.fiberExists node.wordsNonempty node.nilNotMem

def state (node : CanonicalBootstrapNode selection terminals stem words) :
    ArithmeticTreeState
      (CanonicalRootFiber.keyArithmeticContext node.fiberExists) :=
  node.representation.state node.wordsNonempty node.nilNotMem

@[simp]
theorem state_word
    (node : CanonicalBootstrapNode selection terminals stem words) :
    node.state.word = stem := rfl

def realTau
    (node : CanonicalBootstrapNode selection terminals stem words) : Real :=
  ((tau node.state.current : Rat) : Real)

def children
    (_node : CanonicalBootstrapNode selection terminals stem words) :
    Finset Nat :=
  PrefixTree.wordHeads words

def childWords
    (_node : CanonicalBootstrapNode selection terminals stem words)
    (p : Nat) : Finset (List Nat) :=
  PrefixTree.wordTails words p

def childIsTerminal
    (node : CanonicalBootstrapNode selection terminals stem words)
    (p : Nat) : Prop :=
  [] ∈ node.childWords p

theorem childWords_nonempty
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    (node.childWords p).Nonempty := by
  obtain ⟨tail, htail⟩ := PrefixTree.mem_wordHeads_iff.mp hp
  exact ⟨tail, PrefixTree.mem_wordTails_iff.mpr htail⟩

theorem childTerminalPrefix
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hterminal : node.childIsTerminal p) :
    CanonicalTerminalPrefix key (stem ++ [p]) := by
  obtain ⟨terminal, _hmem, hword⟩ :=
    (node.representation.tails p).terminal_of_nil_mem hterminal
  exact ⟨terminal, hword⟩

def childActive
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hnonterminal : ¬node.childIsTerminal p) :
    CanonicalProperPrefix key (stem ++ [p]) :=
  (node.representation.tails p).active_of_nonempty_of_nil_not_mem
    (node.childWords_nonempty hp) hnonterminal

theorem eligibleChildPrime
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    node.state.EligibleChildPrime p := by
  obtain ⟨next, _hterminal⟩ :=
    node.representation.nextLabel_of_mem_wordHeads hp
  exact next.eligibleChildPrime node.fiberExists node.active

theorem one_le_sigma
    (node : CanonicalBootstrapNode selection terminals stem words) :
    1 <= sigma node.state.current := by
  have hsigma : 0 < sigma node.state.current := by
    simpa [sigma] using ArithmeticFunction.sigma_pos 1 node.state.current
      node.state.weird.1.1.ne'
  omega

theorem one_le_realTau
    (node : CanonicalBootstrapNode selection terminals stem words) :
    1 <= node.realTau := by
  have htau : (1 : Rat) <= tau node.state.current :=
    (show (1 : Rat) < 2 by norm_num).trans node.state.weird.tau_gt_two |>.le
  unfold realTau
  exact_mod_cast htau

theorem canonicalNodeFrontier_eq_state_frontier
    (node : CanonicalBootstrapNode selection terminals stem words) :
    canonicalNodeFrontier stem = node.state.frontier := rfl

theorem canonicalNodeCurrent_eq_state_current
    (node : CanonicalBootstrapNode selection terminals stem words) :
    canonicalNodeCurrent key stem = node.state.current := rfl

theorem canonicalNodeRealTau_eq_realTau
    (node : CanonicalBootstrapNode selection terminals stem words) :
    canonicalNodeRealTau key stem = node.realTau := rfl

theorem selectedMode_eq_bootstrap
    (node : CanonicalBootstrapNode selection terminals stem words) :
    canonicalSelectedMode selection key stem = .bootstrap := by
  apply CanonicalSelectedMode.eq_bootstrap_of_active_of_low_range selection
    node.active
  · rw [node.canonicalNodeFrontier_eq_state_frontier]
    exact node.frontier_lt
  · rw [node.canonicalNodeRealTau_eq_realTau]
    exact node.realTau_lt

/-- Exact divisor-sum update at every actual child head. -/
theorem sigma_canonicalChild
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    sigma (canonicalNodeCurrent key (stem ++ [p])) =
      sigma node.state.current * (p + 1) := by
  have hcurrent :
      canonicalNodeCurrent key (stem ++ [p]) = node.state.current * p := by
    unfold canonicalNodeCurrent
    rw [List.prod_append]
    simp only [List.prod_singleton]
    rw [← node.canonicalNodeCurrent_eq_state_current]
    unfold canonicalNodeCurrent
    ring
  rw [hcurrent]
  exact sigma_mul_prime (node.eligibleChildPrime hp).prime
    (node.eligibleChildPrime hp).coprime_current

/-- The numerical value at an actual child is the parent value times its
prime label. -/
theorem canonicalNodeCurrent_child
    (node : CanonicalBootstrapNode selection terminals stem words)
    (p : Nat) :
    canonicalNodeCurrent key (stem ++ [p]) = node.state.current * p := by
  unfold canonicalNodeCurrent
  rw [List.prod_append]
  simp only [List.prod_singleton]
  rw [← node.canonicalNodeCurrent_eq_state_current]
  unfold canonicalNodeCurrent
  ring

/-- Exact real threshold recurrence when an actual child prime lies in the
forced range of its parent. -/
theorem realTau_forcedChild
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p) :
    canonicalNodeRealTau key (stem ++ [p]) =
      forcedChildTau node.realTau (p : Real) := by
  have htau := tau_mul_prime_forced node.state.weird
    (node.eligibleChildPrime hp).prime
    (node.eligibleChildPrime hp).coprime_current hforced
  unfold canonicalNodeRealTau realTau forcedChildTau
  rw [node.canonicalNodeCurrent_child]
  exact_mod_cast htau

/-- A nonterminal actual child outside candidate mode must have started in
the forced range of its parent. -/
theorem forcedPrime_of_nonterminal_of_child_not_candidate
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hnonterminal : ¬node.childIsTerminal p)
    (hnotCandidate :
      ¬canonicalNodeInCandidateMode key (stem ++ [p])) :
    node.state.IsForcedPrime p := by
  rcases node.state.candidatePrime_or_forcedPrime p with
    hcandidate | hforced
  · have childActive := node.childActive hp hnonterminal
    have hchildWeird : Weird (node.state.current * p) := by
      rw [← node.canonicalNodeCurrent_child]
      exact childActive.state childActive.fiber_nonempty |>.weird
    have hmiss : node.state.CandidateMiss p :=
      (node.state.weird_mul_iff_candidateMiss
        (node.eligibleChildPrime hp)).mp hchildWeird
    have hchildCandidate := node.state.candidateMissChild_inCandidateMode
      (node.eligibleChildPrime hp) hcandidate hmiss
    exfalso
    apply hnotCandidate
    rw [childActive.canonicalNodeInCandidateMode_iff]
    have hstate :
        childActive.state childActive.fiber_nonempty =
          node.state.candidateMissChild p (node.eligibleChildPrime hp) hmiss := by
      apply CanonicalRootFiber.arithmeticTreeState_ext
      · change stem ++ [p] = node.state.word ++ [p]
        rw [node.state_word]
      · change canonicalNodeCurrent key (stem ++ [p]) =
          node.state.current * p
        exact node.canonicalNodeCurrent_child p
    rw [hstate]
    exact hchildCandidate
  · exact hforced

/-- A forced actual child which returns to candidate mode is a rho exit. -/
theorem rhoNext_lt_one_of_forced_of_child_candidate
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hforced : node.state.IsForcedPrime p)
    (hchildCandidate :
      canonicalNodeInCandidateMode key (stem ++ [p])) :
    rhoNext node.realTau (p : Real) < 1 := by
  have htauPos : 0 < node.realTau :=
    zero_lt_one.trans_le node.one_le_realTau
  have htauLt : node.realTau < (p : Real) := by
    unfold realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp hforced)
  have hchildTau :
      (p : Real) < canonicalNodeRealTau key (stem ++ [p]) := by
    unfold canonicalNodeInCandidateMode at hchildCandidate
    unfold canonicalNodeRealTau
    have hcast :
        ((canonicalNodeFrontier (stem ++ [p]) : Rat) : Real) <
          ((tau (canonicalNodeCurrent key (stem ++ [p])) : Rat) : Real) := by
      exact_mod_cast hchildCandidate
    simpa [canonicalNodeFrontier,
      artificialFrontier_append_singleton] using hcast
  rw [node.realTau_forcedChild hp hforced] at hchildTau
  have hchildTauPos :
      0 < forcedChildTau node.realTau (p : Real) :=
    (show (0 : Real) ≤ p by positivity).trans_lt hchildTau
  rw [← frontier_div_forcedChildTau htauPos htauLt]
  exact (div_lt_one hchildTauPos).2 hchildTau

/-- A terminal child label lies in the candidate range of its parent. -/
theorem terminalChild_isCandidatePrime
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hterminal : node.childIsTerminal p) :
    node.state.IsCandidatePrime p := by
  obtain ⟨terminal, hword⟩ := node.childTerminalPrefix hterminal
  have hnonempty : terminal.word ≠ [] := by
    rw [hword]
    simp
  let next : CanonicalNextLabelWitness key stem p := {
    terminal := terminal
    terminal_nonempty := hnonempty
    next_prefix := by rw [hword]
  }
  exact next.isCandidatePrime node.fiberExists node.active hword.symm

/-- Whether the child prefix remains in the same two-coordinate low range. -/
def childInBootstrapRange
    (_node : CanonicalBootstrapNode selection terminals stem words)
    (p : Nat) : Prop :=
  canonicalNodeInBootstrapRange selection key (stem ++ [p])

/-- A terminal child receives its exact candidate potential from the global
budget with the concrete fallback. -/
theorem selectedBudget_terminalChild
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hterminal : node.childIsTerminal p) :
    canonicalSelectedBudget selection (canonicalBootstrapFallback selection)
        key (stem ++ [p]) =
      finiteCandidateTerminalPotential selection.K
        (sigma node.state.current) p := by
  let terminalPrefix := node.childTerminalPrefix hterminal
  have hinactive : ¬CanonicalProperPrefix key (stem ++ [p]) :=
    not_canonicalProperPrefix_of_terminalPrefix terminalPrefix
  rw [CanonicalSelectedBudget.eq_fallback_of_not_active selection
    (canonicalBootstrapFallback selection) hinactive]
  rw [canonicalBootstrapFallback_of_terminal selection terminalPrefix]
  unfold canonicalCandidateBudget finiteCandidateTerminalPotential
  rw [node.sigma_canonicalChild hp]
  simp [canonicalNodeFrontier]

/-- A nonterminal child outside the low range and in candidate mode has
`realTau >= T`. -/
theorem threshold_le_candidateChild_realTau
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hnotLow : ¬node.childInBootstrapRange p)
    (hcandidate : canonicalNodeInCandidateMode key (stem ++ [p])) :
    (selection.T : Real) <= canonicalNodeRealTau key (stem ++ [p]) := by
  by_contra hthreshold
  have htau : canonicalNodeRealTau key (stem ++ [p]) < selection.T :=
    lt_of_not_ge hthreshold
  have hfrontierTau :
      (canonicalNodeFrontier (stem ++ [p]) : Real) <
        canonicalNodeRealTau key (stem ++ [p]) := by
    unfold canonicalNodeInCandidateMode at hcandidate
    unfold canonicalNodeRealTau
    exact_mod_cast hcandidate
  have hfrontierReal :
      (canonicalNodeFrontier (stem ++ [p]) : Real) < selection.T :=
    hfrontierTau.trans htau
  have hfrontier : canonicalNodeFrontier (stem ++ [p]) < selection.T := by
    exact_mod_cast hfrontierReal
  exact hnotLow ⟨hfrontier, htau⟩

/-- A high candidate child receives the exact candidate potential. -/
theorem selectedBudget_candidateChild
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hnonterminal : ¬node.childIsTerminal p)
    (hnotLow : ¬node.childInBootstrapRange p)
    (hcandidate : canonicalNodeInCandidateMode key (stem ++ [p])) :
    canonicalSelectedBudget selection (canonicalBootstrapFallback selection)
        key (stem ++ [p]) =
      finiteCandidateTerminalPotential selection.K
        (sigma node.state.current) p := by
  let active := node.childActive hp hnonterminal
  have hthreshold := node.threshold_le_candidateChild_realTau hnotLow hcandidate
  rw [CanonicalSelectedBudget.eq_candidate_of_active_of_tau_threshold_of_candidate
    selection (canonicalBootstrapFallback selection) active hthreshold
      hcandidate]
  unfold canonicalCandidateBudget finiteCandidateTerminalPotential
  rw [node.sigma_canonicalChild hp]
  simp [canonicalNodeFrontier]

/-- A later low child unfolds to the uniform coefficient at its new prime
frontier. -/
theorem selectedBudget_laterLowChild
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hnonterminal : ¬node.childIsTerminal p)
    (hlow : node.childInBootstrapRange p) :
    canonicalSelectedBudget selection (canonicalBootstrapFallback selection)
        key (stem ++ [p]) =
      uniformBootstrapCoefficient selection p *
        (1 + Real.log
          ((sigma node.state.current * (p + 1) : Nat) : Real)) := by
  let active := node.childActive hp hnonterminal
  rw [CanonicalSelectedBudget.eq_fallback_of_active_of_low_range selection
    (canonicalBootstrapFallback selection) active hlow.1 hlow.2]
  rw [canonicalBootstrapFallback_of_active selection active]
  simp only [canonicalNodeFrontier, artificialFrontier_append_singleton]
  rw [node.sigma_canonicalChild hp]

/-- The four canonical alternatives.  `laterIndex` specifies the position of
the larger child frontier in the fixed backward table. -/
def classifyChild
    (node : CanonicalBootstrapNode selection terminals stem words)
    (laterIndex : Nat -> Nat) (p : Nat) : LowFrontierChildAlternative :=
  let candidateCost := bootstrapCandidateEdgeAffine selection.K p
  if node.childIsTerminal p then
    .terminalHit candidateCost
  else if node.childInBootstrapRange p then
    .laterLow (laterIndex p) ((p : Real)⁻¹)
      (Real.log ((p + 1 : Nat) : Real))
      { constant := 0, logCoeff := 0 }
  else if canonicalNodeInCandidateMode key (stem ++ [p]) then
    .largeCandidate candidateCost
  else
    .largeForced

/-- Canonical table indexing for the child frontier `p`. -/
def indexedClassifyChild
    (node : CanonicalBootstrapNode selection terminals stem words)
    (p : Nat) : LowFrontierChildAlternative :=
  node.classifyChild (bootstrapLaterIndex node.state.frontier) p

/-- The canonical classification is exhaustive by construction and its
constructor tag is decidable for every actual child. -/
theorem classifyChild_kind_cases
    (node : CanonicalBootstrapNode selection terminals stem words)
    (laterIndex : Nat -> Nat) (p : Nat) :
    (node.classifyChild laterIndex p).kind = .terminalHit ∨
      (node.classifyChild laterIndex p).kind = .laterLow ∨
      (node.classifyChild laterIndex p).kind = .largeCandidate ∨
      (node.classifyChild laterIndex p).kind = .largeForced := by
  cases hclass : node.classifyChild laterIndex p <;>
    simp [LowFrontierChildAlternative.kind]

/-- A child tagged as large forced is nonterminal, outside the low range,
and outside candidate mode. -/
theorem largeForced_classification
    (node : CanonicalBootstrapNode selection terminals stem words)
    (laterIndex : Nat -> Nat) {p : Nat}
    (hkind : (node.classifyChild laterIndex p).kind = .largeForced) :
    ¬node.childIsTerminal p ∧ ¬node.childInBootstrapRange p ∧
      ¬canonicalNodeInCandidateMode key (stem ++ [p]) := by
  unfold classifyChild at hkind
  split at hkind
  · simp [LowFrontierChildAlternative.kind] at hkind
  · rename_i hterminal
    split at hkind
    · simp [LowFrontierChildAlternative.kind] at hkind
    · rename_i hlow
      split at hkind
      · simp [LowFrontierChildAlternative.kind] at hkind
      · rename_i hcandidate
        exact ⟨hterminal, hlow, hcandidate⟩

/-- Every actual child with nonzero finite bootstrap cost lies in the
uniform finite prime range. -/
theorem mem_bootstrapFinitePrimeSet_of_kind_ne_largeForced
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hkind :
      (node.indexedClassifyChild p).kind ≠
        LowFrontierChildKind.largeForced) :
    p ∈ bootstrapFinitePrimeSet selection.T := by
  have hpPrime := (node.eligibleChildPrime hp).prime
  by_cases hterminal : node.childIsTerminal p
  · have hpCandidate := node.terminalChild_isCandidatePrime hterminal
    have hpLeTauRat :=
      (node.state.isCandidatePrime_iff_le_tau p).mp hpCandidate
    have hpLeTau : (p : Real) ≤ node.realTau := by
      unfold realTau
      exact_mod_cast hpLeTauRat
    exact mem_bootstrapFinitePrimeSet_of_candidate node.realTau_lt hpPrime
      hpLeTau
  · by_cases hlow : node.childInBootstrapRange p
    · rw [mem_bootstrapFinitePrimeSet]
      refine ⟨hpPrime, ?_⟩
      have hpT : p < selection.T := by
        simpa [childInBootstrapRange, canonicalNodeInBootstrapRange,
          canonicalNodeFrontier, artificialFrontier_append_singleton] using
          hlow.1
      omega
    · by_cases hcandidate :
        canonicalNodeInCandidateMode key (stem ++ [p])
      · rcases node.state.candidatePrime_or_forcedPrime p with
          hpCandidate | hpForced
        · have hpLeTauRat :=
            (node.state.isCandidatePrime_iff_le_tau p).mp hpCandidate
          have hpLeTau : (p : Real) ≤ node.realTau := by
            unfold realTau
            exact_mod_cast hpLeTauRat
          exact mem_bootstrapFinitePrimeSet_of_candidate node.realTau_lt
            hpPrime hpLeTau
        · exact mem_bootstrapFinitePrimeSet_of_forced_exit
            node.realTau_lt.le hpPrime
            (zero_lt_one.trans_le node.one_le_realTau)
            (node.rhoNext_lt_one_of_forced_of_child_candidate hp hpForced
              hcandidate)
      · exfalso
        apply hkind
        simp [indexedClassifyChild, classifyChild, hterminal, hlow,
          hcandidate, LowFrontierChildAlternative.kind]

end CanonicalBootstrapNode

/-! ## Coefficientwise comparison with the uniform row -/

/-- Coordinatewise comparison of affine costs. -/
def AffineCostCoefficientLE (left right : AffineCost) : Prop :=
  left.constant ≤ right.constant ∧ left.logCoeff ≤ right.logCoeff

namespace AffineCostCoefficientLE

theorem refl (cost : AffineCost) : AffineCostCoefficientLE cost cost :=
  ⟨le_rfl, le_rfl⟩

theorem chooseBootstrapCoefficient_mono {left right : AffineCost}
    (h : AffineCostCoefficientLE left right) :
    chooseBootstrapCoefficient left ≤ chooseBootstrapCoefficient right := by
  unfold chooseBootstrapCoefficient
  exact max_le_max le_rfl (max_le_max h.1 h.2)

end AffineCostCoefficientLE

/-- Every coefficient produced by backward bootstrap recursion is
nonnegative, including a defaulted lookup. -/
theorem backwardBootstrap_getD_nonneg
    (rows : List BootstrapRow) (index : Nat) :
    0 ≤ (backwardBootstrap rows).getD index 0 := by
  induction rows generalizing index with
  | nil => simp [backwardBootstrap]
  | cons row rows ih =>
      cases index with
      | zero =>
          simp only [backwardBootstrap, List.getD_cons_zero]
          exact le_max_left 0 _
      | succ index =>
          simpa only [backwardBootstrap, List.getD_cons_succ] using ih index

/-- The candidate edge cost has nonnegative coefficients at every prime. -/
theorem bootstrapCandidateEdgeAffine_coeff_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) {p : Nat} (hp : p.Prime) :
    0 ≤ (bootstrapCandidateEdgeAffine selection.K p).constant ∧
      0 ≤ (bootstrapCandidateEdgeAffine selection.K p).logCoeff := by
  have hpotential :
      0 ≤ (finiteCandidateFrontier
        (Real.log ((p + 1 : Nat) : Real)) selection.K p).potential := by
    apply ArithmeticTreeState.FiniteCandidatePrimeScan.finiteCandidateFrontier_potential_nonneg
      matched.estimate
        matched.agreement
    · omega
    · exact hp.two_le
    · omega
    · exact selection.K_gt_H
  have hpNonneg : (0 : Real) ≤ p := by positivity
  constructor
  · have heq :
        (bootstrapCandidateEdgeAffine selection.K p).constant =
          (finiteCandidateFrontier
            (Real.log ((p + 1 : Nat) : Real)) selection.K p).potential /
              (p : Real) := by
      unfold bootstrapCandidateEdgeAffine finiteCandidateFrontier
        CandidateFrontier.potential
      ring
    rw [heq]
    exact div_nonneg hpotential hpNonneg
  · unfold bootstrapCandidateEdgeAffine
    exact div_nonneg (finitePrimeC_nonneg p) hpNonneg

/-- The finite affine part of a uniform alternative is coefficientwise
nonnegative for a prime label. -/
theorem uniformBootstrapAlternative_finiteAffineCost_nonneg
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (frontier : Nat)
    (rows : List BootstrapRow) {p : Nat} (hp : p.Prime) :
    0 ≤ ((uniformBootstrapAlternative selection frontier p).finiteAffineCost
        (backwardBootstrap rows)).constant ∧
      0 ≤ ((uniformBootstrapAlternative selection frontier p).finiteAffineCost
        (backwardBootstrap rows)).logCoeff := by
  have hcandidate := bootstrapCandidateEdgeAffine_coeff_nonneg selection hp
  by_cases hpT : p < selection.T
  · have hlater :
        0 ≤ (backwardBootstrap rows).getD
          (bootstrapLaterIndex frontier p) 0 :=
      backwardBootstrap_getD_nonneg rows _
    have hedge : 0 ≤ (p : Real)⁻¹ := inv_nonneg.mpr (by positivity)
    have hlog : 0 ≤ Real.log ((p + 1 : Nat) : Real) :=
      Real.log_natCast_nonneg (p + 1)
    simp only [uniformBootstrapAlternative, hpT, if_pos,
      LowFrontierChildAlternative.finiteAffineCost]
    constructor
    · exact add_nonneg hcandidate.1
        (mul_nonneg (mul_nonneg hedge hlater) (by linarith))
    · exact add_nonneg hcandidate.2 (mul_nonneg hedge hlater)
  · simp only [uniformBootstrapAlternative, hpT,
      LowFrontierChildAlternative.finiteAffineCost]
    exact hcandidate

/-! ## Reduction to finite row data -/

/-- The row obtained by combining a finite classification with the explicit
uniform high-prime package. -/
def realizedBootstrapRow
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (children : Finset Nat)
    (classify : Nat -> LowFrontierChildAlternative) : ConcreteBootstrapRow where
  children := children
  classify := classify
  highTail := bootstrapHighPrimeTailPackage selection

/-- The one remaining scalar comparison for a uniform fallback: the
coefficient of an actual classified row must be no larger than the ambient
row coefficient at the same frontier. -/
def ActualBootstrapCoefficientLeUniform
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words)
    (laterIndex : Nat -> Nat) (laterRows : List ConcreteBootstrapRow) : Prop :=
  chooseBootstrapCoefficient
      ((realizedBootstrapRow selection node.children
        (node.classifyChild laterIndex)).toBootstrapRow
          (backwardBootstrap (concreteBootstrapRows laterRows))) <=
    uniformBootstrapCoefficient selection node.state.frontier

/-- At each actual child, its classified finite affine contribution is no
larger than the corresponding contribution in the ambient row. -/
theorem indexedClassifyChild_finiteAffineCost_le_uniform
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children) :
    let later := backwardBootstrap (concreteBootstrapRows
      (uniformBootstrapRowsFrom selection (node.state.frontier + 1)))
    AffineCostCoefficientLE
      ((node.indexedClassifyChild p).finiteAffineCost later)
      ((uniformBootstrapAlternative selection node.state.frontier p).finiteAffineCost
        later) := by
  dsimp only
  unfold AffineCostCoefficientLE
  let later := backwardBootstrap (concreteBootstrapRows
    (uniformBootstrapRowsFrom selection (node.state.frontier + 1)))
  let candidateCost := bootstrapCandidateEdgeAffine selection.K p
  let a := later.getD (bootstrapLaterIndex node.state.frontier p) 0
  have hpPrime := (node.eligibleChildPrime hp).prime
  have hcandidate : 0 ≤ candidateCost.constant ∧
      0 ≤ candidateCost.logCoeff := by
    exact bootstrapCandidateEdgeAffine_coeff_nonneg selection hpPrime
  have ha : 0 ≤ a := by
    exact backwardBootstrap_getD_nonneg
      (concreteBootstrapRows
        (uniformBootstrapRowsFrom selection (node.state.frontier + 1))) _
  have hedge : 0 ≤ (p : Real)⁻¹ := inv_nonneg.mpr (by positivity)
  have hlog : 0 ≤ Real.log ((p + 1 : Nat) : Real) :=
    Real.log_natCast_nonneg (p + 1)
  have hstep : 0 ≤ (p : Real)⁻¹ * a *
      (1 + Real.log ((p + 1 : Nat) : Real)) :=
    mul_nonneg (mul_nonneg hedge ha) (by linarith)
  have hslope : 0 ≤ (p : Real)⁻¹ * a := mul_nonneg hedge ha
  by_cases hpT : p < selection.T
  · by_cases hterminal : node.childIsTerminal p
    · simp only [CanonicalBootstrapNode.indexedClassifyChild,
        CanonicalBootstrapNode.classifyChild, hterminal, if_pos,
        uniformBootstrapAlternative, hpT,
        LowFrontierChildAlternative.finiteAffineCost]
      change candidateCost.constant ≤ candidateCost.constant +
          (p : Real)⁻¹ * a *
            (1 + Real.log ((p + 1 : Nat) : Real)) ∧
        candidateCost.logCoeff ≤ candidateCost.logCoeff +
          (p : Real)⁻¹ * a
      exact ⟨le_add_of_nonneg_right hstep, le_add_of_nonneg_right hslope⟩
    · by_cases hlow : node.childInBootstrapRange p
      · simp only [CanonicalBootstrapNode.indexedClassifyChild,
          CanonicalBootstrapNode.classifyChild, hterminal, if_false, hlow,
          if_pos, uniformBootstrapAlternative, hpT,
          LowFrontierChildAlternative.finiteAffineCost, zero_add]
        change (p : Real)⁻¹ * a *
              (1 + Real.log ((p + 1 : Nat) : Real)) ≤
            candidateCost.constant + (p : Real)⁻¹ * a *
              (1 + Real.log ((p + 1 : Nat) : Real)) ∧
          (p : Real)⁻¹ * a ≤
            candidateCost.logCoeff + (p : Real)⁻¹ * a
        exact ⟨le_add_of_nonneg_left hcandidate.1,
          le_add_of_nonneg_left hcandidate.2⟩
      · by_cases hchildCandidate :
          canonicalNodeInCandidateMode key (stem ++ [p])
        · simp only [CanonicalBootstrapNode.indexedClassifyChild,
            CanonicalBootstrapNode.classifyChild, hterminal, hlow, if_false,
            hchildCandidate, if_pos, uniformBootstrapAlternative, hpT,
            LowFrontierChildAlternative.finiteAffineCost]
          change candidateCost.constant ≤ candidateCost.constant +
              (p : Real)⁻¹ * a *
                (1 + Real.log ((p + 1 : Nat) : Real)) ∧
            candidateCost.logCoeff ≤ candidateCost.logCoeff +
              (p : Real)⁻¹ * a
          exact ⟨le_add_of_nonneg_right hstep,
            le_add_of_nonneg_right hslope⟩
        · simp only [CanonicalBootstrapNode.indexedClassifyChild,
            CanonicalBootstrapNode.classifyChild, hterminal, hlow, if_false,
            hchildCandidate, uniformBootstrapAlternative, hpT, if_pos,
            LowFrontierChildAlternative.finiteAffineCost]
          change 0 ≤ candidateCost.constant +
              (p : Real)⁻¹ * a *
                (1 + Real.log ((p + 1 : Nat) : Real)) ∧
            0 ≤ candidateCost.logCoeff + (p : Real)⁻¹ * a
          exact ⟨add_nonneg hcandidate.1 hstep,
            add_nonneg hcandidate.2 hslope⟩
  · by_cases hterminal : node.childIsTerminal p
    · simp [CanonicalBootstrapNode.indexedClassifyChild,
        CanonicalBootstrapNode.classifyChild, hterminal,
        uniformBootstrapAlternative, hpT,
        LowFrontierChildAlternative.finiteAffineCost]
    · by_cases hlow : node.childInBootstrapRange p
      · have hpT' : p < selection.T := by
          simpa [CanonicalBootstrapNode.childInBootstrapRange,
            canonicalNodeInBootstrapRange, canonicalNodeFrontier,
            artificialFrontier_append_singleton] using hlow.1
        exact (hpT hpT').elim
      · by_cases hchildCandidate :
          canonicalNodeInCandidateMode key (stem ++ [p])
        · simp [CanonicalBootstrapNode.indexedClassifyChild,
            CanonicalBootstrapNode.classifyChild, hterminal, hlow,
            hchildCandidate, uniformBootstrapAlternative, hpT]
        · simp only [CanonicalBootstrapNode.indexedClassifyChild,
            CanonicalBootstrapNode.classifyChild, hterminal, hlow,
            hchildCandidate, if_false, uniformBootstrapAlternative, hpT,
            LowFrontierChildAlternative.finiteAffineCost]
          exact hcandidate

/-- An actual child outside the ambient finite set is classified as large
forced and contributes zero to the finite affine sum. -/
theorem indexedClassifyChild_finiteAffineCost_eq_zero_of_not_mem_uniform
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hnotmem :
      p ∉ bootstrapFiniteChildren selection.T node.state.frontier)
    (later : List Real) :
    ((node.indexedClassifyChild p).finiteAffineCost later).constant = 0 ∧
      ((node.indexedClassifyChild p).finiteAffineCost later).logCoeff = 0 := by
  have hkind : (node.indexedClassifyChild p).kind = .largeForced := by
    by_contra hne
    have hfinite :=
      node.mem_bootstrapFinitePrimeSet_of_kind_ne_largeForced hp hne
    apply hnotmem
    exact Finset.mem_filter.mpr
      ⟨hfinite, (node.eligibleChildPrime hp).frontier_lt⟩
  cases hclass : node.indexedClassifyChild p <;>
    simp [hclass, LowFrontierChildAlternative.kind,
      LowFrontierChildAlternative.finiteAffineCost] at hkind ⊢

/-- The finite affine sum of the actual classified row is bounded
coordinatewise by the finite affine sum of the ambient row. -/
theorem actual_sumAffineCost_le_uniform
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words) :
    let laterRows :=
      uniformBootstrapRowsFrom selection (node.state.frontier + 1)
    let later := backwardBootstrap (concreteBootstrapRows laterRows)
    AffineCostCoefficientLE
      (sumAffineCost node.children fun child =>
        (node.indexedClassifyChild child).finiteAffineCost later)
      (sumAffineCost
        (bootstrapFiniteChildren selection.T node.state.frontier) fun child =>
        (uniformBootstrapAlternative selection node.state.frontier child).finiteAffineCost
          later) := by
  dsimp only
  let laterRows :=
    uniformBootstrapRowsFrom selection (node.state.frontier + 1)
  let later := backwardBootstrap (concreteBootstrapRows laterRows)
  let ambientChildren :=
    bootstrapFiniteChildren selection.T node.state.frontier
  let actualFinite := node.children.filter (fun p => p ∈ ambientChildren)
  have hsubset : actualFinite ⊆ ambientChildren := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hactualConstant :
      (∑ p ∈ node.children,
        ((node.indexedClassifyChild p).finiteAffineCost later).constant) =
      ∑ p ∈ actualFinite,
        ((node.indexedClassifyChild p).finiteAffineCost later).constant := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hpChildren hpNotFinite
    have hpNotAmbient : p ∉ ambientChildren := by
      intro hpAmbient
      exact hpNotFinite (Finset.mem_filter.mpr ⟨hpChildren, hpAmbient⟩)
    exact (indexedClassifyChild_finiteAffineCost_eq_zero_of_not_mem_uniform
      node hpChildren hpNotAmbient later).1
  have hactualLogCoeff :
      (∑ p ∈ node.children,
        ((node.indexedClassifyChild p).finiteAffineCost later).logCoeff) =
      ∑ p ∈ actualFinite,
        ((node.indexedClassifyChild p).finiteAffineCost later).logCoeff := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hpChildren hpNotFinite
    have hpNotAmbient : p ∉ ambientChildren := by
      intro hpAmbient
      exact hpNotFinite (Finset.mem_filter.mpr ⟨hpChildren, hpAmbient⟩)
    exact (indexedClassifyChild_finiteAffineCost_eq_zero_of_not_mem_uniform
      node hpChildren hpNotAmbient later).2
  have hconstantPoint :
      (∑ p ∈ actualFinite,
        ((node.indexedClassifyChild p).finiteAffineCost later).constant) ≤
      ∑ p ∈ actualFinite,
        ((uniformBootstrapAlternative selection node.state.frontier p).finiteAffineCost
          later).constant := by
    apply Finset.sum_le_sum
    intro p hpFinite
    exact (indexedClassifyChild_finiteAffineCost_le_uniform node
      (Finset.mem_filter.mp hpFinite).1).1
  have hlogCoeffPoint :
      (∑ p ∈ actualFinite,
        ((node.indexedClassifyChild p).finiteAffineCost later).logCoeff) ≤
      ∑ p ∈ actualFinite,
        ((uniformBootstrapAlternative selection node.state.frontier p).finiteAffineCost
          later).logCoeff := by
    apply Finset.sum_le_sum
    intro p hpFinite
    exact (indexedClassifyChild_finiteAffineCost_le_uniform node
      (Finset.mem_filter.mp hpFinite).1).2
  have hconstantAmbient :
      (∑ p ∈ actualFinite,
        ((uniformBootstrapAlternative selection node.state.frontier p).finiteAffineCost
          later).constant) ≤
      ∑ p ∈ ambientChildren,
        ((uniformBootstrapAlternative selection node.state.frontier p).finiteAffineCost
          later).constant := by
    rw [← Finset.sum_sdiff hsubset]
    apply le_add_of_nonneg_left
    apply Finset.sum_nonneg
    intro p hpDiff
    have hpAmbient : p ∈ ambientChildren :=
      (Finset.mem_sdiff.mp hpDiff).1
    have hpPrime : p.Prime := by
      exact (mem_bootstrapFinitePrimeSet.mp
        (Finset.mem_filter.mp hpAmbient).1).1
    exact (uniformBootstrapAlternative_finiteAffineCost_nonneg selection
      node.state.frontier (concreteBootstrapRows laterRows) hpPrime).1
  have hlogCoeffAmbient :
      (∑ p ∈ actualFinite,
        ((uniformBootstrapAlternative selection node.state.frontier p).finiteAffineCost
          later).logCoeff) ≤
      ∑ p ∈ ambientChildren,
        ((uniformBootstrapAlternative selection node.state.frontier p).finiteAffineCost
          later).logCoeff := by
    rw [← Finset.sum_sdiff hsubset]
    apply le_add_of_nonneg_left
    apply Finset.sum_nonneg
    intro p hpDiff
    have hpAmbient : p ∈ ambientChildren :=
      (Finset.mem_sdiff.mp hpDiff).1
    have hpPrime : p.Prime := by
      exact (mem_bootstrapFinitePrimeSet.mp
        (Finset.mem_filter.mp hpAmbient).1).1
    exact (uniformBootstrapAlternative_finiteAffineCost_nonneg selection
      node.state.frontier (concreteBootstrapRows laterRows) hpPrime).2
  unfold AffineCostCoefficientLE sumAffineCost
  constructor
  · rw [hactualConstant]
    exact hconstantPoint.trans hconstantAmbient
  · rw [hactualLogCoeff]
    exact hlogCoeffPoint.trans hlogCoeffAmbient

/-- The complete actual row is coordinatewise bounded by its uniform ambient
row at the same frontier. -/
theorem actualBootstrapRow_le_uniformBootstrapRow
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words) :
    let laterRows :=
      uniformBootstrapRowsFrom selection (node.state.frontier + 1)
    let later := backwardBootstrap (concreteBootstrapRows laterRows)
    AffineCostCoefficientLE
      ((realizedBootstrapRow selection node.children
        node.indexedClassifyChild).toBootstrapRow later)
      ((uniformBootstrapRow selection node.state.frontier).toBootstrapRow
        later) := by
  dsimp only
  have hfinite := actual_sumAffineCost_le_uniform node
  unfold AffineCostCoefficientLE at hfinite ⊢
  unfold realizedBootstrapRow uniformBootstrapRow
    ConcreteBootstrapRow.toBootstrapRow addAffineCost
  exact ⟨add_le_add_left hfinite.1 _, add_le_add_left hfinite.2 _⟩

/-- The actual classified-row coefficient is no larger than the coefficient
selected for the uniform ambient row. -/
theorem canonicalBootstrapCoefficient_domination
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words) :
    ActualBootstrapCoefficientLeUniform selection node
      (bootstrapLaterIndex node.state.frontier)
      (uniformBootstrapRowsFrom selection (node.state.frontier + 1)) := by
  have hrow := actualBootstrapRow_le_uniformBootstrapRow node
  have hchoose :=
    AffineCostCoefficientLE.chooseBootstrapCoefficient_mono hrow
  unfold ActualBootstrapCoefficientLeUniform
  change chooseBootstrapCoefficient
      ((realizedBootstrapRow selection node.children
        node.indexedClassifyChild).toBootstrapRow
          (backwardBootstrap (concreteBootstrapRows
            (uniformBootstrapRowsFrom selection
              (node.state.frontier + 1))))) ≤
    uniformBootstrapCoefficient selection node.state.frontier
  have hcoefficient :
      uniformBootstrapCoefficient selection node.state.frontier =
        chooseBootstrapCoefficient
          ((uniformBootstrapRow selection node.state.frontier).toBootstrapRow
            (backwardBootstrap (concreteBootstrapRows
              (uniformBootstrapRowsFrom selection
                (node.state.frontier + 1))))) := by
    have hrows :
        uniformBootstrapRowsFrom selection node.state.frontier =
          uniformBootstrapRow selection node.state.frontier ::
            uniformBootstrapRowsFrom selection (node.state.frontier + 1) :=
      uniformBootstrapRowsFrom_eq_cons selection
        (frontier := node.state.frontier) node.frontier_lt
    unfold uniformBootstrapCoefficient concreteBootstrapCoefficients
    rw [hrows]
    rfl
  rw [hcoefficient]
  exact hchoose

/-- The scalar row comparison gives the exact parent domination required by
the canonical selected budget with the concrete fallback. -/
theorem parent_budget_of_actualCoefficient_le_uniform
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words)
    (laterIndex : Nat -> Nat) (laterRows : List ConcreteBootstrapRow)
    (hcoefficient : ActualBootstrapCoefficientLeUniform selection node
      laterIndex laterRows) :
    chooseBootstrapCoefficient
        ((realizedBootstrapRow selection node.children
          (node.classifyChild laterIndex)).toBootstrapRow
            (backwardBootstrap (concreteBootstrapRows laterRows))) *
        (1 + Real.log (sigma node.state.current : Real)) <=
      canonicalSelectedBudget selection
        (canonicalBootstrapFallback selection) key stem := by
  have hfactor :
      0 <= 1 + Real.log (sigma node.state.current : Real) := by
    have hlog : 0 <= Real.log (sigma node.state.current : Real) :=
      Real.log_natCast_nonneg (sigma node.state.current)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoefficient hfactor
  rw [CanonicalSelectedBudget.eq_fallback_of_active_of_low_range selection
    (canonicalBootstrapFallback selection) node.active]
  · rw [canonicalBootstrapFallback_of_active selection node.active]
    rw [node.canonicalNodeFrontier_eq_state_frontier,
      node.canonicalNodeCurrent_eq_state_current]
    exact hmul
  · rw [node.canonicalNodeFrontier_eq_state_frontier]
    exact node.frontier_lt
  · rw [node.canonicalNodeRealTau_eq_realTau]
    exact node.realTau_lt

/-- Exact table lookup required for a later low frontier. -/
def BootstrapLaterCoefficientLookup
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) (frontier p : Nat) : Prop :=
  (backwardBootstrap (concreteBootstrapRows
      (uniformBootstrapRowsFrom selection (frontier + 1)))).getD
      (bootstrapLaterIndex frontier p) 0 =
    uniformBootstrapCoefficient selection p

/-- A backward table beginning at `start` stores the coefficient for `p` at
index `p - start`. -/
theorem uniformBootstrapBackward_getD_sub
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) {start p : Nat}
    (hstart : start ≤ p) (hpT : p < selection.T) :
    (backwardBootstrap (concreteBootstrapRows
      (uniformBootstrapRowsFrom selection start))).getD (p - start) 0 =
        uniformBootstrapCoefficient selection p := by
  generalize hgap : p - start = gap
  induction gap using Nat.strong_induction_on generalizing start p with
  | h gap ih =>
      by_cases heq : start = p
      · subst start
        have hgapZero : gap = 0 := by omega
        subst gap
        unfold uniformBootstrapCoefficient concreteBootstrapCoefficients
        generalize backwardBootstrap
          (concreteBootstrapRows (uniformBootstrapRowsFrom selection p)) =
            coefficients
        cases coefficients <;> simp
      · have hstartP : start < p := by omega
        have hstartT : start < selection.T := hstartP.trans hpT
        rw [uniformBootstrapRowsFrom_eq_cons selection hstartT]
        simp only [concreteBootstrapRows, List.map_cons, backwardBootstrap]
        have hsub : p - start = (p - (start + 1)) + 1 := by omega
        rw [← hgap, hsub, List.getD_cons_succ]
        apply ih (p - (start + 1))
        · omega
        · exact Nat.succ_le_iff.mpr hstartP
        · exact hpT
        · rfl

/-- Every later-low child performs the required exact lookup in the uniform
backward table. -/
theorem bootstrapLaterCoefficientLookup_of_lt
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched) {frontier p : Nat}
    (hfrontier : frontier < p) (hpT : p < selection.T) :
    BootstrapLaterCoefficientLookup selection frontier p := by
  unfold BootstrapLaterCoefficientLookup bootstrapLaterIndex
  have hlookup := uniformBootstrapBackward_getD_sub selection
    (start := frontier + 1) (p := p) (by omega) hpT
  have hindex : p - frontier - 1 = p - (frontier + 1) := by omega
  rw [hindex]
  exact hlookup

/-- Exact finite data still needed at one actual low node.  The infinite
large-forced tail and its summability are constructed by this module. -/
structure FiniteBootstrapBoundaryData
    {matched : MatchedPrimeEstimatePackage}
    (selection : ConstantSelection matched)
    (budget : List Nat -> Real) (stem : List Nat) (children : Finset Nat) where
  classify : Nat -> LowFrontierChildAlternative
  laterRows : List ConcreteBootstrapRow
  sigmaValue : Nat
  tauValue : Real
  sigma_one_le : 1 <= sigmaValue
  tau_one_le : 1 <= tauValue
  tau_le_threshold : tauValue <= (selection.T : Real)
  finite_bound : forall child, child ∈ children ->
    (classify child).kind ≠ .largeForced ->
    reciprocalPrimeEdgeWeight stem child * budget (stem ++ [child]) <=
      ((classify child).finiteAffineCost
        (backwardBootstrap (concreteBootstrapRows laterRows))).eval
          (Real.log (sigmaValue : Real))
  large_forced_prime : forall child,
    child ∈ bootstrapChildrenOfKind children classify .largeForced ->
      child.Prime
  large_forced_budget : forall child,
    child ∈ bootstrapChildrenOfKind children classify .largeForced ->
    budget (stem ++ [child]) =
      forcedChildPotential selection.A selection.a sigmaValue tauValue child
  parent_budget :
    chooseBootstrapCoefficient
      ((realizedBootstrapRow selection children classify).toBootstrapRow
        (backwardBootstrap (concreteBootstrapRows laterRows))) *
      (1 + Real.log (sigmaValue : Real)) <= budget stem

namespace FiniteBootstrapBoundaryData

/-- Convert the finite arithmetic data to the existing proof-producing
bootstrap witness. -/
def toBootstrapBoundaryWitness
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {budget : List Nat -> Real} {stem : List Nat} {children : Finset Nat}
    (data : FiniteBootstrapBoundaryData selection budget stem children) :
    BootstrapBoundaryWitness budget stem children where
  row := realizedBootstrapRow selection children data.classify
  laterRows := data.laterRows
  children_eq := rfl
  y := Real.log (data.sigmaValue : Real)
  y_nonneg := Real.log_natCast_nonneg data.sigmaValue
  actualCost := fun child =>
    reciprocalPrimeEdgeWeight stem child * budget (stem ++ [child])
  finite_bound := data.finite_bound
  forced_bound := by
    intro child hchild
    rw [data.large_forced_budget child hchild]
    simp only [reciprocalPrimeEdgeWeight]
    rw [inv_mul_eq_div]
    exact forcedChildPotential_div_le_bootstrapTailMajorant selection
      data.sigma_one_le (data.large_forced_prime child hchild)
      data.tau_one_le data.tau_le_threshold
  actual_edge_bound := fun _child _hchild => le_rfl
  parent_budget := data.parent_budget

end FiniteBootstrapBoundaryData

/-! ## Canonical specialization -/

/-- The exact residual finite comparisons at an actual canonical low node.
The child classification, state range, primality, and infinite tail are all
generated by the surrounding definitions. -/
structure CanonicalBootstrapFiniteInputs
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words)
    (laterIndex : Nat -> Nat)
    (budget : List Nat -> Real) where
  laterRows : List ConcreteBootstrapRow
  finite_bound : forall child, child ∈ node.children ->
    (node.classifyChild laterIndex child).kind ≠ .largeForced ->
    reciprocalPrimeEdgeWeight stem child * budget (stem ++ [child]) <=
      ((node.classifyChild laterIndex child).finiteAffineCost
        (backwardBootstrap (concreteBootstrapRows laterRows))).eval
          (Real.log (sigma node.state.current : Real))
  large_forced_budget : forall child,
    child ∈ bootstrapChildrenOfKind node.children
      (node.classifyChild laterIndex) .largeForced ->
    budget (stem ++ [child]) =
      forcedChildPotential selection.A selection.a
        (sigma node.state.current) node.realTau child
  parent_budget :
    chooseBootstrapCoefficient
      ((realizedBootstrapRow selection node.children
          (node.classifyChild laterIndex)).toBootstrapRow
        (backwardBootstrap (concreteBootstrapRows laterRows))) *
      (1 + Real.log (sigma node.state.current : Real)) <= budget stem

namespace CanonicalBootstrapFiniteInputs

/-- Fill the generic finite bootstrap data from one represented canonical
low node. -/
def toFiniteBootstrapBoundaryData
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    {node : CanonicalBootstrapNode selection terminals stem words}
    {laterIndex : Nat -> Nat} {budget : List Nat -> Real}
    (inputs : CanonicalBootstrapFiniteInputs node laterIndex budget) :
    FiniteBootstrapBoundaryData selection budget stem node.children where
  classify := node.classifyChild laterIndex
  laterRows := inputs.laterRows
  sigmaValue := sigma node.state.current
  tauValue := node.realTau
  sigma_one_le := node.one_le_sigma
  tau_one_le := node.one_le_realTau
  tau_le_threshold := node.realTau_lt.le
  finite_bound := inputs.finite_bound
  large_forced_prime := by
    intro child hchild
    have hchildren : child ∈ node.children :=
      (Finset.mem_filter.mp hchild).1
    exact (node.eligibleChildPrime hchildren).prime
  large_forced_budget := inputs.large_forced_budget
  parent_budget := inputs.parent_budget

/-- Direct construction of the existing bootstrap witness. -/
def toBootstrapBoundaryWitness
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    {node : CanonicalBootstrapNode selection terminals stem words}
    {laterIndex : Nat -> Nat} {budget : List Nat -> Real}
    (inputs : CanonicalBootstrapFiniteInputs node laterIndex budget) :
    BootstrapBoundaryWitness budget stem node.children :=
  inputs.toFiniteBootstrapBoundaryData.toBootstrapBoundaryWitness

end CanonicalBootstrapFiniteInputs

/-! ## Reduction to concrete budget identities -/

/-- Budget identities for the four canonical child cases.  These are the
finite arithmetic facts left after the exact affine formulas and geometric
tail package have been constructed. -/
structure CanonicalBootstrapBudgetIdentities
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words)
    (laterIndex : Nat -> Nat)
    (budget : List Nat -> Real) where
  laterRows : List ConcreteBootstrapRow
  terminal_budget : forall child, child ∈ node.children ->
    node.childIsTerminal child ->
    budget (stem ++ [child]) =
      finiteCandidateTerminalPotential selection.K
        (sigma node.state.current) child
  later_budget : forall child, child ∈ node.children ->
    ¬node.childIsTerminal child -> node.childInBootstrapRange child ->
    budget (stem ++ [child]) =
      (backwardBootstrap (concreteBootstrapRows laterRows)).getD
        (laterIndex child) 0 *
      (1 + Real.log
        ((sigma node.state.current * (child + 1) : Nat) : Real))
  candidate_budget : forall child, child ∈ node.children ->
    ¬node.childIsTerminal child -> ¬node.childInBootstrapRange child ->
    canonicalNodeInCandidateMode key (stem ++ [child]) ->
    budget (stem ++ [child]) =
      finiteCandidateTerminalPotential selection.K
        (sigma node.state.current) child
  forced_budget : forall child, child ∈ node.children ->
    ¬node.childIsTerminal child -> ¬node.childInBootstrapRange child ->
    ¬canonicalNodeInCandidateMode key (stem ++ [child]) ->
    budget (stem ++ [child]) =
      forcedChildPotential selection.A selection.a
        (sigma node.state.current) node.realTau child
  parent_budget :
    chooseBootstrapCoefficient
      ((realizedBootstrapRow selection node.children
          (node.classifyChild laterIndex)).toBootstrapRow
        (backwardBootstrap (concreteBootstrapRows laterRows))) *
      (1 + Real.log (sigma node.state.current : Real)) <= budget stem

namespace CanonicalBootstrapBudgetIdentities

/-- The four budget identities discharge all pointwise fields in
`CanonicalBootstrapFiniteInputs`. -/
def toCanonicalBootstrapFiniteInputs
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    {node : CanonicalBootstrapNode selection terminals stem words}
    {laterIndex : Nat -> Nat} {budget : List Nat -> Real}
    (identities : CanonicalBootstrapBudgetIdentities node laterIndex budget) :
    CanonicalBootstrapFiniteInputs node laterIndex budget where
  laterRows := identities.laterRows
  finite_bound := by
    intro child hchild hnotForced
    by_cases hterminal : node.childIsTerminal child
    · rw [identities.terminal_budget child hchild hterminal]
      have heq := reciprocalPrimeEdgeWeight_mul_candidatePotential
        (K := selection.K) (p := child) node.one_le_sigma stem
      simpa [CanonicalBootstrapNode.classifyChild, hterminal,
        LowFrontierChildAlternative.finiteAffineCost] using heq.le
    · by_cases hlow : node.childInBootstrapRange child
      · rw [identities.later_budget child hchild hterminal hlow]
        have heq := laterLow_finiteAffineCost_eval
          (backwardBootstrap (concreteBootstrapRows identities.laterRows))
          (laterIndex child) (sigma node.state.current) child
          node.one_le_sigma
        simpa [CanonicalBootstrapNode.classifyChild, hterminal, hlow,
          reciprocalPrimeEdgeWeight] using heq.symm.le
      · by_cases hcandidate :
          canonicalNodeInCandidateMode key (stem ++ [child])
        · rw [identities.candidate_budget child hchild hterminal hlow
            hcandidate]
          have heq := reciprocalPrimeEdgeWeight_mul_candidatePotential
            (K := selection.K) (p := child) node.one_le_sigma stem
          simpa [CanonicalBootstrapNode.classifyChild, hterminal, hlow,
            hcandidate, LowFrontierChildAlternative.finiteAffineCost] using
            heq.le
        · have :
            (node.classifyChild laterIndex child).kind = .largeForced := by
            simp [CanonicalBootstrapNode.classifyChild, hterminal, hlow,
              hcandidate, LowFrontierChildAlternative.kind]
          exact (hnotForced this).elim
  large_forced_budget := by
    intro child hchild
    have hchildren : child ∈ node.children :=
      (Finset.mem_filter.mp hchild).1
    have hkind :
        (node.classifyChild laterIndex child).kind = .largeForced :=
      (Finset.mem_filter.mp hchild).2
    have hclassification :=
      node.largeForced_classification laterIndex hkind
    exact identities.forced_budget child hchildren hclassification.1
      hclassification.2.1 hclassification.2.2
  parent_budget := identities.parent_budget

/-- Direct construction of the local bootstrap witness from budget
identities only. -/
def toBootstrapBoundaryWitness
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    {node : CanonicalBootstrapNode selection terminals stem words}
    {laterIndex : Nat -> Nat} {budget : List Nat -> Real}
    (identities : CanonicalBootstrapBudgetIdentities node laterIndex budget) :
    BootstrapBoundaryWitness budget stem node.children :=
  identities.toCanonicalBootstrapFiniteInputs.toBootstrapBoundaryWitness

end CanonicalBootstrapBudgetIdentities

/-! ## Exact remaining global integration fields -/

/-- A nonterminal low-node child classified as large forced receives exactly
the global forced-child potential. -/
theorem CanonicalBootstrapNode.selectedBudget_forcedChild
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words)
    {p : Nat} (hp : p ∈ node.children)
    (hnonterminal : ¬node.childIsTerminal p)
    (hnotLow : ¬node.childInBootstrapRange p)
    (hnotCandidate :
      ¬canonicalNodeInCandidateMode key (stem ++ [p])) :
    canonicalSelectedBudget selection (canonicalBootstrapFallback selection)
        key (stem ++ [p]) =
      forcedChildPotential selection.A selection.a
        (sigma node.state.current) node.realTau p := by
  let childActive := node.childActive hp hnonterminal
  have hforced := node.forcedPrime_of_nonterminal_of_child_not_candidate hp
    hnonterminal hnotCandidate
  rw [CanonicalSelectedBudget.eq_forced_of_active_of_not_bootstrap_of_not_candidate
      selection
      (canonicalBootstrapFallback selection) childActive hnotLow
        hnotCandidate]
  unfold canonicalForcedBudget forcedW forcedChildPotential
  rw [canonicalNodeFrontier, artificialFrontier_append_singleton]
  have htauChild := node.realTau_forcedChild hp hforced
  unfold canonicalNodeRealTau at htauChild
  rw [node.sigma_canonicalChild hp, htauChild]
  have htauPos : 0 < node.realTau :=
    zero_lt_one.trans_le node.one_le_realTau
  have htauLt : node.realTau < (p : Real) := by
    unfold CanonicalBootstrapNode.realTau
    exact_mod_cast
      ((node.state.isForcedPrime_iff_tau_lt p).mp hforced)
  rw [frontier_div_forcedChildTau htauPos htauLt]
  norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_one]

/-- After the concrete fallback and uniform rows are fixed, only these three
facts remain at a canonical low node: the elementary lookup in the backward
table, the exact forced-child budget recurrence, and coefficientwise
domination of the actual finite row by the ambient row. -/
structure CanonicalBootstrapRemainingInputs
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words) where
  later_lookup : forall child, child ∈ node.children ->
    ¬node.childIsTerminal child -> node.childInBootstrapRange child ->
    BootstrapLaterCoefficientLookup selection node.state.frontier child
  forced_budget : forall child, child ∈ node.children ->
    ¬node.childIsTerminal child -> ¬node.childInBootstrapRange child ->
    ¬canonicalNodeInCandidateMode key (stem ++ [child]) ->
    canonicalSelectedBudget selection (canonicalBootstrapFallback selection)
        key (stem ++ [child]) =
      forcedChildPotential selection.A selection.a
        (sigma node.state.current) node.realTau child
  coefficient_domination :
    ActualBootstrapCoefficientLeUniform selection node
      (bootstrapLaterIndex node.state.frontier)
      (uniformBootstrapRowsFrom selection (node.state.frontier + 1))

/-- Every represented canonical low node supplies its remaining bootstrap
data without additional hypotheses. -/
def canonicalBootstrapRemainingInputs
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    (node : CanonicalBootstrapNode selection terminals stem words) :
    CanonicalBootstrapRemainingInputs node where
  later_lookup := by
    intro child hchild _hnonterminal hlow
    apply bootstrapLaterCoefficientLookup_of_lt selection
    · exact (node.eligibleChildPrime hchild).frontier_lt
    · simpa [CanonicalBootstrapNode.childInBootstrapRange,
        canonicalNodeInBootstrapRange, canonicalNodeFrontier,
        artificialFrontier_append_singleton] using hlow.1
  forced_budget := by
    intro child hchild hnonterminal hnotLow hnotCandidate
    exact node.selectedBudget_forcedChild hchild hnonterminal hnotLow
      hnotCandidate
  coefficient_domination := canonicalBootstrapCoefficient_domination node

namespace CanonicalBootstrapRemainingInputs

/-- The remaining integration fields construct all four budget identities
for the concrete global fallback. -/
def toBudgetIdentities
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    {node : CanonicalBootstrapNode selection terminals stem words}
    (inputs : CanonicalBootstrapRemainingInputs node) :
    CanonicalBootstrapBudgetIdentities node
      (bootstrapLaterIndex node.state.frontier)
      (canonicalSelectedBudget selection
        (canonicalBootstrapFallback selection) key) where
  laterRows := uniformBootstrapRowsFrom selection (node.state.frontier + 1)
  terminal_budget := by
    intro child hchild hterminal
    exact node.selectedBudget_terminalChild hchild hterminal
  later_budget := by
    intro child hchild hnonterminal hlow
    rw [node.selectedBudget_laterLowChild hchild hnonterminal hlow]
    rw [(inputs.later_lookup child hchild hnonterminal hlow)]
  candidate_budget := by
    intro child hchild hnonterminal hnotLow hcandidate
    exact node.selectedBudget_candidateChild hchild hnonterminal hnotLow
      hcandidate
  forced_budget := inputs.forced_budget
  parent_budget :=
    parent_budget_of_actualCoefficient_le_uniform node
      (bootstrapLaterIndex node.state.frontier)
      (uniformBootstrapRowsFrom selection (node.state.frontier + 1))
      inputs.coefficient_domination

/-- Direct bootstrap witness from the three remaining global facts. -/
def toBootstrapBoundaryWitness
    {matched : MatchedPrimeEstimatePackage}
    {selection : ConstantSelection matched}
    {key : DecoratedRootKey}
    {terminals : Finset (CanonicalRootFiber key)}
    {stem : List Nat} {words : Finset (List Nat)}
    {node : CanonicalBootstrapNode selection terminals stem words}
    (inputs : CanonicalBootstrapRemainingInputs node) :
    BootstrapBoundaryWitness
      (canonicalSelectedBudget selection
        (canonicalBootstrapFallback selection) key)
      stem node.children :=
  inputs.toBudgetIdentities.toBootstrapBoundaryWitness

end CanonicalBootstrapRemainingInputs

end

end LeanProofs.E469.Main
