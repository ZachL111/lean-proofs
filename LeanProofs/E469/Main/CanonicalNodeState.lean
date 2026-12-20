-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalNodeState.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalTreeState

/-!
# Choice-independent canonical node states

This module turns the per-terminal prefix states into one arithmetic state for
an active prefix of an exact canonical fiber. It also classifies the next
label of any terminal extending that prefix. These facts are the structural
input needed to construct the candidate, forced, and bootstrap witnesses on a
finite canonical trie.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- Evidence that `stem` is a proper prefix of a nonempty terminal word in one
exact canonical fiber. -/
structure CanonicalProperPrefixWitness
    (key : DecoratedRootKey) (stem : List Nat) where
  terminal : CanonicalRootFiber key
  terminal_nonempty : terminal.word ≠ []
  isPrefix : stem <+: terminal.word
  isProper : stem ≠ terminal.word

/-- An active canonical node is a proper prefix of some nonempty terminal in
the exact fiber. -/
def CanonicalProperPrefix
    (key : DecoratedRootKey) (stem : List Nat) : Prop :=
  Nonempty (CanonicalProperPrefixWitness key stem)

namespace CanonicalProperPrefix

variable {key : DecoratedRootKey} {stem : List Nat}

/-- Select one terminal witnessing an active prefix. State coherence below
shows that the resulting arithmetic state is independent of this choice. -/
def witness (active : CanonicalProperPrefix key stem) :
    CanonicalProperPrefixWitness key stem :=
  Classical.choice active

/-- An active prefix certifies that its exact fiber contains a nonempty word. -/
theorem fiber_nonempty (active : CanonicalProperPrefix key stem) :
    ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [] :=
  ⟨active.witness.terminal, active.witness.terminal_nonempty⟩

/-- The common arithmetic state at an active exact-fiber prefix. -/
def state
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem) :
    ArithmeticTreeState (CanonicalRootFiber.keyArithmeticContext hexists) :=
  CanonicalRootFiber.properPrefixStateInKeyContext hexists
    active.witness.terminal active.witness.terminal_nonempty stem
    active.witness.isPrefix active.witness.isProper

@[simp]
theorem state_word
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem) :
    (active.state hexists).word = stem := rfl

@[simp]
theorem state_current
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem) :
    (active.state hexists).current = key.value * stem.prod := rfl

/-- Different proofs that a prefix is active produce the same arithmetic
state in the fixed key-level context. -/
theorem state_eq
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (left right : CanonicalProperPrefix key stem) :
    left.state hexists = right.state hexists := by
  exact CanonicalRootFiber.properPrefixStateInKeyContext_eq_of_shared_prefix
    hexists left.witness.terminal right.witness.terminal
    left.witness.terminal_nonempty right.witness.terminal_nonempty stem
    left.witness.isPrefix left.witness.isProper
    right.witness.isPrefix right.witness.isProper

end CanonicalProperPrefix

/-- Evidence that `label` is the next label on a canonical terminal extending
`stem`. The enlarged prefix may be terminal or may remain proper. -/
structure CanonicalNextLabelWitness
    (key : DecoratedRootKey) (stem : List Nat) (label : Nat) where
  terminal : CanonicalRootFiber key
  terminal_nonempty : terminal.word ≠ []
  next_prefix : stem ++ [label] <+: terminal.word

namespace CanonicalNextLabelWitness

variable {key : DecoratedRootKey} {stem : List Nat} {label : Nat}

/-- A next-label witness makes its parent an active proper prefix. -/
def parentPrefix (next : CanonicalNextLabelWitness key stem label) :
    CanonicalProperPrefix key stem :=
  ⟨{
    terminal := next.terminal
    terminal_nonempty := next.terminal_nonempty
    isPrefix := (stem.prefix_append [label]).trans next.next_prefix
    isProper := next.terminal.ne_word_of_append_singleton_isPrefix
      stem label next.next_prefix
  }⟩

/-- The selected state at an active parent agrees with the direct state built
from any terminal carrying the next label. -/
theorem parentState_eq_stateBeforeNextLabel
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label) :
    active.state hexists =
      CanonicalRootFiber.stateBeforeNextLabel hexists next.terminal
        next.terminal_nonempty stem label next.next_prefix := by
  exact CanonicalRootFiber.properPrefixStateInKeyContext_eq_of_shared_prefix
    hexists active.witness.terminal next.terminal
    active.witness.terminal_nonempty next.terminal_nonempty stem
    active.witness.isPrefix active.witness.isProper
    ((stem.prefix_append [label]).trans next.next_prefix)
    (next.terminal.ne_word_of_append_singleton_isPrefix
      stem label next.next_prefix)

/-- Every actual next label in a canonical exact fiber is eligible at the
choice-independent parent state. -/
theorem eligibleChildPrime
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label) :
    (active.state hexists).EligibleChildPrime label := by
  rw [next.parentState_eq_stateBeforeNextLabel hexists active]
  exact CanonicalRootFiber.eligibleChildPrime_nextLabel hexists next.terminal
    next.terminal_nonempty stem label next.next_prefix

/-- If the enlarged prefix is the selected terminal word, the next label is a
candidate hit at the choice-independent parent state. -/
theorem candidateHit
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label)
    (terminal : stem ++ [label] = next.terminal.word) :
    (active.state hexists).CandidateHit label := by
  rw [next.parentState_eq_stateBeforeNextLabel hexists active]
  exact CanonicalRootFiber.candidateHit_nextLabel_of_eq_word hexists
    next.terminal next.terminal_nonempty stem label next.next_prefix terminal

/-- A terminal next label lies in the candidate range. -/
theorem isCandidatePrime
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label)
    (terminal : stem ++ [label] = next.terminal.word) :
    (active.state hexists).IsCandidatePrime label :=
  ArithmeticTreeState.candidateHit_isCandidatePrime
    (active.state hexists) (next.candidateHit hexists active terminal)

/-- A nonterminal enlarged prefix is another active canonical node. -/
def childPrefix
    (next : CanonicalNextLabelWitness key stem label)
    (proper : stem ++ [label] ≠ next.terminal.word) :
    CanonicalProperPrefix key (stem ++ [label]) :=
  ⟨{
    terminal := next.terminal
    terminal_nonempty := next.terminal_nonempty
    isPrefix := next.next_prefix
    isProper := proper
  }⟩

/-- A proper canonical child is weird, as required for arithmetic state
extension. -/
theorem child_weird
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label)
    (proper : stem ++ [label] ≠ next.terminal.word) :
    Weird ((active.state hexists).current * label) := by
  rw [next.parentState_eq_stateBeforeNextLabel hexists active]
  exact CanonicalRootFiber.stateBeforeNextLabel_mul_weird hexists
    next.terminal next.terminal_nonempty stem label next.next_prefix proper

/-- Every proper canonical child is an exact candidate miss. -/
theorem candidateMiss
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label)
    (proper : stem ++ [label] ≠ next.terminal.word) :
    (active.state hexists).CandidateMiss label := by
  have hp := next.eligibleChildPrime hexists active
  exact ((active.state hexists).weird_mul_iff_candidateMiss hp).mp
    (next.child_weird hexists active proper)

/-- The three exact possibilities for a next label in a canonical trie. -/
inductive Classification
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label) : Prop
  | terminal
      (word_eq : stem ++ [label] = next.terminal.word) :
      Classification hexists active next
  | candidate
      (proper : stem ++ [label] ≠ next.terminal.word)
      (range : (active.state hexists).IsCandidatePrime label) :
      Classification hexists active next
  | forced
      (proper : stem ++ [label] ≠ next.terminal.word)
      (range : (active.state hexists).IsForcedPrime label) :
      Classification hexists active next

/-- Every actual canonical next label is terminal, a proper candidate miss,
or a proper forced extension. -/
theorem classify
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label) :
    next.Classification hexists active := by
  by_cases hterminal : stem ++ [label] = next.terminal.word
  · exact .terminal hterminal
  · rcases (active.state hexists).candidatePrime_or_forcedPrime label with
      hcandidate | hforced
    · exact .candidate hterminal hcandidate
    · exact .forced hterminal hforced

/-- Extending the choice-independent parent state by a proper canonical child
gives exactly the choice-independent state at the enlarged prefix. -/
theorem extendWithWeird_eq_childState
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label)
    (proper : stem ++ [label] ≠ next.terminal.word) :
    let hp := next.eligibleChildPrime hexists active
    let hchild := next.child_weird hexists active proper
    (active.state hexists).extendWithWeird label hp hchild =
      (next.childPrefix proper).state hexists := by
  dsimp only
  apply CanonicalRootFiber.arithmeticTreeState_ext
  · simp
  · simp [List.prod_append, Nat.mul_assoc]

/-- The terminal candidate charge at a canonical next label has the package's
uniform positive lower bound. -/
theorem candidateTerminalLower_le_childCharge
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real}
    (hexists : ∃ terminal : CanonicalRootFiber key, terminal.word ≠ [])
    (active : CanonicalProperPrefix key stem)
    (next : CanonicalNextLabelWitness key stem label)
    (terminal : stem ++ [label] = next.terminal.word)
    (hKH : pkg.H < K) :
    candidateTerminalLower pkg <=
      ArithmeticTreeState.candidateChildCharge K
        (active.state hexists) label := by
  rw [next.parentState_eq_stateBeforeNextLabel hexists active]
  exact CanonicalRootFiber.candidateTerminalLower_le_nextLabelCharge
    pkg hmatch hexists next.terminal next.terminal_nonempty stem label
    next.next_prefix terminal hKH

end CanonicalNextLabelWitness

end

end LeanProofs.E469.Main
