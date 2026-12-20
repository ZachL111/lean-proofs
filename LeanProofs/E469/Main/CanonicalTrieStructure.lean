-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalTrieStructure.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.CanonicalNodeState
import LeanProofs.E469.Main.FinitePrefixClosure
import LeanProofs.E469.Main.TreeBoundary

/-!
# Structural invariants for canonical prefix tries

At a recursive node of `prefixTrie`, the stored words are tails of the
original canonical terminal words. This module records that invariant and
turns every active head label into the arithmetic next-label witness used by
the boundary constructors.
-/

namespace LeanProofs.E469.Main

noncomputable section

namespace CanonicalRootFiber

/-- `words` is exactly the family of residual tails of `terminals` after the
absolute prefix `stem`. -/
def TailRepresentation {key : DecoratedRootKey}
    (terminals : Finset (CanonicalRootFiber key))
    (stem : List Nat) (words : Finset (List Nat)) : Prop :=
  forall tail, tail ∈ words <->
    ∃ terminal ∈ terminals, terminal.word = stem ++ tail

namespace TailRepresentation

variable {key : DecoratedRootKey}
  {terminals : Finset (CanonicalRootFiber key)}
  {stem : List Nat} {words : Finset (List Nat)}

/-- At the root, the image of the canonical word map represents the selected
terminal finset. -/
theorem root (terminals : Finset (CanonicalRootFiber key)) :
    TailRepresentation terminals []
      (terminals.image CanonicalRootFiber.word) := by
  intro word
  simp only [Finset.mem_image, List.nil_append]

/-- Passing to the tails below one head label preserves the representation
invariant and appends that label to the absolute prefix. -/
theorem tails (representation : TailRepresentation terminals stem words)
    (label : Nat) :
    TailRepresentation terminals (stem ++ [label])
      (PrefixTree.wordTails words label) := by
  intro tail
  rw [PrefixTree.mem_wordTails_iff, representation (label :: tail)]
  constructor
  · rintro ⟨terminal, hterminal, hword⟩
    refine ⟨terminal, hterminal, ?_⟩
    simpa [List.append_assoc] using hword
  · rintro ⟨terminal, hterminal, hword⟩
    refine ⟨terminal, hterminal, ?_⟩
    simpa [List.append_assoc] using hword

/-- A residual empty word identifies a selected terminal whose full word is
the current absolute prefix. -/
theorem terminal_of_nil_mem
    (representation : TailRepresentation terminals stem words)
    (hnil : [] ∈ words) :
    ∃ terminal ∈ terminals, terminal.word = stem := by
  simpa using (representation []).mp hnil

/-- Every active head label is the next label on at least one selected
canonical terminal. -/
theorem nextLabel_of_mem_wordHeads
    (representation : TailRepresentation terminals stem words)
    {label : Nat} (hlabel : label ∈ PrefixTree.wordHeads words) :
    ∃ next : CanonicalNextLabelWitness key stem label,
      next.terminal ∈ terminals := by
  obtain ⟨tail, htail⟩ := PrefixTree.mem_wordHeads_iff.mp hlabel
  obtain ⟨terminal, hterminal, hword⟩ :=
    (representation (label :: tail)).mp htail
  have hterminalNonempty : terminal.word ≠ [] := by
    rw [hword]
    simp
  have hnext : stem ++ [label] <+: terminal.word := by
    rw [hword]
    simp
  exact ⟨{
    terminal := terminal
    terminal_nonempty := hterminalNonempty
    next_prefix := hnext
  }, hterminal⟩

/-- A nonempty residual family with no empty tail makes the current stem an
active proper prefix. -/
theorem active_of_nonempty_of_nil_not_mem
    (representation : TailRepresentation terminals stem words)
    (hnonempty : words.Nonempty) (hnil : [] ∉ words) :
    CanonicalProperPrefix key stem := by
  obtain ⟨tail, htail⟩ := hnonempty
  have htailNonempty : tail ≠ [] := fun h => hnil (h ▸ htail)
  obtain ⟨terminal, hterminal, hword⟩ :=
    (representation tail).mp htail
  have hterminalNonempty : terminal.word ≠ [] := by
    rw [hword]
    exact List.append_ne_nil_of_right_ne_nil stem htailNonempty
  have hprefix : stem <+: terminal.word := by
    rw [hword]
    exact stem.prefix_append tail
  have hproper : stem ≠ terminal.word := by
    intro heq
    have hlength := congrArg List.length (heq.trans hword)
    simp only [List.length_append] at hlength
    have : tail.length = 0 := by omega
    exact htailNonempty (List.length_eq_zero_iff.mp this)
  exact ⟨{
    terminal := terminal
    terminal_nonempty := hterminalNonempty
    isPrefix := hprefix
    isProper := hproper
  }⟩

/-- If a represented residual family has no head labels and no empty word,
then it is empty. -/
theorem eq_empty_of_wordHeads_eq_empty_of_nil_not_mem
    (_representation : TailRepresentation terminals stem words)
    (hheads : PrefixTree.wordHeads words = ∅) (hnil : [] ∉ words) :
    words = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hnonempty
  obtain ⟨word, hword⟩ := hnonempty
  cases word with
  | nil => exact hnil hword
  | cons label tail =>
      have hlabel : label ∈ PrefixTree.wordHeads words :=
        PrefixTree.mem_wordHeads_iff.mpr ⟨tail, hword⟩
      rw [hheads] at hlabel
      simp at hlabel

end TailRepresentation

end CanonicalRootFiber

namespace BellmanBoundaryPackage

/-- Local terminal and branch validity at every represented residual family
implies `ValidTree` for the fuel-bounded prefix trie. The proof carries the
canonical tail representation through every recursive child. -/
theorem validTree_prefixTrieAux_of_tailRepresentation
    (package : BellmanBoundaryPackage Nat)
    {key : DecoratedRootKey}
    (terminals : Finset (CanonicalRootFiber key))
    (terminalValid : forall nodeStem nodeWords,
      CanonicalRootFiber.TailRepresentation terminals nodeStem nodeWords ->
      [] ∈ nodeWords -> package.validTerminal nodeStem)
    (branchValid : forall nodeStem nodeWords,
      CanonicalRootFiber.TailRepresentation terminals nodeStem nodeWords ->
      [] ∉ nodeWords ->
      package.validChildren nodeStem (PrefixTree.wordHeads nodeWords))
    {fuel : Nat} {stem : List Nat} {words : Finset (List Nat)}
    (representation :
      CanonicalRootFiber.TailRepresentation terminals stem words)
    (lengthBound : forall word, word ∈ words -> word.length <= fuel) :
    package.ValidTree stem (PrefixTree.prefixTrieAux fuel words) := by
  induction fuel generalizing stem words with
  | zero =>
      rw [PrefixTree.prefixTrieAux]
      split
      next hnil => exact terminalValid stem words representation hnil
      next hnil =>
        have hwords : words = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          intro hnonempty
          obtain ⟨word, hword⟩ := hnonempty
          have hlength : word.length = 0 :=
            Nat.eq_zero_of_le_zero (lengthBound word hword)
          exact hnil (List.length_eq_zero_iff.mp hlength ▸ hword)
        change package.validChildren stem ∅ ∧
          forall child, child ∈ (∅ : Finset Nat) ->
            package.ValidTree (stem ++ [child]) (.terminal)
        constructor
        · have hheads : PrefixTree.wordHeads words = ∅ := by
            rw [hwords]
            rfl
          rw [← hheads]
          exact branchValid stem words representation hnil
        · simp
  | succ fuel ih =>
      rw [PrefixTree.prefixTrieAux]
      split
      next hnil => exact terminalValid stem words representation hnil
      next hnil =>
        constructor
        · exact branchValid stem words representation hnil
        · intro child hchild
          exact ih (representation.tails child)
            (PrefixTree.wordTails_length_le lengthBound child)

/-- Root specialization for the canonical finite prefix trie. It reduces the
recursive structural certificate to nonrecursive terminal and branch checks
under the tail representation invariant. -/
theorem validTree_prefixTrie_of_tailRepresentation
    (package : BellmanBoundaryPackage Nat)
    {key : DecoratedRootKey}
    (terminals : Finset (CanonicalRootFiber key))
    (terminalValid : forall nodeStem nodeWords,
      CanonicalRootFiber.TailRepresentation terminals nodeStem nodeWords ->
      [] ∈ nodeWords -> package.validTerminal nodeStem)
    (branchValid : forall nodeStem nodeWords,
      CanonicalRootFiber.TailRepresentation terminals nodeStem nodeWords ->
      [] ∉ nodeWords ->
      package.validChildren nodeStem (PrefixTree.wordHeads nodeWords)) :
    package.ValidTree []
      (PrefixTree.prefixTrie
        (terminals.image CanonicalRootFiber.word)) := by
  apply validTree_prefixTrieAux_of_tailRepresentation package terminals
    terminalValid branchValid
    (CanonicalRootFiber.TailRepresentation.root terminals)
  intro word hword
  exact PrefixTree.length_le_sum_lengths hword

end BellmanBoundaryPackage

end

end LeanProofs.E469.Main
