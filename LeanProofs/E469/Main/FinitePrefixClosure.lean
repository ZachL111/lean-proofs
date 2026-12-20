-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/FinitePrefixClosure.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ArtificialFrontier
import LeanProofs.E469.Main.PrimeTree
import Mathlib.Tactic

/-!
# Finite prefix closures

This module constructs a finite trie from a finite prefix-free family of
words. It also identifies the recursive terminal mass of any finite prefix
tree with the corresponding explicit weighted sum over its terminal words.
-/

namespace LeanProofs.E469.Main

open scoped BigOperators

namespace PrefixTree

variable {α : Type*} [DecidableEq α]

/-- The finite set of terminal words represented by a finite prefix tree. -/
def terminalWordFinset : PrefixTree α → Finset (List α)
  | .terminal => {[]}
  | .branch children subtree =>
      children.biUnion fun a =>
        (terminalWordFinset (subtree a)).image (List.cons a)

/-- The explicit terminal-word finset represents exactly `IsTerminalWord`. -/
theorem mem_terminalWordFinset_iff {t : PrefixTree α} {word : List α} :
    word ∈ terminalWordFinset t ↔ IsTerminalWord t word := by
  induction t generalizing word with
  | terminal =>
      constructor
      · intro hword
        simp only [terminalWordFinset, Finset.mem_singleton] at hword
        subst word
        exact IsTerminalWord.terminal
      · intro hword
        cases hword
        simp [terminalWordFinset]
  | branch children subtree ih =>
      constructor
      · intro hword
        simp only [terminalWordFinset, Finset.mem_biUnion,
          Finset.mem_image] at hword
        obtain ⟨a, ha, tail, htail, rfl⟩ := hword
        exact IsTerminalWord.branch ha ((ih a).mp htail)
      · intro hword
        cases hword with
        | branch ha htail =>
            simp only [terminalWordFinset, Finset.mem_biUnion,
              Finset.mem_image]
            exact ⟨_, ha, _, (ih _).mpr htail, rfl⟩

/-- The terminal-word finset of every finite prefix tree is prefix-free. -/
theorem terminalWordFinset_prefixFree (t : PrefixTree α) :
    IsPrefixFree (terminalWordFinset t) := by
  apply IsTerminalFamily.prefixFree
  intro word hword
  exact mem_terminalWordFinset_iff.mp hword

/-- Prefixing two finsets by distinct labels produces disjoint finsets. -/
theorem image_cons_disjoint {a b : α} (hab : a ≠ b)
    (left right : Finset (List α)) :
    Disjoint (left.image (List.cons a)) (right.image (List.cons b)) := by
  rw [Finset.disjoint_left]
  intro word hleft hright
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hleft
  obtain ⟨v, _, heq⟩ := Finset.mem_image.mp hright
  exact hab (List.cons.inj heq).1.symm

/-- Recursive terminal mass is the explicit path-weighted terminal sum. -/
theorem terminalMass_eq_sum_terminalWordFinset
    {R : Type*} [CommSemiring R]
    (edgeWeight : List α → α → R) (terminalCharge : List α → R)
    (stem : List α) (t : PrefixTree α) :
    terminalMass edgeWeight terminalCharge stem t =
      ∑ word ∈ terminalWordFinset t,
        pathWeight edgeWeight stem word * terminalCharge (stem ++ word) := by
  induction t generalizing stem with
  | terminal =>
      simp [terminalMass, terminalWordFinset, pathWeight]
  | branch children subtree ih =>
      have hdis : ∀ a ∈ children, ∀ b ∈ children, a ≠ b →
          Disjoint
            ((terminalWordFinset (subtree a)).image (List.cons a))
            ((terminalWordFinset (subtree b)).image (List.cons b)) := by
        intro a _ b _ hab
        exact image_cons_disjoint hab _ _
      rw [terminalMass, terminalWordFinset, Finset.sum_biUnion hdis]
      apply Finset.sum_congr rfl
      intro a ha
      rw [ih, Finset.mul_sum]
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro word hword
        simp [pathWeight, List.append_assoc, mul_assoc]
      · intro u _ v _ huv
        exact (List.cons.inj huv).2

/-- The labels occurring first in at least one word. -/
def wordHeads (words : Finset (List α)) : Finset α :=
  words.biUnion fun word =>
    match word with
    | [] => ∅
    | a :: _ => {a}

/-- The tails of words whose first label is `a`. -/
def wordTails (words : Finset (List α)) (a : α) : Finset (List α) :=
  words.biUnion fun word =>
    match word with
    | [] => ∅
    | b :: tail => if b = a then {tail} else ∅

/-- Membership in the set of first labels. -/
theorem mem_wordHeads_iff {words : Finset (List α)} {a : α} :
    a ∈ wordHeads words ↔ ∃ tail, a :: tail ∈ words := by
  constructor
  · intro ha
    simp only [wordHeads, Finset.mem_biUnion] at ha
    obtain ⟨word, hword, hhead⟩ := ha
    cases word with
    | nil => simp at hhead
    | cons b tail =>
        simp only [Finset.mem_singleton] at hhead
        subst b
        exact ⟨tail, hword⟩
  · rintro ⟨tail, htail⟩
    simp only [wordHeads, Finset.mem_biUnion]
    exact ⟨a :: tail, htail, by simp⟩

/-- Membership in a first-label tail family. -/
theorem mem_wordTails_iff {words : Finset (List α)} {a : α}
    {tail : List α} :
    tail ∈ wordTails words a ↔ a :: tail ∈ words := by
  constructor
  · intro htail
    simp only [wordTails, Finset.mem_biUnion] at htail
    obtain ⟨word, hword, hmem⟩ := htail
    cases word with
    | nil => simp at hmem
    | cons b rest =>
        by_cases hba : b = a
        · simp only [hba, if_pos, Finset.mem_singleton] at hmem
          subst b
          subst rest
          exact hword
        · simp [hba] at hmem
  · intro htail
    simp only [wordTails, Finset.mem_biUnion]
    exact ⟨a :: tail, htail, by simp⟩

/-- Taking tails in a fixed first-label fiber preserves prefix-freeness. -/
theorem wordTails_prefixFree {words : Finset (List α)}
    (hfree : IsPrefixFree words) (a : α) :
    IsPrefixFree (wordTails words a) := by
  intro u hu v hv huv
  have hcons : a :: u <+: a :: v :=
    List.cons_prefix_cons.mpr ⟨rfl, huv⟩
  have heq := hfree (mem_wordTails_iff.mp hu)
    (mem_wordTails_iff.mp hv) hcons
  exact (List.cons.inj heq).2

omit [DecidableEq α] in
/-- If the empty word belongs to a prefix-free family, it is the only word. -/
theorem eq_singleton_nil_of_prefixFree {words : Finset (List α)}
    (hfree : IsPrefixFree words) (hnil : [] ∈ words) :
    words = {[]} := by
  ext word
  constructor
  · intro hword
    have heq : [] = word := hfree hnil hword word.nil_prefix
    exact Finset.mem_singleton.mpr heq.symm
  · intro hword
    have heq : word = [] := Finset.mem_singleton.mp hword
    exact heq.symm ▸ hnil

/-- A branch with no active children represents the empty terminal family. -/
def empty : PrefixTree α := .branch ∅ fun _ => .terminal

/-- Fuel-bounded trie construction. The fuel is an upper bound on word length.
The zero-fuel fallback is only reached with a nonempty family when that bound
is invalid. -/
def prefixTrieAux : ℕ → Finset (List α) → PrefixTree α
  | 0, words => if [] ∈ words then .terminal else empty
  | fuel + 1, words =>
      if [] ∈ words then .terminal
      else .branch (wordHeads words) fun a =>
        prefixTrieAux fuel (wordTails words a)

/-- Length bounds descend when the first label is removed. -/
theorem wordTails_length_le {words : Finset (List α)} {fuel : ℕ}
    (hlen : ∀ word ∈ words, word.length ≤ fuel + 1) (a : α) :
    ∀ tail ∈ wordTails words a, tail.length ≤ fuel := by
  intro tail htail
  have hcons := hlen (a :: tail) (mem_wordTails_iff.mp htail)
  simpa using Nat.le_of_succ_le_succ hcons

omit [DecidableEq α] in
/-- The length of a member is at most the sum of all member lengths. -/
theorem length_le_sum_lengths {words : Finset (List α)} {word : List α}
    (hword : word ∈ words) :
    word.length ≤ ∑ other ∈ words, other.length := by
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hword

/-- Under a valid fuel bound, the constructed trie has exactly the requested
terminal words. -/
theorem isTerminalWord_prefixTrieAux_iff {fuel : ℕ}
    {words : Finset (List α)} {word : List α}
    (hfree : IsPrefixFree words)
    (hlen : ∀ other ∈ words, other.length ≤ fuel) :
    IsTerminalWord (prefixTrieAux fuel words) word ↔ word ∈ words := by
  induction fuel generalizing words word with
  | zero =>
      rw [prefixTrieAux]
      split
      next hnil =>
        have hwords := eq_singleton_nil_of_prefixFree hfree hnil
        rw [hwords]
        constructor
        · intro hterminal
          cases hterminal
          simp
        · intro hword
          simp only [Finset.mem_singleton] at hword
          subst word
          exact IsTerminalWord.terminal
      next hnil =>
        have hempty : words = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨other, hother⟩
          have hzero : other.length = 0 := Nat.eq_zero_of_le_zero (hlen other hother)
          exact hnil (List.length_eq_zero_iff.mp hzero ▸ hother)
        subst words
        constructor
        · intro hterminal
          cases hterminal with
          | branch ha _ => simp at ha
        · intro hword
          simp at hword
  | succ fuel ih =>
      rw [prefixTrieAux]
      split
      next hnil =>
        have hwords := eq_singleton_nil_of_prefixFree hfree hnil
        rw [hwords]
        constructor
        · intro hterminal
          cases hterminal
          simp
        · intro hword
          simp only [Finset.mem_singleton] at hword
          subst word
          exact IsTerminalWord.terminal
      next hnil =>
        constructor
        · intro hterminal
          cases hterminal with
          | @branch _ _ a tail ha htail =>
              have htailmem : tail ∈ wordTails words a :=
                (ih (wordTails_prefixFree hfree a)
                  (wordTails_length_le hlen a)).mp htail
              exact mem_wordTails_iff.mp htailmem
        · intro hword
          cases word with
          | nil => exact False.elim (hnil hword)
          | cons a tail =>
              apply IsTerminalWord.branch
              · exact mem_wordHeads_iff.mpr ⟨tail, hword⟩
              · apply (ih (wordTails_prefixFree hfree a)
                  (wordTails_length_le hlen a)).mpr
                exact mem_wordTails_iff.mpr hword

/-- The finite prefix closure of a finite prefix-free word family. -/
def prefixTrie (words : Finset (List α)) : PrefixTree α :=
  prefixTrieAux (∑ word ∈ words, word.length) words

/-- The finite prefix closure has exactly the prescribed terminal words. -/
theorem isTerminalWord_prefixTrie_iff {words : Finset (List α)}
    (hfree : IsPrefixFree words) {word : List α} :
    IsTerminalWord (prefixTrie words) word ↔ word ∈ words := by
  apply isTerminalWord_prefixTrieAux_iff hfree
  intro other hother
  exact length_le_sum_lengths hother

/-- The enumerated terminal finset of the finite prefix closure is the input
family itself. -/
theorem terminalWordFinset_prefixTrie {words : Finset (List α)}
    (hfree : IsPrefixFree words) :
    terminalWordFinset (prefixTrie words) = words := by
  ext word
  rw [mem_terminalWordFinset_iff, isTerminalWord_prefixTrie_iff hfree]

/-- Terminal mass on the finite prefix closure is the explicit weighted sum
over the input family. -/
theorem terminalMass_prefixTrie_eq_sum
    {R : Type*} [CommSemiring R]
    (edgeWeight : List α → α → R) (terminalCharge : List α → R)
    (stem : List α) {words : Finset (List α)}
    (hfree : IsPrefixFree words) :
    terminalMass edgeWeight terminalCharge stem (prefixTrie words) =
      ∑ word ∈ words,
        pathWeight edgeWeight stem word * terminalCharge (stem ++ word) := by
  rw [terminalMass_eq_sum_terminalWordFinset,
    terminalWordFinset_prefixTrie hfree]

/-- `Admissible` on the finite prefix closure gives the uniform finite-family
bound used before the monotone limit in Section 7. -/
theorem sum_prefixFree_le_budget
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (edgeWeight : List α → α → R)
    (terminalCharge budget : List α → R) (stem : List α)
    {words : Finset (List α)} (hfree : IsPrefixFree words)
    (hedge : ∀ pre a, 0 ≤ edgeWeight pre a)
    (hadmissible : Admissible edgeWeight terminalCharge budget stem
      (prefixTrie words)) :
    (∑ word ∈ words,
      pathWeight edgeWeight stem word * terminalCharge (stem ++ word)) ≤
        budget stem := by
  rw [← terminalMass_prefixTrie_eq_sum edgeWeight terminalCharge stem hfree]
  exact terminalMass_le_budget edgeWeight terminalCharge budget stem
    (prefixTrie words) hedge hadmissible

end PrefixTree

end LeanProofs.E469.Main
