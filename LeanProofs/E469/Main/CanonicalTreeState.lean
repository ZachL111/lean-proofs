-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/CanonicalTreeState.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.DecoratedAssembly
import LeanProofs.E469.Main.CandidateBoundary
import LeanProofs.E469.Main.SentinelFrontier

/-!
# Canonical decoration words as arithmetic tree states

This module identifies the exact canonical root fibers with the arithmetic
prime-word states used by the tree estimates. A nonempty decoration word
starts at a weird decorated root, and every proper word prefix gives a weird
arithmetic state. An empty decoration word is handled separately because its
decorated root is already the primitive semiperfect endpoint.
-/

namespace LeanProofs.E469.Main

noncomputable section

namespace CanonicalRootFiber

/-- Exact-fiber words are increasing prime words above the sentinel one. -/
theorem word_isPrimeWord {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) :
    IsPrimeWordAbove 1 terminal.word :=
  terminal.toTerminal.word_isPrimeWord

/-- A prefix product divides the terminal decoration. -/
theorem prefix_prod_dvd_decoration {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) {pre : List Nat}
    (hprefix : pre <+: terminal.word) :
    pre.prod ∣ terminal.toTerminal.decoration := by
  rw [← terminal.word_prod]
  exact hprefix.sublist.prod_dvd_prod

/-- A proper prefix has product strictly below the full prime-word product. -/
theorem prod_lt_word_prod_of_properPrefix {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) {pre : List Nat}
    (hprefix : pre <+: terminal.word) (hproper : pre ≠ terminal.word) :
    pre.prod < terminal.word.prod := by
  rcases hprefix with ⟨tail, hword⟩
  have htail : tail ≠ [] := by
    intro hnil
    subst tail
    apply hproper
    simpa using hword
  have hfull : IsPrimeWordAbove 1 (pre ++ tail) := by
    rw [hword]
    exact terminal.word_isPrimeWord
  have htailOne : 1 < tail.prod := by
    apply tail.one_lt_prod_of_one_lt
    · intro p hp
      exact (hfull.2 p (List.mem_append_right pre hp)).1
    · exact htail
  have hprePos : 0 < pre.prod := by
    apply List.prod_pos
    intro p hp
    exact (hfull.2 p (List.mem_append_left tail hp)).2.pos
  rw [← hword, List.prod_append]
  calc
    pre.prod = pre.prod * 1 := by simp
    _ < pre.prod * tail.prod := Nat.mul_lt_mul_of_pos_left htailOne hprePos

/-- A proper prefix product is strictly below the terminal decoration. -/
theorem prefix_prod_lt_decoration {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) {pre : List Nat}
    (hprefix : pre <+: terminal.word) (hproper : pre ≠ terminal.word) :
    pre.prod < terminal.toTerminal.decoration := by
  rw [← terminal.word_prod]
  exact terminal.prod_lt_word_prod_of_properPrefix hprefix hproper

/-- The numerical root is coprime to the full terminal decoration. -/
theorem value_coprime_decoration {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) :
    key.value.Coprime terminal.toTerminal.decoration := by
  have hcoprime := canonicalDecoration_d_coprime_v
    terminal.toTerminal.primitive terminal.toTerminal.nonPND
  rw [terminal.toTerminal.root_eq] at hcoprime
  exact hcoprime.symm

/-- The numerical root is coprime to every prefix product. -/
theorem value_coprime_prefix_prod {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) {pre : List Nat}
    (hprefix : pre <+: terminal.word) :
    key.value.Coprime pre.prod :=
  terminal.value_coprime_decoration.coprime_dvd_right
    (terminal.prefix_prod_dvd_decoration hprefix)

/-- Every prefix product is squarefree. -/
theorem prefix_prod_squarefree {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) {pre : List Nat}
    (hprefix : pre <+: terminal.word) : Squarefree pre.prod :=
  terminal.toTerminal.decoration_squarefree.squarefree_of_dvd
    (terminal.prefix_prod_dvd_decoration hprefix)

/-- Every label in an increasing prime word is at most its artificial
frontier. -/
theorem labels_le_artificialFrontier {word : List Nat}
    (hword : IsPrimeWordAbove 1 word) :
    ∀ q ∈ word, q ≤ artificialFrontier 1 word := by
  intro q hq
  induction word using List.reverseRecOn with
  | nil => simp at hq
  | append_singleton pre p _ =>
      rw [artificialFrontier_append_singleton]
      have hpairwise := hword.1
      rw [List.pairwise_append] at hpairwise
      rcases List.mem_append.mp hq with hqpre | hqp
      · exact (hpairwise.2.2 q hqpre p (by simp)).le
      · simp only [List.mem_singleton] at hqp
        exact hqp.le

/-- A nonempty canonical word has a nontrivial decoration factor. -/
theorem one_lt_decoration_of_word_ne_nil {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ []) :
    1 < terminal.toTerminal.decoration := by
  rw [← terminal.word_prod]
  exact terminal.word.one_lt_prod_of_one_lt
    (fun p hp => (terminal.word_isPrimeWord.2 p hp).1) hword

/-- The arithmetic context attached to a nonempty exact-fiber terminal. -/
def arithmeticContext {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ []) :
    ArithmeticTreeContext where
  root := key.value
  root_weird := by
    have hweird := canonicalDecoration_v_weird_of_one_lt_d
      terminal.toTerminal.primitive terminal.toTerminal.nonPND
      (terminal.one_lt_decoration_of_word_ne_nil hword)
    rw [terminal.toTerminal.root_eq] at hweird
    exact hweird
  sentinel := 1

@[simp]
theorem arithmeticContext_root {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ []) :
    (terminal.arithmeticContext hword).root = key.value := rfl

@[simp]
theorem arithmeticContext_sentinel {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ []) :
    (terminal.arithmeticContext hword).sentinel = 1 := rfl

/-- Every proper prefix of a nonempty canonical terminal word is an exact
arithmetic tree state. -/
def properPrefixState {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (hprefix : pre <+: terminal.word)
    (hproper : pre ≠ terminal.word) :
    ArithmeticTreeState (terminal.arithmeticContext hword) where
  word := pre
  current := key.value * pre.prod
  current_eq_root_mul_prod := rfl
  primeWord := terminal.word_isPrimeWord.of_isPrefix hprefix
  decoration_squarefree := terminal.prefix_prod_squarefree hprefix
  root_coprime_decoration := terminal.value_coprime_prefix_prod hprefix
  labels_le_frontier := labels_le_artificialFrontier
    (terminal.word_isPrimeWord.of_isPrefix hprefix)
  weird := by
    have hweird := canonicalDecoration_prefix_weird
      terminal.toTerminal.primitive terminal.toTerminal.nonPND
      (terminal.prefix_prod_dvd_decoration hprefix)
      (terminal.prefix_prod_lt_decoration hprefix hproper)
    rw [terminal.toTerminal.root_eq] at hweird
    exact hweird

@[simp]
theorem properPrefixState_word {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (hprefix : pre <+: terminal.word)
    (hproper : pre ≠ terminal.word) :
    (terminal.properPrefixState hword pre hprefix hproper).word = pre := rfl

@[simp]
theorem properPrefixState_current {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (hprefix : pre <+: terminal.word)
    (hproper : pre ≠ terminal.word) :
    (terminal.properPrefixState hword pre hprefix hproper).current =
      key.value * pre.prod := rfl

/-- The numerical current at the full terminal word is its endpoint. The full
word is not made into an arithmetic state because the endpoint is
semiperfect, while an arithmetic state requires weirdness. -/
theorem terminalCurrent_eq_endpoint {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) :
    key.value * terminal.word.prod = terminal.1.1 := by
  calc
    key.value * terminal.word.prod =
        key.value * terminal.toTerminal.decoration := by
      rw [terminal.word_prod]
    _ = terminal.toTerminal.N := terminal.toTerminal.root_mul_decoration
    _ = terminal.1.1 := rfl

/-! ## Empty decoration words -/

/-- An empty terminal word has decoration factor one. -/
theorem decoration_eq_one_of_word_eq_nil {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word = []) :
    terminal.toTerminal.decoration = 1 := by
  have hprod := terminal.word_prod
  rw [hword] at hprod
  simpa using hprod.symm

/-- An empty decoration word means that the numerical root is already the
endpoint. -/
theorem value_eq_endpoint_of_word_eq_nil {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word = []) :
    key.value = terminal.1.1 := by
  have hterminal := terminal.terminalCurrent_eq_endpoint
  simpa [hword] using hterminal

/-- The root of an empty decoration word cannot supply an arithmetic tree
context: it is semiperfect, whereas a context root must be weird. -/
theorem not_weird_value_of_word_eq_nil {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (hword : terminal.word = []) :
    ¬Weird key.value := by
  intro hweird
  apply hweird.2
  rw [terminal.value_eq_endpoint_of_word_eq_nil hword]
  exact terminal.toTerminal.primitive.1

/-- Every exact-fiber terminal lies in exactly one of the direct empty-word
case and the nonempty arithmetic-tree case. -/
theorem word_eq_nil_or_ne_nil {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) :
    terminal.word = [] ∨ terminal.word ≠ [] :=
  eq_or_ne terminal.word []

/-- If one exact-fiber terminal has an empty word, every terminal in that
fiber has an empty word. This uses exact-fiber prefix-freeness. -/
theorem word_eq_nil_of_exists_empty {key : DecoratedRootKey}
    (emptyTerminal : CanonicalRootFiber key)
    (hempty : emptyTerminal.word = [])
    (terminal : CanonicalRootFiber key) : terminal.word = [] := by
  have heq := word_prefixFree emptyTerminal terminal
    (hempty ▸ List.nil_prefix)
  rw [hempty] at heq
  exact heq.symm

/-- An empty-word terminal excludes every nonempty terminal in the same exact
fiber. -/
theorem no_nonempty_terminal_of_word_eq_nil {key : DecoratedRootKey}
    (emptyTerminal : CanonicalRootFiber key)
    (hempty : emptyTerminal.word = []) :
    ¬∃ terminal : CanonicalRootFiber key, terminal.word ≠ [] := by
  rintro ⟨terminal, hterminal⟩
  exact hterminal
    (word_eq_nil_of_exists_empty emptyTerminal hempty terminal)

/-! ## A common context for a nonempty exact fiber -/

/-- Structure equality for arithmetic contexts is determined by the two data
fields. The weirdness field is a proposition and hence proof irrelevant. -/
theorem arithmeticTreeContext_ext
    {left right : ArithmeticTreeContext}
    (hroot : left.root = right.root)
    (hsentinel : left.sentinel = right.sentinel) : left = right := by
  cases left with
  | mk leftRoot leftWeird leftSentinel =>
      cases right with
      | mk rightRoot rightWeird rightSentinel =>
          simp only at hroot hsentinel
          subst rightRoot
          subst rightSentinel
          rfl

/-- Existence of a nonempty exact-fiber terminal proves that the common
numerical root is weird. -/
theorem value_weird_of_exists_word_ne_nil {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ []) : Weird key.value := by
  obtain ⟨terminal, hword⟩ := hexists
  exact (terminal.arithmeticContext hword).root_weird

/-- The key-level arithmetic context shared by all nonempty terminals in an
exact fiber. -/
def keyArithmeticContext {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ []) : ArithmeticTreeContext where
  root := key.value
  root_weird := value_weird_of_exists_word_ne_nil hexists
  sentinel := 1

@[simp]
theorem keyArithmeticContext_root {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ []) :
    (keyArithmeticContext hexists).root = key.value := rfl

@[simp]
theorem keyArithmeticContext_sentinel {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ []) :
    (keyArithmeticContext hexists).sentinel = 1 := rfl

/-- The common key context uses one as its discrete initial frontier while
its analytic initial frontier is the manuscript value `3 / 2`. -/
theorem keyArithmeticContext_initial_frontiers {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ []) :
    (keyArithmeticContext hexists).initialState.frontier = 1 ∧
      (keyArithmeticContext hexists).initialState.analyticFrontier = 3 / 2 := by
  exact ArithmeticTreeState.initialState_frontiers_of_sentinel_eq_one
    (keyArithmeticContext hexists) rfl

/-- The logarithmic root denominator in the common key context is `log 3`. -/
theorem keyArithmeticContext_initial_log_frontier {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ []) :
    Real.log
        (2 * (keyArithmeticContext hexists).initialState.analyticFrontier) =
      Real.log 3 := by
  exact ArithmeticTreeState.log_two_mul_analyticFrontier_of_word_eq_nil
    (keyArithmeticContext hexists).initialState
    (keyArithmeticContext hexists).initialState_word

/-- The common context does not depend on the proof used to establish that
the exact fiber has a nonempty terminal. -/
theorem keyArithmeticContext_eq {key : DecoratedRootKey}
    (hexists₁ hexists₂ : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ []) :
    keyArithmeticContext hexists₁ = keyArithmeticContext hexists₂ := by
  apply arithmeticTreeContext_ext
  · rfl
  · rfl

/-- Every terminal-level context agrees with the common key-level context. -/
theorem arithmeticContext_eq_keyArithmeticContext
    {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ []) :
    terminal.arithmeticContext hword = keyArithmeticContext hexists := by
  apply arithmeticTreeContext_ext
  · rfl
  · rfl

/-- A proper prefix state built directly in the common key-level context. -/
def properPrefixStateInKeyContext {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (_hword : terminal.word ≠ [])
    (pre : List Nat) (hprefix : pre <+: terminal.word)
    (hproper : pre ≠ terminal.word) :
    ArithmeticTreeState (keyArithmeticContext hexists) where
  word := pre
  current := key.value * pre.prod
  current_eq_root_mul_prod := rfl
  primeWord := terminal.word_isPrimeWord.of_isPrefix hprefix
  decoration_squarefree := terminal.prefix_prod_squarefree hprefix
  root_coprime_decoration := terminal.value_coprime_prefix_prod hprefix
  labels_le_frontier := labels_le_artificialFrontier
    (terminal.word_isPrimeWord.of_isPrefix hprefix)
  weird := by
    have hweird := canonicalDecoration_prefix_weird
      terminal.toTerminal.primitive terminal.toTerminal.nonPND
      (terminal.prefix_prod_dvd_decoration hprefix)
      (terminal.prefix_prod_lt_decoration hprefix hproper)
    rw [terminal.toTerminal.root_eq] at hweird
    exact hweird

@[simp]
theorem properPrefixStateInKeyContext_word {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (hprefix : pre <+: terminal.word)
    (hproper : pre ≠ terminal.word) :
    (properPrefixStateInKeyContext hexists terminal hword pre hprefix
      hproper).word = pre := rfl

@[simp]
theorem properPrefixStateInKeyContext_current {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (hprefix : pre <+: terminal.word)
    (hproper : pre ≠ terminal.word) :
    (properPrefixStateInKeyContext hexists terminal hword pre hprefix
      hproper).current = key.value * pre.prod := rfl

/-- Proper-prefix states constructed from different terminals agree whenever
the terminals share that prefix. -/
theorem properPrefixStateInKeyContext_eq_of_shared_prefix
    {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (left right : CanonicalRootFiber key)
    (hleftWord : left.word ≠ []) (hrightWord : right.word ≠ [])
    (pre : List Nat)
    (hleftPrefix : pre <+: left.word) (hleftProper : pre ≠ left.word)
    (hrightPrefix : pre <+: right.word) (hrightProper : pre ≠ right.word) :
    properPrefixStateInKeyContext hexists left hleftWord pre hleftPrefix
        hleftProper =
      properPrefixStateInKeyContext hexists right hrightWord pre hrightPrefix
        hrightProper := by
  rfl

/-! ## One-label prefix compatibility -/

/-- If appending one label remains a prefix, the word before that label is a
proper prefix. -/
theorem ne_word_of_append_singleton_isPrefix {key : DecoratedRootKey}
    (terminal : CanonicalRootFiber key) (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word) : pre ≠ terminal.word := by
  intro heq
  have hlength := hnext.length_le
  rw [List.length_append, List.length_singleton, heq] at hlength
  omega

/-- The frontier of a word lies strictly below a prime label that can be
appended while preserving the increasing prime-word invariant. -/
theorem artificialFrontier_lt_of_primeWord_append
    {pre : List Nat} {p : Nat}
    (hword : IsPrimeWordAbove 1 (pre ++ [p])) :
    artificialFrontier 1 pre < p := by
  induction pre using List.reverseRecOn with
  | nil =>
      simpa using (hword.2 p (by simp)).1
  | append_singleton init q _ =>
      rw [artificialFrontier_append_singleton]
      have hpairwise := hword.1
      rw [List.pairwise_append] at hpairwise
      exact hpairwise.2.2 q (by simp) p (by simp)

/-- The common-context state immediately before one terminal-word label. -/
def stateBeforeNextLabel {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word) :
    ArithmeticTreeState (keyArithmeticContext hexists) :=
  properPrefixStateInKeyContext hexists terminal hword pre
    ((pre.prefix_append [p]).trans hnext)
    (terminal.ne_word_of_append_singleton_isPrefix pre p hnext)

@[simp]
theorem stateBeforeNextLabel_word {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word) :
    (stateBeforeNextLabel hexists terminal hword pre p hnext).word = pre :=
  rfl

@[simp]
theorem stateBeforeNextLabel_current {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word) :
    (stateBeforeNextLabel hexists terminal hword pre p hnext).current =
      key.value * pre.prod := rfl

/-- The next label on a canonical terminal word is eligible at the preceding
common-context arithmetic state. -/
theorem eligibleChildPrime_nextLabel {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word) :
    (stateBeforeNextLabel hexists terminal hword pre p hnext).EligibleChildPrime p := by
  have hnextWord : IsPrimeWordAbove 1 (pre ++ [p]) :=
    terminal.word_isPrimeWord.of_isPrefix hnext
  have hpDvdNext : p ∣ (pre ++ [p]).prod := by
    simp [List.prod_append]
  have hpDvdDecoration : p ∣ terminal.toTerminal.decoration :=
    hpDvdNext.trans (terminal.prefix_prod_dvd_decoration hnext)
  have hrootCoprime : key.value.Coprime p :=
    terminal.value_coprime_decoration.coprime_dvd_right hpDvdDecoration
  have hprefixCoprime : pre.prod.Coprime p := by
    apply Nat.coprime_of_squarefree_mul
    have hsquarefree := terminal.prefix_prod_squarefree hnext
    simpa [List.prod_append] using hsquarefree
  constructor
  · exact (hnextWord.2 p (by simp)).2
  · change artificialFrontier 1 pre < p
    exact artificialFrontier_lt_of_primeWord_append hnextWord
  · change (key.value * pre.prod).Coprime p
    rw [Nat.coprime_mul_iff_left]
    exact ⟨hrootCoprime, hprefixCoprime⟩

/-- When the next label completes the terminal word, the exact transition is
a semiperfect candidate hit. -/
theorem candidateHit_nextLabel_of_eq_word {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word)
    (hterminal : pre ++ [p] = terminal.word) :
    (stateBeforeNextLabel hexists terminal hword pre p hnext).CandidateHit p := by
  let state := stateBeforeNextLabel hexists terminal hword pre p hnext
  have hp : state.EligibleChildPrime p :=
    eligibleChildPrime_nextLabel hexists terminal hword pre p hnext
  apply (state.semiperfect_mul_iff_candidateHit hp).mp
  have hcurrent : state.current * p = terminal.1.1 := by
    calc
      state.current * p = (key.value * pre.prod) * p := by
        rw [stateBeforeNextLabel_current]
      _ = key.value * (pre ++ [p]).prod := by
        simp [List.prod_append, Nat.mul_assoc]
      _ = key.value * terminal.word.prod := by rw [hterminal]
      _ = terminal.1.1 := terminal.terminalCurrent_eq_endpoint
  rw [hcurrent]
  exact terminal.toTerminal.primitive.1

/-- The terminal-completing label lies in the candidate threshold range. -/
theorem isCandidatePrime_nextLabel_of_eq_word {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word)
    (hterminal : pre ++ [p] = terminal.word) :
    (stateBeforeNextLabel hexists terminal hword pre p hnext).IsCandidatePrime p :=
  ArithmeticTreeState.candidateHit_isCandidatePrime
    (stateBeforeNextLabel hexists terminal hword pre p hnext)
    (candidateHit_nextLabel_of_eq_word hexists terminal hword pre p hnext
      hterminal)

/-- The terminal-completing candidate charge has the uniform positive lower
bound supplied by the matched prime-estimate package. -/
theorem candidateTerminalLower_le_nextLabelCharge
    (pkg : PrimeEstimatePackage)
    (hmatch : pkg.MatchesFinitePrimeFunctions)
    {K : Real} {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word)
    (hterminal : pre ++ [p] = terminal.word) (hKH : pkg.H < K) :
    candidateTerminalLower pkg <=
      ArithmeticTreeState.candidateChildCharge K
        (stateBeforeNextLabel hexists terminal hword pre p hnext) p := by
  let state := stateBeforeNextLabel hexists terminal hword pre p hnext
  have hp : state.EligibleChildPrime p :=
    eligibleChildPrime_nextLabel hexists terminal hword pre p hnext
  have hcandidate : state.IsCandidatePrime p :=
    isCandidatePrime_nextLabel_of_eq_word hexists terminal hword pre p hnext
      hterminal
  exact state.candidateTerminalLower_le_candidateChildCharge pkg hmatch
    hp.prime hcandidate hKH

/-- The common-context state at the next prefix, provided that this next
prefix is still proper. -/
def stateAfterNextLabel {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word)
    (hnextProper : pre ++ [p] ≠ terminal.word) :
    ArithmeticTreeState (keyArithmeticContext hexists) :=
  properPrefixStateInKeyContext hexists terminal hword (pre ++ [p])
    hnext hnextProper

/-- Arithmetic tree states with equal word and current data are equal. All
remaining fields are propositions. -/
theorem arithmeticTreeState_ext {ctx : ArithmeticTreeContext}
    (left right : ArithmeticTreeState ctx)
    (hword : left.word = right.word)
    (hcurrent : left.current = right.current) : left = right := by
  cases left with
  | mk leftWord leftCurrent leftEquation leftPrimeWord leftSquarefree
      leftCoprime leftFrontier leftWeird =>
      cases right with
      | mk rightWord rightCurrent rightEquation rightPrimeWord rightSquarefree
          rightCoprime rightFrontier rightWeird =>
          simp only at hword hcurrent
          subst rightWord
          subst rightCurrent
          rfl

/-- If the enlarged prefix is still proper, its weirdness proof has exactly
the multiplication form required by `extendWithWeird`. -/
theorem stateBeforeNextLabel_mul_weird {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word)
    (hnextProper : pre ++ [p] ≠ terminal.word) :
    Weird ((stateBeforeNextLabel hexists terminal hword pre p hnext).current * p) := by
  have hafter :=
    (stateAfterNextLabel hexists terminal hword pre p hnext hnextProper).weird
  change Weird (key.value * pre.prod * p)
  change Weird (key.value * (pre ++ [p]).prod) at hafter
  simpa [List.prod_append, Nat.mul_assoc] using hafter

/-- Extending by a next label whose enlarged prefix is still proper gives
exactly the canonical state at that enlarged prefix. -/
theorem extendWithWeird_eq_stateAfterNextLabel {key : DecoratedRootKey}
    (hexists : ∃ terminal : CanonicalRootFiber key,
      terminal.word ≠ [])
    (terminal : CanonicalRootFiber key) (hword : terminal.word ≠ [])
    (pre : List Nat) (p : Nat)
    (hnext : pre ++ [p] <+: terminal.word)
    (hnextProper : pre ++ [p] ≠ terminal.word) :
    let before := stateBeforeNextLabel hexists terminal hword pre p hnext
    let after := stateAfterNextLabel hexists terminal hword pre p hnext
      hnextProper
    let hp := eligibleChildPrime_nextLabel hexists terminal hword pre p hnext
    let hchild := stateBeforeNextLabel_mul_weird hexists terminal hword pre p
      hnext hnextProper
    before.extendWithWeird p hp hchild = after := by
  dsimp only
  apply arithmeticTreeState_ext
  · rfl
  · simp only [ArithmeticTreeState.extendWithWeird_current,
      stateBeforeNextLabel_current,
      properPrefixStateInKeyContext_current, stateAfterNextLabel,
      List.prod_append, List.prod_singleton]
    exact Nat.mul_assoc key.value pre.prod p

end CanonicalRootFiber

end

end LeanProofs.E469.Main
