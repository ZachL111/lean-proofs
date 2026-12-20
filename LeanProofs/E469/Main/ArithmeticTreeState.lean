-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ArithmeticTreeState.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.GapTransition
import LeanProofs.E469.Main.PrimeWords
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Arithmetic prime-word states

This module defines the arithmetic state carried by the prime-word tree. A
context fixes a weird root and an artificial sentinel. Each state records the
increasing prime word, its product identity, the squarefree and coprimality
invariants, its artificial frontier, and the current weirdness proof.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- Fixed arithmetic data shared by every node of one prime-word tree. -/
structure ArithmeticTreeContext where
  root : Nat
  root_weird : Weird root
  sentinel : Nat

/-- The artificial frontier is the sentinel at the root and the last prime
label at every nonroot node. -/
def artificialFrontier (sentinel : Nat) (word : List Nat) : Nat :=
  word.getLastD sentinel

@[simp]
theorem artificialFrontier_nil (sentinel : Nat) :
    artificialFrontier sentinel [] = sentinel := by
  rfl

@[simp]
theorem artificialFrontier_append_singleton
    (sentinel p : Nat) (word : List Nat) :
    artificialFrontier sentinel (word ++ [p]) = p := by
  simp [artificialFrontier]

/-- The frontier is exactly the sentinel or the last label of the word. -/
theorem artificialFrontier_eq_sentinel_or_last
    (sentinel : Nat) (word : List Nat) :
    (word = [] ∧ artificialFrontier sentinel word = sentinel) ∨
      ∃ pre p, word = pre ++ [p] ∧ artificialFrontier sentinel word = p := by
  induction word using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | append_singleton pre p _ =>
      exact Or.inr ⟨pre, p, rfl, artificialFrontier_append_singleton _ _ _⟩

/-- A node of the arithmetic prime-word tree. -/
structure ArithmeticTreeState (ctx : ArithmeticTreeContext) where
  word : List Nat
  current : Nat
  current_eq_root_mul_prod : current = ctx.root * word.prod
  primeWord : IsPrimeWordAbove ctx.sentinel word
  decoration_squarefree : Squarefree word.prod
  root_coprime_decoration : ctx.root.Coprime word.prod
  labels_le_frontier :
    ∀ q ∈ word, q ≤ artificialFrontier ctx.sentinel word
  weird : Weird current

namespace ArithmeticTreeContext

/-- The fixed root is positive. -/
theorem root_pos (ctx : ArithmeticTreeContext) : 0 < ctx.root :=
  ctx.root_weird.1.1

/-- The initial arithmetic state. -/
def initialState (ctx : ArithmeticTreeContext) : ArithmeticTreeState ctx where
  word := []
  current := ctx.root
  current_eq_root_mul_prod := by simp
  primeWord := isPrimeWordAbove_nil ctx.sentinel
  decoration_squarefree := by simp
  root_coprime_decoration := by simp
  labels_le_frontier := by simp
  weird := ctx.root_weird

@[simp]
theorem initialState_word (ctx : ArithmeticTreeContext) :
    ctx.initialState.word = [] := rfl

@[simp]
theorem initialState_current (ctx : ArithmeticTreeContext) :
    ctx.initialState.current = ctx.root := rfl

@[simp]
theorem initialState_frontier (ctx : ArithmeticTreeContext) :
    artificialFrontier ctx.sentinel ctx.initialState.word = ctx.sentinel := rfl

end ArithmeticTreeContext

namespace ArithmeticTreeState

variable {ctx : ArithmeticTreeContext}

/-- The artificial frontier attached to a state. -/
def frontier (state : ArithmeticTreeState ctx) : Nat :=
  artificialFrontier ctx.sentinel state.word

/-- Every state frontier is the sentinel or the last prime label. -/
theorem frontier_eq_sentinel_or_last (state : ArithmeticTreeState ctx) :
    (state.word = [] ∧ state.frontier = ctx.sentinel) ∨
      ∃ pre p, state.word = pre ++ [p] ∧ state.frontier = p := by
  exact artificialFrontier_eq_sentinel_or_last ctx.sentinel state.word

/-- The sentinel is at most the artificial frontier. -/
theorem sentinel_le_frontier (state : ArithmeticTreeState ctx) :
    ctx.sentinel ≤ state.frontier := by
  rcases state.frontier_eq_sentinel_or_last with hroot | ⟨pre, p, hword, hfrontier⟩
  · simp [hroot.2]
  · have hpMem : p ∈ state.word := by simp [hword]
    exact (state.primeWord.2 p hpMem).1.le.trans_eq hfrontier.symm

/-- The root divides the current integer. -/
theorem root_dvd_current (state : ArithmeticTreeState ctx) :
    ctx.root ∣ state.current := by
  rw [state.current_eq_root_mul_prod]
  exact Nat.dvd_mul_right _ _

/-- The decoration product divides the current integer. -/
theorem decoration_dvd_current (state : ArithmeticTreeState ctx) :
    state.word.prod ∣ state.current := by
  rw [state.current_eq_root_mul_prod]
  exact Nat.dvd_mul_left _ _

/-- The current integer is positive. -/
theorem current_pos (state : ArithmeticTreeState ctx) : 0 < state.current :=
  state.weird.1.1

/-- Eligibility for a child label. Coprimality with the current integer
simultaneously keeps the prime new and preserves the root-decoration split. -/
structure EligibleChildPrime (state : ArithmeticTreeState ctx) (p : Nat) : Prop where
  prime : p.Prime
  frontier_lt : state.frontier < p
  coprime_current : state.current.Coprime p

/-- Eligibility implies that the new prime is coprime to the old decoration. -/
theorem EligibleChildPrime.coprime_decoration
    {state : ArithmeticTreeState ctx} {p : Nat}
    (hp : state.EligibleChildPrime p) :
    state.word.prod.Coprime p :=
  Nat.Coprime.of_dvd_left state.decoration_dvd_current hp.coprime_current

/-- Eligibility implies that the new prime is coprime to the fixed root. -/
theorem EligibleChildPrime.coprime_root
    {state : ArithmeticTreeState ctx} {p : Nat}
    (hp : state.EligibleChildPrime p) :
    ctx.root.Coprime p :=
  Nat.Coprime.of_dvd_left state.root_dvd_current hp.coprime_current

/-- Eligibility implies that the new label lies above the sentinel. -/
theorem EligibleChildPrime.sentinel_lt
    {state : ArithmeticTreeState ctx} {p : Nat}
    (hp : state.EligibleChildPrime p) : ctx.sentinel < p :=
  state.sentinel_le_frontier.trans_lt hp.frontier_lt

/-- Adapter to the smaller arithmetic state used by `PrimeWords`. -/
def toArithmeticState (state : ArithmeticTreeState ctx) : ArithmeticState where
  n := state.current
  weird := state.weird
  frontier := state.frontier

/-- The two eligibility predicates agree for prime labels. -/
theorem eligibleChildPrime_iff_toArithmeticState
    (state : ArithmeticTreeState ctx) (p : Nat) :
    state.EligibleChildPrime p ↔ state.toArithmeticState.EligiblePrime p := by
  constructor
  · intro hp
    exact ⟨hp.prime, hp.frontier_lt,
      hp.prime.coprime_iff_not_dvd.mp hp.coprime_current.symm⟩
  · rintro ⟨hp, hfrontier, hnew⟩
    exact ⟨hp, hfrontier, (hp.coprime_iff_not_dvd.mpr hnew).symm⟩

/-- Appending an eligible label preserves the increasing prime-word
invariant. -/
theorem primeWord_append_of_eligible (state : ArithmeticTreeState ctx)
    {p : Nat} (hp : state.EligibleChildPrime p) :
    IsPrimeWordAbove ctx.sentinel (state.word ++ [p]) := by
  constructor
  · rw [List.pairwise_append]
    refine ⟨state.primeWord.1, by simp, ?_⟩
    intro q hq r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact (state.labels_le_frontier q hq).trans_lt hp.frontier_lt
  · intro q hq
    rcases List.mem_append.mp hq with hqOld | hqNew
    · exact state.primeWord.2 q hqOld
    · simp only [List.mem_singleton] at hqNew
      subst q
      exact ⟨hp.sentinel_lt, hp.prime⟩

/-- Appending an eligible prime preserves squarefreeness of the decoration. -/
theorem squarefree_prod_append_of_eligible
    (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) :
    Squarefree (state.word ++ [p]).prod := by
  rw [List.prod_append]
  simp only [List.prod_singleton]
  exact (Nat.squarefree_mul hp.coprime_decoration).mpr
    ⟨state.decoration_squarefree, hp.prime.squarefree⟩

/-- Appending an eligible prime preserves coprimality of the root and the
decoration. -/
theorem root_coprime_prod_append_of_eligible
    (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) :
    ctx.root.Coprime (state.word ++ [p]).prod := by
  rw [List.prod_append]
  simp only [List.prod_singleton, Nat.coprime_mul_iff_right]
  exact ⟨state.root_coprime_decoration, hp.coprime_root⟩

/-- Every label in the extended word is at most its new frontier. -/
theorem labels_le_frontier_append_of_eligible
    (state : ArithmeticTreeState ctx) {p q : Nat}
    (hp : state.EligibleChildPrime p) (hq : q ∈ state.word ++ [p]) :
    q ≤ artificialFrontier ctx.sentinel (state.word ++ [p]) := by
  rw [artificialFrontier_append_singleton]
  rcases List.mem_append.mp hq with hqOld | hqNew
  · exact (state.labels_le_frontier q hqOld).trans hp.frontier_lt.le
  · simp only [List.mem_singleton] at hqNew
    exact hqNew.le

/-- General state extension once arithmetic has established that the child
remains weird. -/
def extendWithWeird (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hchild : Weird (state.current * p)) :
    ArithmeticTreeState ctx where
  word := state.word ++ [p]
  current := state.current * p
  current_eq_root_mul_prod := by
    rw [state.current_eq_root_mul_prod, List.prod_append]
    simp
    ring
  primeWord := state.primeWord_append_of_eligible hp
  decoration_squarefree := state.squarefree_prod_append_of_eligible hp
  root_coprime_decoration := state.root_coprime_prod_append_of_eligible hp
  labels_le_frontier := fun _ hq =>
    state.labels_le_frontier_append_of_eligible hp hq
  weird := hchild

@[simp]
theorem extendWithWeird_word (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hchild : Weird (state.current * p)) :
    (state.extendWithWeird p hp hchild).word = state.word ++ [p] := rfl

@[simp]
theorem extendWithWeird_current (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hchild : Weird (state.current * p)) :
    (state.extendWithWeird p hp hchild).current = state.current * p := rfl

@[simp]
theorem extendWithWeird_frontier (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hchild : Weird (state.current * p)) :
    (state.extendWithWeird p hp hchild).frontier = p := by
  exact artificialFrontier_append_singleton _ _ _

/-! ## Candidate hits and misses -/

/-- A candidate hit is the subset-sum event in equation (2.1). -/
def CandidateHit (state : ArithmeticTreeState ctx) (p : Nat) : Prop :=
  ∃ t ∈ candidateGaps state.current,
    p * t ∈ state.current.divisors.subsetSum

/-- A candidate miss is the complementary event. -/
def CandidateMiss (state : ArithmeticTreeState ctx) (p : Nat) : Prop :=
  ¬state.CandidateHit p

/-- An eligible prime extension is semiperfect exactly at a candidate hit. -/
theorem semiperfect_mul_iff_candidateHit (state : ArithmeticTreeState ctx)
    {p : Nat} (hp : state.EligibleChildPrime p) :
    Semiperfect (state.current * p) ↔ state.CandidateHit p := by
  exact semiperfect_mul_prime_iff_candidate_hit state.weird hp.prime
    hp.coprime_current

/-- Because every eligible child is abundant, it is weird exactly at a
candidate miss. -/
theorem weird_mul_iff_candidateMiss (state : ArithmeticTreeState ctx)
    {p : Nat} (hp : state.EligibleChildPrime p) :
    Weird (state.current * p) ↔ state.CandidateMiss p := by
  constructor
  · intro hweird hhit
    exact hweird.2 ((state.semiperfect_mul_iff_candidateHit hp).mpr hhit)
  · intro hmiss
    refine ⟨abundant_mul_prime state.weird.1 hp.prime hp.coprime_current, ?_⟩
    intro hsemi
    exact hmiss ((state.semiperfect_mul_iff_candidateHit hp).mp hsemi)

/-- Every eligible child is classified as a semiperfect hit or a weird miss. -/
theorem semiperfect_or_weird_child (state : ArithmeticTreeState ctx)
    {p : Nat} (hp : state.EligibleChildPrime p) :
    Semiperfect (state.current * p) ∨ Weird (state.current * p) := by
  by_cases hhit : state.CandidateHit p
  · exact Or.inl ((state.semiperfect_mul_iff_candidateHit hp).mpr hhit)
  · exact Or.inr ((state.weird_mul_iff_candidateMiss hp).mpr hhit)

/-- A candidate miss produces another arithmetic tree state. -/
def candidateMissChild (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hmiss : state.CandidateMiss p) :
    ArithmeticTreeState ctx :=
  state.extendWithWeird p hp ((state.weird_mul_iff_candidateMiss hp).mpr hmiss)

/-! ## Forced extensions -/

/-- Integral forced-mode condition for a prime extension. -/
def IsForcedPrime (state : ArithmeticTreeState ctx) (p : Nat) : Prop :=
  sigma state.current < p * leastGap state.current

/-- Rational form of the forced-mode condition. -/
theorem isForcedPrime_iff_tau_lt (state : ArithmeticTreeState ctx) (p : Nat) :
    state.IsForcedPrime p ↔ tau state.current < (p : Rat) := by
  exact (tau_lt_prime_iff_sigma_lt_mul_leastGap state.weird).symm

/-- A forced eligible child is weird. -/
theorem weird_forced_child (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    Weird (state.current * p) :=
  weird_mul_prime_of_sigma_lt_mul_leastGap state.weird hp.prime
    hp.coprime_current hforced

/-- A forced eligible prime produces a fully validated arithmetic state. -/
def forcedChild (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    ArithmeticTreeState ctx :=
  state.extendWithWeird p hp (state.weird_forced_child hp hforced)

@[simp]
theorem forcedChild_word (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    (state.forcedChild p hp hforced).word = state.word ++ [p] := rfl

@[simp]
theorem forcedChild_current (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    (state.forcedChild p hp hforced).current = state.current * p := rfl

@[simp]
theorem forcedChild_frontier (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    (state.forcedChild p hp hforced).frontier = p := by
  exact artificialFrontier_append_singleton _ _ _

/-- Exact divisor-sum recurrence at a forced child. -/
theorem sigma_forcedChild (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    sigma (state.forcedChild p hp hforced).current =
      sigma state.current * (p + 1) := by
  rw [forcedChild_current]
  exact sigma_mul_prime hp.prime hp.coprime_current

/-- Exact least-gap recurrence at a forced child. -/
theorem leastGap_forcedChild (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    leastGap (state.forcedChild p hp hforced).current =
      p * leastGap state.current - sigma state.current := by
  rw [forcedChild_current]
  exact leastGap_mul_prime_forced state.weird hp.prime hp.coprime_current
    hforced

/-- Exact rational threshold recurrence at a forced child. -/
theorem tau_forcedChild (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    tau (state.forcedChild p hp hforced).current =
      tau state.current * (p + 1 : Rat) / ((p : Rat) - tau state.current) := by
  rw [forcedChild_current]
  exact tau_mul_prime_forced state.weird hp.prime hp.coprime_current hforced

/-- Forced mode is a candidate miss. -/
theorem forcedPrime_candidateMiss (state : ArithmeticTreeState ctx) {p : Nat}
    (hp : state.EligibleChildPrime p) (hforced : state.IsForcedPrime p) :
    state.CandidateMiss p :=
  (state.weird_mul_iff_candidateMiss hp).mp
    (state.weird_forced_child hp hforced)

/-! ## Exact boundary adapters -/

/-- Candidate-mode integral condition for one eligible prime. -/
def IsCandidatePrime (state : ArithmeticTreeState ctx) (p : Nat) : Prop :=
  p * leastGap state.current ≤ sigma state.current

/-- A candidate hit necessarily lies in the integral candidate range. -/
theorem candidateHit_isCandidatePrime (state : ArithmeticTreeState ctx)
    {p : Nat} (hhit : state.CandidateHit p) : state.IsCandidatePrime p := by
  rcases hhit with ⟨t, ht, hpt⟩
  have hgap : leastGap state.current <= t :=
    leastGap_minimal state.weird.candidateGaps_nonempty ht
  have hmulle : p * leastGap state.current <= p * t :=
    Nat.mul_le_mul_left p hgap
  have hptle : p * t <= sigma state.current := by
    simpa [sigma_eq_sum_divisors] using subsetSum_mem_le_sum hpt
  exact hmulle.trans hptle

/-- Every prime lies in exactly one of the candidate and forced integral
ranges. -/
theorem candidatePrime_or_forcedPrime (state : ArithmeticTreeState ctx)
    (p : Nat) : state.IsCandidatePrime p ∨ state.IsForcedPrime p :=
  le_or_gt _ _

/-- Candidate mode in rational notation. -/
theorem isCandidatePrime_iff_le_tau
    (state : ArithmeticTreeState ctx) (p : Nat) :
    state.IsCandidatePrime p ↔ (p : Rat) ≤ tau state.current := by
  exact (prime_le_tau_iff_mul_le_sigma state.weird).symm

/-- If the artificial frontier has crossed the integral threshold, every
eligible next prime is forced. This is the arithmetic fact consumed by a
forced Bellman boundary. -/
theorem forced_of_sigma_le_frontier_mul_leastGap
    (state : ArithmeticTreeState ctx)
    (hthreshold : sigma state.current ≤
      state.frontier * leastGap state.current)
    {p : Nat} (hp : state.EligibleChildPrime p) :
    state.IsForcedPrime p := by
  have hgapPos := state.weird.leastGap_pos
  have hstrict : state.frontier * leastGap state.current <
      p * leastGap state.current :=
    Nat.mul_lt_mul_of_pos_right hp.frontier_lt hgapPos
  exact hthreshold.trans_lt hstrict

/-- Eligibility of every member of a finite child set. -/
def EligibleChildren (state : ArithmeticTreeState ctx)
    (children : Finset Nat) : Prop :=
  ∀ p ∈ children, state.EligibleChildPrime p

/-- An eligible finite child set contains only primes above the frontier. -/
theorem EligibleChildren.prime_and_frontier
    {state : ArithmeticTreeState ctx} {children : Finset Nat}
    (hchildren : state.EligibleChildren children) {p : Nat}
    (hp : p ∈ children) : p.Prime ∧ state.frontier < p := by
  exact ⟨(hchildren p hp).prime, (hchildren p hp).frontier_lt⟩

/-- Reciprocal-prime edge weights are nonnegative on eligible children. -/
theorem reciprocalPrimeEdgeWeight_nonneg_of_eligible
    (state : ArithmeticTreeState ctx) {p : Nat}
    (_hp : state.EligibleChildPrime p) :
    0 ≤ reciprocalPrimeEdgeWeight state.word p := by
  exact inv_nonneg.mpr (Nat.cast_nonneg p)

end ArithmeticTreeState

end

end LeanProofs.E469.Main
