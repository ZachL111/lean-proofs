-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/SentinelFrontier.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ArithmeticTreeState

/-!
# Analytic and natural tree frontiers

The arithmetic tree stores a natural sentinel so that prime words and finite
prime scans remain discrete. The manuscript uses the analytic root frontier
`3 / 2`. This module keeps those roles separate: the analytic frontier is
`3 / 2` at the empty word and the cast natural frontier at every nonroot node.
-/

namespace LeanProofs.E469.Main

noncomputable section

namespace ArithmeticTreeState

variable {ctx : ArithmeticTreeContext}

/-- The real frontier used in analytic estimates. At the root it is `3 / 2`;
away from the root the natural frontier is the last prime in the word. -/
def analyticFrontier (state : ArithmeticTreeState ctx) : Real :=
  if state.word = [] then 3 / 2 else (state.frontier : Real)

/-- The analytic frontier at an empty word is the manuscript sentinel. -/
@[simp]
theorem analyticFrontier_of_word_eq_nil
    (state : ArithmeticTreeState ctx) (hword : state.word = []) :
    state.analyticFrontier = 3 / 2 := by
  simp [analyticFrontier, hword]

/-- Every nonroot analytic frontier is the cast natural frontier. -/
theorem analyticFrontier_eq_natCast_frontier
    (state : ArithmeticTreeState ctx) (hword : state.word ≠ []) :
    state.analyticFrontier = (state.frontier : Real) := by
  simp [analyticFrontier, hword]

/-- On a word displayed by its last label, the analytic frontier is the cast
of that label. -/
theorem analyticFrontier_eq_last_of_word_eq_append_singleton
    (state : ArithmeticTreeState ctx) {pre : List Nat} {p : Nat}
    (hword : state.word = pre ++ [p]) :
    state.analyticFrontier = (p : Real) := by
  have hnonempty : state.word ≠ [] := by
    simp [hword]
  rw [state.analyticFrontier_eq_natCast_frontier hnonempty]
  simp [frontier, hword]

/-- Extending a state moves its analytic frontier to the new prime label. -/
@[simp]
theorem analyticFrontier_extendWithWeird
    (state : ArithmeticTreeState ctx) (p : Nat)
    (hp : state.EligibleChildPrime p) (hchild : Weird (state.current * p)) :
    (state.extendWithWeird p hp hchild).analyticFrontier = (p : Real) := by
  apply analyticFrontier_eq_last_of_word_eq_append_singleton
  exact state.extendWithWeird_word p hp hchild

/-- At a nonroot node, the logarithmic frontier expression may use the cast
natural frontier without changing its value. -/
theorem log_two_mul_analyticFrontier_eq_natCast_frontier
    (state : ArithmeticTreeState ctx) (hword : state.word ≠ []) :
    Real.log (2 * state.analyticFrontier) =
      Real.log (2 * (state.frontier : Real)) := by
  rw [state.analyticFrontier_eq_natCast_frontier hword]

/-- At the root, twice the analytic frontier is exactly three. -/
theorem two_mul_analyticFrontier_of_word_eq_nil
    (state : ArithmeticTreeState ctx) (hword : state.word = []) :
    2 * state.analyticFrontier = 3 := by
  rw [state.analyticFrontier_of_word_eq_nil hword]
  norm_num

/-- The root logarithmic denominator is `log 3`. -/
theorem log_two_mul_analyticFrontier_of_word_eq_nil
    (state : ArithmeticTreeState ctx) (hword : state.word = []) :
    Real.log (2 * state.analyticFrontier) = Real.log 3 := by
  rw [state.two_mul_analyticFrontier_of_word_eq_nil hword]

/-- With the discrete sentinel fixed to one, casting the stored root frontier
produces one. This identity is deliberately separate from `analyticFrontier`. -/
theorem natCast_frontier_of_word_eq_nil_of_sentinel_eq_one
    (state : ArithmeticTreeState ctx) (hctx : ctx.sentinel = 1)
    (hword : state.word = []) :
    (state.frontier : Real) = 1 := by
  simp [frontier, hword, hctx]

/-- Casting the stored root sentinel would produce `log 2`, not the analytic
root expression `log 3`. -/
theorem log_two_mul_natCast_frontier_of_word_eq_nil_of_sentinel_eq_one
    (state : ArithmeticTreeState ctx) (hctx : ctx.sentinel = 1)
    (hword : state.word = []) :
    Real.log (2 * (state.frontier : Real)) = Real.log 2 := by
  rw [state.natCast_frontier_of_word_eq_nil_of_sentinel_eq_one hctx hword]
  norm_num

/-- The manuscript root frontier is not the cast discrete sentinel. -/
theorem analyticFrontier_ne_natCast_frontier_at_root
    (state : ArithmeticTreeState ctx) (hctx : ctx.sentinel = 1)
    (hword : state.word = []) :
    state.analyticFrontier ≠ (state.frontier : Real) := by
  rw [state.analyticFrontier_of_word_eq_nil hword]
  rw [state.natCast_frontier_of_word_eq_nil_of_sentinel_eq_one hctx hword]
  norm_num

/-- For prime labels and unit natural sentinel, the discrete and analytic
strict frontier conditions are equivalent. -/
theorem frontier_lt_iff_analyticFrontier_lt_of_prime
    (state : ArithmeticTreeState ctx) (hctx : ctx.sentinel = 1)
    {p : Nat} (hp : p.Prime) :
    state.frontier < p <-> state.analyticFrontier < (p : Real) := by
  by_cases hword : state.word = []
  · have hfrontier : state.frontier = 1 := by
      exact_mod_cast
        state.natCast_frontier_of_word_eq_nil_of_sentinel_eq_one hctx hword
    rw [hfrontier, state.analyticFrontier_of_word_eq_nil hword]
    constructor
    · intro _
      have hpTwo : (2 : Real) <= (p : Real) := by
        exact_mod_cast hp.two_le
      exact (by norm_num : (3 / 2 : Real) < 2).trans_le hpTwo
    · intro _
      exact hp.one_lt
  · rw [state.analyticFrontier_eq_natCast_frontier hword]
    norm_cast

/-- With unit natural sentinel, eligible children are exactly the prime labels
above the analytic frontier that are coprime to the current integer. -/
theorem eligibleChildPrime_iff_analyticFrontier
    (state : ArithmeticTreeState ctx) (hctx : ctx.sentinel = 1) (p : Nat) :
    state.EligibleChildPrime p <->
      p.Prime /\ state.analyticFrontier < (p : Real) /\
        state.current.Coprime p := by
  constructor
  · intro hp
    exact ⟨hp.prime,
      (state.frontier_lt_iff_analyticFrontier_lt_of_prime hctx hp.prime).mp
        hp.frontier_lt,
      hp.coprime_current⟩
  · rintro ⟨hp, hfrontier, hcoprime⟩
    exact ⟨hp,
      (state.frontier_lt_iff_analyticFrontier_lt_of_prime hctx hp).mpr
        hfrontier,
      hcoprime⟩

/-- The initial state's analytic frontier is the manuscript root frontier. -/
@[simp]
theorem analyticFrontier_initialState (ctx : ArithmeticTreeContext) :
    ctx.initialState.analyticFrontier = 3 / 2 := by
  apply analyticFrontier_of_word_eq_nil
  exact ctx.initialState_word

/-- Under the unit natural sentinel, the initial state records one while its
analytic frontier remains `3 / 2`. -/
theorem initialState_frontiers_of_sentinel_eq_one
    (ctx : ArithmeticTreeContext) (hctx : ctx.sentinel = 1) :
    ctx.initialState.frontier = 1 /\
      ctx.initialState.analyticFrontier = 3 / 2 := by
  constructor
  · simp [frontier, hctx]
  · exact analyticFrontier_initialState ctx

end ArithmeticTreeState

end

end LeanProofs.E469.Main
