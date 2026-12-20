import LeanProofs.Common.EntropyRV3

/-!
# Entropy of random variables: conditional laws and the tower property

Continuation of `EntropyRV.lean`, `EntropyRV2.lean`, `EntropyRV3.lean` (moved here unchanged from
`E142/ReplicaPermutation/Lemma68b1.lean`, where they were first proved for Lemma 6.8(b)).

* `pr_condP`: the law of `X` under `condP P Y y` is `P(X = x, Y = y) / P(Y = y)`.
* `tower_condP`: the tower property `E[E[g(X, Y) | Y]] = E[g(X, Y)]` for the conditional laws `condP`.
* `sum_congr_supp`: expectations agree when the integrands agree at the points of positive probability.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Entropy

section Tower

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

lemma pr_condP (X : Ω → β) (Y : Ω → γ) (x : β) (y : γ) :
    pr (condP P Y y) X x = pr P (fun ω => (X ω, Y ω)) (x, y) / pr P Y y := by
  unfold condP
  simp only [pr, sum_filter]
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h1 : X ω = x <;> by_cases h2 : Y ω = y <;> simp [h1, h2]

/-- The tower_condP property for the conditional laws `condP`. -/
lemma tower_condP [Fintype β] (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) (g : β → γ → ℝ) :
    ∑ ω, P ω * ∑ v, pr (condP P Y (Y ω)) X v * g v (Y ω) = ∑ ω, P ω * g (X ω) (Y ω) := by
  have h1 : ∀ ω, ∑ v, pr (condP P Y (Y ω)) X v * g v (Y ω) =
      ∑ ω', condP P Y (Y ω) ω' * g (X ω') (Y ω) := by
    intro ω
    unfold pr
    simp_rw [sum_filter, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ω' _ => ?_
    simp [ite_mul]
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  have h2 : ∀ ω, P ω * (condP P Y (Y ω) ω' * g (X ω') (Y ω)) =
      if Y ω = Y ω' then P ω * (P ω' / pr P Y (Y ω') * g (X ω') (Y ω')) else 0 := by
    intro ω
    unfold condP
    by_cases h : Y ω = Y ω'
    · rw [if_pos h.symm, if_pos h, h]
    · rw [if_neg (Ne.symm h), if_neg h]; ring
  simp_rw [h2]
  rw [← sum_filter, ← sum_mul]
  have h3 : ∑ ω ∈ univ.filter (fun ω => Y ω = Y ω'), P ω = pr P Y (Y ω') := rfl
  rw [h3]
  rcases (hP.1 ω').lt_or_eq with h | h
  · have hp := pr_pos hP Y h
    field_simp
  · rw [← h]; simp

lemma sum_congr_supp (hP : IsLaw P) (f g : Ω → ℝ) (h : ∀ ω, 0 < P ω → f ω = g ω) :
    ∑ ω, P ω * f ω = ∑ ω, P ω * g ω := by
  refine sum_congr rfl fun ω _ => ?_
  rcases (hP.1 ω).lt_or_eq with h' | h'
  · rw [h ω h']
  · rw [← h']; simp

end Tower

end LeanProofs.Entropy
