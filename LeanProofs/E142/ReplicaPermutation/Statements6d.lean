import LeanProofs.E142.ReplicaPermutation.Statements6b

/-!
# Statements of `replica-permutation` Section 6: Lemma 6.8 split into its parts

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.7484-7520. Only definitions and closed
`Prop`s. `Lemma_6_8_a` and `Lemma_6_8_b` are, word for word, the conjuncts (a) and (b) of `Lemma_6_8`
(`Statements6b.lean`), and `Lemma_6_8_c` is (c); `lemma_6_8_of_parts` (in `Lemma68a.lean`) shows that the three
together give `Lemma_6_8`. Reading choices: as in the header of `Statements6b.lean`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy Replica


def Lemma_6_8_a : Prop :=
  ∀ (l : ℕ) (V : Fin l → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (n : ℕ) [NeZero n],
    1 ≤ l → ∀ q : Word V → ℝ, IsLaw q → ∀ L : ℝ, 1 < L →
    (Real.log (n.factorial : ℝ) / Real.log L / n * expDefect n q -
        cent (coupling n q) partOf Vp / Real.log L ≤ gShuf n q L ∧
      ∀ s : ℝ, L ^ s ≤ (n : ℝ) →
        s * expDefect n q - cent (coupling n q) partOf Vp / Real.log L - l / Real.log L ≤ gShuf n q L)


def Lemma_6_8_b : Prop :=
  ∀ (l : ℕ) (V : Fin l → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (n : ℕ) [NeZero n],
    1 ≤ l → ∀ q : Word V → ℝ, IsLaw q → ∀ L : ℝ, 1 < L →
    ((∀ ω, 0 < coupling n q ω → AbsCont (qZ n q (Zc ω)) (RZ n (Zc ω))) ∧
      (∀ ω, 0 < coupling n q ω → ∀ D ∈ (partOf ω).parts, AbsCont (qDpi n q (partOf ω) D) (margD q D)) ∧
      0 ≤ cTC n q L ∧ 0 ≤ nKL n q L ∧
      eZ n q L - l / Real.log L ≤ gShuf n q L ∧
      eLogW n q L - ent (coupling n q) partOf / Real.log L + cTC n q L + nKL n q L - l / Real.log L ≤
        eZ n q L - l / Real.log L ∧
      eZ n q L = chainMI n q L ∧
      ∀ s : ℝ, L ^ s ≤ (n : ℝ) →
        (∀ π : Finpartition (univ : Finset (Fin l)),
          wPi n π ≤ (n : ℝ) ^ (-defect π) ∧ (n : ℝ) ^ (-defect π) ≤ L ^ (-(s * defect π))) ∧
        s * expDefect n q - ent (coupling n q) partOf / Real.log L + cTC n q L + nKL n q L -
          l / Real.log L ≤ gShuf n q L)

end LeanProofs.E142.ReplicaPermutation
