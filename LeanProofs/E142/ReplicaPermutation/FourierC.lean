import LeanProofs.E142.ReplicaPermutation.Hosts
import LeanProofs.Common.Fourier
import LeanProofs.Common.EntropyChain
import LeanProofs.Common.EntropySanity

/-!
# replica-permutation, Section 2.4: Fourier inversion and Parseval for complex functions; Gibbs for laws

`Common/Fourier.lean` has inversion and Parseval for real functions (`ft`). The local Bessel inequality
(Lemma 2.20) needs them for complex functions (`ftC`, `Hosts.lean`): `f(x) = ∑_χ f̂(χ) χ(x)` and
`𝔼 |f|² = ∑_χ |f̂(χ)|²` (dual sums with counting measure, l.1501). It also needs the variational log-sum
inequality (sec2-log-sum) (l.296) for a law: `H(q) + E_q log A ≤ log ∑ A`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis LeanProofs.Entropy

section

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Fourier inversion for complex functions. -/
theorem arp11_ftC_inversion (f : G → ℂ) (x : G) : f x = ∑ χ : AddChar G ℂ, ftC f χ * χ x := by
  unfold ftC
  calc f x = 𝔼 y, f y * ∑ χ : AddChar G ℂ, χ x * conj (χ y) := (expect_mul_sum_char f x).symm
    _ = 𝔼 y, ∑ χ : AddChar G ℂ, f y * conj (χ y) * χ x := by
        refine Finset.expect_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by ring
    _ = ∑ χ : AddChar G ℂ, 𝔼 y, f y * conj (χ y) * χ x := Finset.expect_sum_comm _ _ _
    _ = ∑ χ : AddChar G ℂ, (𝔼 y, f y * conj (χ y)) * χ x := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.expect_mul]

/-- Parseval for complex functions: `𝔼 |f|² = ∑_χ |f̂(χ)|²`. -/
theorem arp11_parsevalC (f : G → ℂ) : 𝔼 x, ‖f x‖ ^ 2 = ∑ χ : AddChar G ℂ, ‖ftC f χ‖ ^ 2 := by
  have h : ((𝔼 x, ‖f x‖ ^ 2 : ℝ) : ℂ) = ((∑ χ : AddChar G ℂ, ‖ftC f χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect, Complex.ofReal_sum]
    calc 𝔼 x, ((‖f x‖ ^ 2 : ℝ) : ℂ) = 𝔼 x, conj (f x) * f x := by
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [mul_comm (conj (f x)) (f x), Complex.mul_conj', Complex.ofReal_pow]
      _ = 𝔼 x, conj (f x) * ∑ χ : AddChar G ℂ, ftC f χ * χ x := by
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [← arp11_ftC_inversion]
      _ = 𝔼 x, ∑ χ : AddChar G ℂ, ftC f χ * (conj (f x) * χ x) := by
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun χ _ => by ring
      _ = ∑ χ : AddChar G ℂ, 𝔼 x, ftC f χ * (conj (f x) * χ x) := Finset.expect_sum_comm _ _ _
      _ = ∑ χ : AddChar G ℂ, ftC f χ * conj (ftC f χ) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [← Finset.mul_expect]
          have h1 : conj (ftC f χ) = 𝔼 x, conj (f x) * χ x := by
            unfold ftC
            rw [map_expect (starRingEnd ℂ)]
            refine Finset.expect_congr rfl fun x _ => ?_
            rw [map_mul, Complex.conj_conj]
          rw [h1]
      _ = ∑ χ : AddChar G ℂ, ((‖ftC f χ‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Complex.mul_conj', Complex.ofReal_pow]
  exact_mod_cast h

end

/-- The log-sum inequality (sec2-log-sum) for a law `q` and nonnegative weights `A`, positive on the support of
`q`: `H(q) + E_q log A ≤ log ∑ A`. -/
theorem arp11_gibbs {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsLaw q) {A : α → ℝ} (hA0 : ∀ t, 0 ≤ A t)
    (hApos : ∀ t, 0 < q t → 0 < A t) :
    entropy q + ∑ t, q t * Real.log (A t) ≤ Real.log (∑ t, A t) := by
  classical
  obtain ⟨t₀, ht₀⟩ : ∃ t, 0 < q t := by
    by_contra h
    have h' : ∀ t, q t ≤ 0 := fun t => not_lt.1 fun ht => h ⟨t, ht⟩
    have h2 : ∑ t, q t ≤ 0 := Finset.sum_nonpos fun t _ => h' t
    linarith [hq.2]
  have hS : 0 < ∑ t, A t :=
    lt_of_lt_of_le (hApos t₀ ht₀) (Finset.single_le_sum (fun t _ => hA0 t) (mem_univ t₀))
  have h := ent_le_of_gibbs' hq (fun ω => ω) (fun t => A t / ∑ s, A s)
    (fun b => div_nonneg (hA0 b) hS.le) (fun ω hω => div_pos (hApos ω hω) hS) univ
    (fun ω => mem_univ _)
    (le_of_eq (by
      show ∑ b, A b / ∑ s, A s = 1
      rw [← Finset.sum_div, div_self hS.ne']))
  rw [chain_ent_id] at h
  have h' : entropy q ≤ ∑ ω, q ω * -Real.log (A ω / ∑ s, A s) := h
  have h3 : ∀ ω, q ω * -Real.log (A ω / ∑ s, A s) =
      q ω * Real.log (∑ s, A s) - q ω * Real.log (A ω) := by
    intro ω
    rcases (hq.1 ω).lt_or_eq with hω | hω
    · rw [Real.log_div (hApos ω hω).ne' hS.ne']; ring
    · rw [← hω]; ring
  have h2 : ∑ ω, q ω * -Real.log (A ω / ∑ s, A s) =
      Real.log (∑ s, A s) - ∑ ω, q ω * Real.log (A ω) := by
    rw [Finset.sum_congr rfl fun ω _ => h3 ω, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
  linarith

end LeanProofs.E142.ReplicaPermutation
