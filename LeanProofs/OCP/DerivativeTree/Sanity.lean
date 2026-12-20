import LeanProofs.OCP.DerivativeTree.Statements

/-! Sanity lemmas for the definitions of `Statements.lean` and a non-vacuity witness for Lemma 3. -/

namespace LeanProofs.OCP.DerivativeTree

open LeanProofs.Common
open scoped Classical

theorem arithDeriv_six : arithDeriv 6 = 5 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, arithDeriv_mul, arithDeriv_prime Nat.prime_two,
    arithDeriv_prime Nat.prime_three]

theorem arithDeriv_twelve : arithDeriv 12 = 16 := by
  rw [show (12 : ℕ) = 2 * 6 from rfl, arithDeriv_mul, arithDeriv_six, arithDeriv_prime Nat.prime_two]

/-- `D(pq) = p + q`, the step used in Corollary 5. -/
theorem arithDeriv_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : arithDeriv (p * q) = p + q := by
  rw [arithDeriv_mul, arithDeriv_prime hp, arithDeriv_prime hq]; ring

/-- `D(pqr) = pq + pr + qr`, the identity behind `K(n)`. -/
theorem arithDeriv_mul_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    arithDeriv (p * q * r) = p * q + p * r + q * r := by
  rw [arithDeriv_mul, arithDeriv_mul_primes hp hq, arithDeriv_prime hr]; ring

theorem eleven_mem_setA : 11 ∈ setA := by simp [setA]
theorem fifteen_mem_setA : 15 ∈ setA := by simp [setA]
theorem seven_not_mem_setA : 7 ∉ setA := by simp [setA]

/-- Lemma 3: its hypotheses are met (with a nonempty exceptional set). -/
theorem nonvacuous_lemma_3 :
    ∃ (K : ℕ → Finset ℕ) (w : ℕ → ℝ) (E : Set ℕ) (B : ℝ) (Bs : ℕ → Set ℕ),
      (∀ x y, x ≠ y → Disjoint (K x) (K y)) ∧ (∀ n, 0 ≤ w n) ∧ E.Nonempty ∧
      (∀ I : Finset ℕ, (↑I : Set ℕ) ⊆ E → ∑ n ∈ I, w n ≤ B) ∧ Bs 0 = E ∧
      (∀ j, Bs (j + 1) = E ∪ {n | 2 * w n ≤ ∑ m ∈ K n with m ∈ Bs j, w m}) := by
  classical
  refine ⟨fun _ => ∅, fun _ => 1, {0}, 1, fun _ => {0},
    by simp, by simp, by simp, ?_, by simp, ?_⟩
  · intro I hI
    have : I ⊆ {0} := fun x hx => by simpa using hI hx
    calc ∑ n ∈ I, (1 : ℝ) ≤ ∑ n ∈ ({0} : Finset ℕ), 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg this (by simp)
      _ = 1 := by simp
  · intro j; ext n; simp

end LeanProofs.OCP.DerivativeTree
