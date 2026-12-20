import LeanProofs.OCP.OddPerfectGroups.Statements
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! Sanity lemmas and non-vacuity witnesses for odd-perfect-groups.

* `h` at prime squares and fourth powers; `Phi`, `largestPrimeFactor` evaluated at small arguments.
* `theorem_1_near_miss`: for each column `(P, H)` of Theorem 1 the integer `N = P` is odd, `> 1`, and has
  every prime divisor `≥ P`, yet `h(P) = 0 < H`; so the perfectness hypothesis is what carries the theorem.
  `sigma_six`: `σ(6) = 12`, so `σ(N) = 2N` alone is satisfiable. Whether all hypotheses hold together is the
  open existence question for odd perfect numbers.
* `lemma_2_nonvacuous`: for each column, `100003` is a label larger than `K` and `1073741831` is a singleton
  larger than `K` (it is prime, `≡ 2 (mod 3)` and `≥ X`).
* `lemma_3_nonvacuous`: `D = 7`, `x = 2`, `z = 653`, `u = 1`, `v = 247` (`Φ(2) = 7`, `Φ(653) = 7 · 247²`).
-/

namespace LeanProofs.OCP.OddPerfectGroups

open ArithmeticFunction

theorem h_prime_pow_four {p : ℕ} (hp : p.Prime) : h (p ^ 4) = 1 := by
  unfold h
  rw [Nat.primeFactors_prime_pow (by norm_num) hp, Finset.filter_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]
  simp [show Even 4 by decide]

theorem h_prime_sq {p : ℕ} (hp : p.Prime) : h (p ^ 2) = 0 := by
  unfold h
  rw [Nat.primeFactors_prime_pow (by norm_num) hp, Finset.filter_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]
  simp

theorem phi_314 : Phi 314 = 98911 := by decide

theorem phi_11 : Phi 11 = 7 * 19 := by decide

theorem largestPrimeFactor_133 : largestPrimeFactor 133 = 19 := by
  have : (133 : ℕ).primeFactors = {7, 19} := by
    rw [show (133 : ℕ) = 7 * 19 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    decide
  unfold largestPrimeFactor; rw [this]; decide

theorem sigma_six : sigma 1 6 = 2 * 6 := by decide

theorem h_prime {p : ℕ} (hp : p.Prime) : h p = 0 := by
  unfold h
  rw [Nat.Prime.primeFactors hp, Finset.filter_singleton, hp.factorization, Finsupp.single_eq_same]
  simp

theorem theorem_1_near_miss : ∀ PH ∈ table, Odd PH.1 ∧ 1 < PH.1 ∧
    (∀ p : ℕ, p.Prime → p ∣ PH.1 → PH.1 ≤ p) ∧ h PH.1 < PH.2 := by
  intro PH hPH
  have hprime : PH.1.Prime := by
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hPH
    rcases hPH with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨hprime.odd_of_ne_two ?_, hprime.one_lt, fun p hp hd => ?_, ?_⟩
  · simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hPH
    rcases hPH with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hprime).1 hd).symm
  · rw [h_prime hprime]
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hPH
    rcases hPH with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
theorem prime_1073741831 : Nat.Prime 1073741831 := by norm_num

theorem lemma_2_nonvacuous : ∀ PH ∈ table,
    (IsLabel PH.1 100003 ∧ K < 100003) ∧ (IsSingleton PH.1 1073741831 ∧ K < 1073741831) := by
  intro PH hPH
  have hP : PH.1 ≤ 23 := by
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hPH
    rcases hPH with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpr : Nat.Prime 1073741831 := prime_1073741831
  refine ⟨⟨⟨by norm_num, by omega, by norm_num⟩, by norm_num [K]⟩, ⟨⟨hpr, by omega, ?_, ?_⟩, by norm_num [K]⟩⟩
  · rintro ⟨-, -, h3⟩; norm_num at h3
  · rintro ⟨-, -, -, hX, -⟩; unfold X at hX; norm_num at hX

theorem lemma_3_nonvacuous : 7 ≤ 7 ∧ Odd 7 ∧ 0 < 2 ∧ 2 < 653 ∧ Phi 2 = 7 * 1 ^ 2 ∧ Phi 653 = 7 * 247 ^ 2 := by
  refine ⟨le_rfl, by decide, by decide, by decide, by decide, by decide⟩

end LeanProofs.OCP.OddPerfectGroups
