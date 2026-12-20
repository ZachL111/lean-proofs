import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic


namespace LeanProofs.Common

/-- The arithmetic derivative `D(n) = ∑_{p ∣ n} v_p(n) · (n / p)`. -/
def arithDeriv (n : ℕ) : ℕ := n.factorization.sum fun p k => k * (n / p)

@[simp] theorem arithDeriv_zero : arithDeriv 0 = 0 := by simp [arithDeriv]

@[simp] theorem arithDeriv_one : arithDeriv 1 = 0 := by simp [arithDeriv]

theorem arithDeriv_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  simp [arithDeriv, hp.factorization, Finsupp.sum_single_index, Nat.div_self hp.pos]

/-- One half of the Leibniz rule: the contribution of the primes of `a` to `D(ab)`. -/
private theorem half (a b : ℕ) :
    (a.factorization.sum fun p k => k * (a * b / p)) = b * arithDeriv a := by
  unfold arithDeriv Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors (by simpa using hp)
  simp only; rw [Nat.mul_comm a b, Nat.mul_div_assoc b hpa, Nat.mul_left_comm]

/-- The Leibniz rule `D(ab) = a D(b) + b D(a)`. -/
theorem arithDeriv_mul (a b : ℕ) : arithDeriv (a * b) = a * arithDeriv b + b * arithDeriv a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have e : arithDeriv (a * b) = (a.factorization + b.factorization).sum fun p k => k * (a * b / p) := by
    rw [arithDeriv, Nat.factorization_mul (by omega) (by omega)]
  rw [e, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Nat.add_mul _ _ _), half, Nat.mul_comm a b,
    half, Nat.add_comm]

end LeanProofs.Common
