import LeanProofs.OCP.DerivativeCollisions.Statements
import LeanProofs.OCP.DerivativeCollisions.Collision
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Sanity lemmas for the definitions of `Statements.lean` and non-vacuity witnesses for its hypotheses. -/

namespace LeanProofs.OCP.DerivativeCollisions

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- `LeibnizRule` is the predicate `Rule` of the ported file. -/
theorem leibnizRule_iff (D : ℕ → ℤ) : LeibnizRule D ↔ Rule D := Iff.rfl

/-- Under (1), `D(1) = 0`, as the paper notes. -/
theorem leibniz_one {D : ℕ → ℤ} (h : LeibnizRule D) : D 1 = 0 := one h

/-- `SupportedOn P c` agrees with Mathlib's `primeFactors` for `c ≠ 0`. -/
theorem supportedOn_iff {P : Finset ℕ} {c : ℕ} (hc : c ≠ 0) : SupportedOn P c ↔ c.primeFactors ⊆ P := by
  constructor
  · intro h p hp
    obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hp
    exact h p hp hd
  · intro h p hp hd
    exact h (Nat.mem_primeFactors.mpr ⟨hp, hd, hc⟩)

theorem supportedOn_8 : SupportedOn {2} 8 := by
  intro p hp hd
  have : p ∣ 2 ^ 3 := hd
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
  simp [this]

theorem not_supportedOn_6 : ¬ SupportedOn {2} 6 := fun h => by
  have := h 3 Nat.prime_three (by decide); simp at this

/-- The value group of the zero derivative is trivial. -/
theorem valueGroup_zero : valueGroup (fun _ => (0 : ℤ)) = ⊥ := by
  rw [valueGroup, AddSubgroup.closure_eq_bot_iff]
  rintro _ ⟨n, -, rfl⟩; rfl

/-- `D(n) = n Ω(n)`, the derivative with `D(p) = p` at every prime. -/
def omegaDeriv (n : ℕ) : ℤ := n * (Ω n : ℤ)

theorem omegaDeriv_rule : LeibnizRule omegaDeriv := by
  intro x y hx hy
  simp only [omegaDeriv, cardFactors_mul (by omega : x ≠ 0) (by omega : y ≠ 0)]
  push_cast; ring

theorem omegaDeriv_12 : omegaDeriv 12 = 36 := by
  have : (12 : ℕ) = 2 * (2 * 3) := rfl
  rw [omegaDeriv, this, cardFactors_mul (by decide) (by decide), cardFactors_mul (by decide) (by decide),
    cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]; rfl

theorem omegaDeriv_nonneg (n : ℕ) : 0 ≤ omegaDeriv n := by unfold omegaDeriv; positivity

theorem omegaDeriv_prime {p : ℕ} (hp : p.Prime) : omegaDeriv p = p := by
  simp [omegaDeriv, cardFactors_apply_prime hp]

/-- `D(n) = n (v₂(n) - v₃(n))`, a derivative taking both signs. -/
def signedDeriv (n : ℕ) : ℤ := n * ((n.factorization 2 : ℤ) - (n.factorization 3 : ℤ))

theorem signedDeriv_rule : LeibnizRule signedDeriv := by
  intro x y hx hy
  simp only [signedDeriv, Nat.factorization_mul (by omega : x ≠ 0) (by omega : y ≠ 0),
    Finsupp.add_apply]
  push_cast; ring

theorem signedDeriv_2 : signedDeriv 2 = 2 := by
  simp [signedDeriv, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]

theorem signedDeriv_3 : signedDeriv 3 = -3 := by
  simp [signedDeriv, Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]

/-! Non-vacuity witnesses. -/

/-- Theorem 1: its hypothesis is met by `n ↦ n Ω(n)`. -/
theorem nonvacuous_theorem_1 : ∃ D : ℕ → ℤ, LeibnizRule D := ⟨omegaDeriv, omegaDeriv_rule⟩

/-- Lemma 2: both its hypotheses and the extra hypothesis of its second part are met. -/
theorem nonvacuous_lemma_2 : ∃ D : ℕ → ℤ, LeibnizRule D ∧ ∃ s : ℕ, 0 < s ∧ 0 < D s ∧
    ∃ t : ℕ, 0 < t ∧ D t < 0 :=
  ⟨signedDeriv, signedDeriv_rule, 2, by decide, by rw [signedDeriv_2]; decide, 3, by decide,
    by rw [signedDeriv_3]; decide⟩

/-- Lemma 3: `D(n) = n Ω(n)`, `A = 2`, `B = 3`, `e = 1`. -/
theorem nonvacuous_lemma_3 : ∃ D : ℕ → ℤ, LeibnizRule D ∧ (∀ n : ℕ, 0 < n → 0 ≤ D n) ∧
    ∃ A B : ℕ, 1 < A ∧ A < B ∧ ∃ e : ℚ, 1 ≤ e ∧ (D A : ℚ) = A * e ∧ (D B : ℚ) = B * e :=
  ⟨omegaDeriv, omegaDeriv_rule, fun n _ => omegaDeriv_nonneg n, 2, 3, by decide, by decide, 1, le_rfl,
    by rw [omegaDeriv_prime Nat.prime_two]; simp, by rw [omegaDeriv_prime Nat.prime_three]; simp⟩

/-- Theorem 4: `D(n) = n Ω(n)`, `M = 6`. -/
theorem nonvacuous_theorem_4 : ∃ D : ℕ → ℤ, LeibnizRule D ∧ ∃ M : ℕ, 0 < M :=
  ⟨omegaDeriv, omegaDeriv_rule, 6, by decide⟩

end LeanProofs.OCP.DerivativeCollisions
