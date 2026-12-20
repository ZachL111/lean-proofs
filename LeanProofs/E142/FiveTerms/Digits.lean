import LeanProofs.E142.FiveTerms.Statements
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# five-terms, Lemma 3: digit arithmetic

`x_j(n) = (n mod q^{j+1}) / q^{j+1}` and `V_j(n) = ⌊2n/q^j⌋ mod q` as in Section 3 of the paper.
-/

namespace LeanProofs.E142.FiveTerms

/-- The prefix `x_j(n) = (n mod q^{j+1}) / q^{j+1}` (a representative of `n / q^{j+1}` modulo one). -/
noncomputable def xj (q j n : ℕ) : ℝ := ((n % q ^ (j + 1) : ℕ) : ℝ) / ((q ^ (j + 1) : ℕ) : ℝ)

/-- `R_j(n) = 2n mod q^j`. -/
def Rj (q j n : ℕ) : ℕ := 2 * n % q ^ j

/-- `q^j V_j(n) = R_{j+1}(n) - R_j(n)` (as `R_{j+1} = R_j + q^j V_j`). -/
theorem Rj_succ (q j n : ℕ) : Rj q (j + 1) n = Rj q j n + q ^ j * V q j n := by
  unfold Rj V; exact Nat.mod_pow_succ

/-- `{2 x_j(n)} = R_{j+1}(n) / q^{j+1}`. -/
theorem fract_two_xj (q j n : ℕ) :
    Int.fract (2 * xj q j n) = (Rj q (j + 1) n : ℝ) / ((q ^ (j + 1) : ℕ) : ℝ) := by
  unfold xj Rj
  rw [← mul_div_assoc, show (2 : ℝ) * ((n % q ^ (j + 1) : ℕ) : ℝ) = ((2 * (n % q ^ (j + 1)) : ℕ) : ℝ) by
    push_cast; ring, Int.fract_div_natCast_eq_div_natCast_mod, Nat.mul_mod, Nat.mod_mod,
    ← Nat.mul_mod]

/-- `x_j(n) ≡ n / q^{j+1}` modulo one. -/
theorem xj_eq (q j n : ℕ) (hq : 0 < q) :
    xj q j n = (n : ℝ) / ((q ^ (j + 1) : ℕ) : ℝ) - ((n / q ^ (j + 1) : ℕ) : ℝ) := by
  unfold xj
  have hQ : ((q ^ (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have h := Nat.mod_add_div n (q ^ (j + 1))
  have h' : ((n % q ^ (j + 1) : ℕ) : ℝ) = (n : ℝ) - ((q ^ (j + 1) : ℕ) : ℝ) * ((n / q ^ (j + 1) : ℕ) : ℝ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  rw [h']
  field_simp

/-- Along an integer progression the prefixes form a circle progression. -/
theorem isCircleProg5_xj (q j a e : ℕ) (hq : 0 < q) :
    IsCircleProg5 (fun i => xj q j (a + (i : ℕ) * e)) := by
  refine ⟨(e : ℝ) / ((q ^ (j + 1) : ℕ) : ℝ), fun i =>
    ⟨(((a + (i.castSucc : ℕ) * e) / q ^ (j + 1) : ℕ) : ℤ) - (((a + (i.succ : ℕ) * e) / q ^ (j + 1) : ℕ) : ℤ),
      ?_⟩⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  simp only [xj_eq _ _ _ hq, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring

/-- `∑_{j<d} q^j V_j(n) = 2n mod q^d`. -/
theorem sum_V (q n : ℕ) : ∀ d : ℕ, ∑ j ∈ Finset.range d, q ^ j * V q j n = Rj q d n
  | 0 => by simp [Rj, Nat.mod_one]
  | d + 1 => by rw [Finset.sum_range_succ, sum_V q n d, Rj_succ]

/-- `V = (V₀, …, V_{d-1})` is injective on `[0, q^d)` for odd `q`. -/
theorem V_injective {q d n n' : ℕ} (hq : Odd q) (hn : n < q ^ d) (hn' : n' < q ^ d)
    (h : ∀ j < d, V q j n = V q j n') : n = n' := by
  have hR : Rj q d n = Rj q d n' := by
    rw [← sum_V, ← sum_V]
    exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.1 hj)])
  unfold Rj at hR
  have hcop : Nat.Coprime 2 (q ^ d) := Nat.Coprime.pow_right _ (Nat.coprime_two_left.2 hq)
  have := (Nat.ModEq.cancel_left_of_coprime (c := 2) (by
    rw [Nat.gcd_comm]; exact hcop) hR)
  exact Nat.ModEq.eq_of_lt_of_lt this hn hn'

end LeanProofs.E142.FiveTerms
