import LeanProofs.OCP.Erdos470IArithmetic.Statements
import LeanProofs.Common.OddWeird.Bits


namespace LeanProofs.OCP.Erdos470IArithmetic

open ArithmeticFunction LeanProofs.OddWeird

theorem properDivisors_3825 : Nat.properDivisors 3825 =
    [1, 3, 5, 9, 15, 17, 25, 45, 51, 75, 85, 153, 225, 255, 425, 765, 1275].toFinset := by decide +kernel

theorem intervalCond_3825 : IntervalCond 12 3825 := by
  refine ⟨?_, by decide +kernel⟩
  have hL : properSum 3825 = 3429 := by decide +kernel
  unfold ppSums; rw [properDivisors_3825, hL]
  exact intervalIn_of_bits (by decide) (by decide +kernel)

theorem factorization_3825_17 : Nat.factorization 3825 17 = 1 := by
  rw [show (3825 : ℕ) = 17 ^ 1 * 225 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.Prime.factorization_pow (by norm_num)]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 17 ∣ 225 by norm_num)]

theorem gapP_225 : gapP 225 ≤ 2 := by
  have hl : Nat.properDivisors 225 = [75, 45, 25, 15, 9, 5, 3, 1].toFinset := by decide +kernel
  unfold gapP ppSums; rw [hl]
  exact (maxGap_le_gapRec (by decide)).trans (by decide)

theorem lemma_2_nonvacuity : ∃ B m p a A : ℕ, 1 ≤ B ∧ IntervalCond B m ∧ p.Prime ∧ m = p ^ a * A ∧
    ¬ p ∣ A ∧ 1 < A ∧ ((p ^ (a + 1) * gapP A : ℕ) : ℤ) ≤ marginT B m ∧ A ≤ 2 * p * properSum A :=
  ⟨12, 3825, 17, 1, 225, by norm_num, intervalCond_3825, by norm_num, by norm_num, by norm_num, by norm_num,
    by
      have hT : marginT 12 3825 = 3406 := by decide +kernel
      rw [hT]
      have : 17 ^ (1 + 1) * gapP 225 ≤ 3406 :=
        calc 17 ^ (1 + 1) * gapP 225 ≤ 17 ^ (1 + 1) * 2 := Nat.mul_le_mul_left _ gapP_225
          _ ≤ 3406 := by norm_num
      exact_mod_cast this,
    by decide +kernel⟩

theorem lemma_3_nonvacuity : ∃ B m p : ℕ, 1 ≤ B ∧ p.Prime ∧ Step B m p ∧ PersistHyp m p ∧ Odd m := by
  refine ⟨1, 35, 3, le_rfl, Nat.prime_three, ?_, ?_, by decide⟩
  · have h0 : Nat.factorization 35 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    unfold Step; rw [h0]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · have h0 : Nat.factorization 35 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    unfold PersistHyp; rw [h0]; decide +kernel

theorem primeFactors_945 : Nat.primeFactors 945 = {3, 5, 7} := by
  rw [show (945 : ℕ) = 3 ^ 3 * 5 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_prime_pow (by norm_num) (by norm_num),
    Nat.prime_five.primeFactors, (show Nat.Prime 7 by norm_num).primeFactors]
  decide

theorem properDivisors_945 :
    Nat.properDivisors 945 = [315, 189, 135, 105, 63, 45, 35, 27, 21, 15, 9, 7, 5, 3, 1].toFinset := by
  decide +kernel

theorem gapP_945 : gapP 945 ≤ 2 := by
  unfold gapP ppSums; rw [properDivisors_945]
  exact (maxGap_le_gapRec (by decide)).trans (by decide)

theorem intervalCond_945 : IntervalCond 3 945 := by
  refine ⟨?_, by decide +kernel⟩
  have hl := properDivisors_945
  have hL : properSum 945 = 975 := by decide +kernel
  unfold ppSums; rw [hl, hL]
  exact intervalIn_of_bits (by decide) (by decide +kernel)

/-- Every hypothesis of Proposition 4 except weirdness holds for `n = m = 945`, `B = 3`, `k = 3`, `r = 0`,
`G = 2`, and `945` is abundant but not weird. -/
theorem proposition_4_neighbour :
    let B := 3; let n := 945; let m := 945; let k := 3; let r := 0; let G := 2; let d : ℕ → ℕ := fun _ => 1
    (1 ≤ B ∧ Odd n ∧ (∀ e ∈ n.properDivisors, sigma 1 e < 2 * e) ∧
      m ∣ n ∧ m.primeFactors.card = k ∧
      (∀ p ∈ m.primeFactors, ∀ q ∈ n.primeFactors \ m.primeFactors, p < q) ∧
      n.primeFactors.card = k + r ∧
      IntervalCond B m ∧ gapP m ≤ G ∧
      (∀ p ∈ m.primeFactors, m.factorization p < n.factorization p → Step B m p ∧ PersistHyp m p) ∧
      (∀ i < r, 0 < d (k + i) ∧ ∀ c : ℕ, Odd c → m ∣ c → c.primeFactors.card = k + i →
        sigma 1 c < 2 * c → (d (k + i) : ℤ) ≤ 2 * (c : ℤ) - (sigma 1 c : ℤ)) ∧
      (∀ i < r, ((2 * (r - i) * G * m : ℕ) : ℤ) ≤ marginT B m * d (k + i))) ∧
    n.Abundant ∧ ¬ n.Weird := by
  intro B n m k r G d
  refine ⟨⟨by decide, by decide, by decide +kernel, dvd_refl _, by rw [primeFactors_945]; rfl,
    fun p _ q hq => absurd (Finset.mem_sdiff.1 hq).1 (Finset.mem_sdiff.1 hq).2, by rw [primeFactors_945]; rfl,
    intervalCond_945, gapP_945,
    fun p _ h => absurd h (lt_irrefl _), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩, by decide +kernel, ?_⟩
  intro hw
  exact hw.2 (by
    -- 945 = (sum of all proper divisors) - 27 - 3 = 975 - 30
    refine ⟨by norm_num, {315, 189, 135, 105, 63, 45, 35, 21, 15, 9, 7, 5, 1}, ?_, by decide⟩
    rw [properDivisors_945]; decide)

end LeanProofs.OCP.Erdos470IArithmetic
