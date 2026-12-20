import LeanProofs.E469.Main.Statements
import LeanProofs.E469.Main.ProofsTelescoping

/-! Sanity checks for the notation of Sections 1, 3 and 4 in `Statements.lean`, and non-vacuity witnesses for
`Lemma_2_1` and `Lemma_4_1`.

* `n = 70` (the smallest weird number): `Σ(70) = 144`, `A(70) = 4`, `5 ∈ Y(70)` so `C_70 ∋ 1`, `g(70) = 1`,
  `τ(70) = 144`. For `n = 12`: `A(12) = 4`.
* `C(3/2) = 1`, `S(3/2) = 0` (empty product and sum, as the paper notes), `C(2) = 2/3`,
  `S(2) = log 3 / 3`. -/

namespace LeanProofs.E469.Main

theorem sigma_70 : ArithmeticFunction.sigma 1 70 = 144 := by decide +kernel

theorem paperA_70 : paperA 70 = 4 := by
  unfold paperA; rw [sigma_70]; norm_num

theorem paperA_12 : paperA 12 = 4 := by
  unfold paperA
  rw [show ArithmeticFunction.sigma 1 12 = 28 by decide +kernel]
  norm_num

theorem five_mem_paperY_70 : 5 ∈ paperY 70 := by
  unfold paperY; decide +kernel

theorem one_mem_paperC_70 : 1 ∈ paperC 70 :=
  ⟨le_rfl, 5, five_mem_paperY_70, by rw [paperA_70]; norm_num⟩

theorem paperG_70 : paperG 70 = 1 :=
  le_antisymm (Nat.sInf_le one_mem_paperC_70) (le_csInf ⟨1, one_mem_paperC_70⟩ fun _ ht => ht.1)

theorem paperTau_70 : paperTau 70 = 144 := by
  unfold paperTau; rw [paperG_70, sigma_70]; norm_num

theorem paperPrimeC_three_halves : paperPrimeC (3 / 2) = 1 := by
  rw [paperPrimeC_eq (by norm_num), show ⌊(3 / 2 : ℝ)⌋₊ = 1 by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num]
  unfold finitePrimeC
  rw [show primesThrough 1 = ∅ by decide]
  simp

theorem paperPrimeS_three_halves : paperPrimeS (3 / 2) = 0 := by
  rw [paperPrimeS_eq (by norm_num), show ⌊(3 / 2 : ℝ)⌋₊ = 1 by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num]
  unfold finitePrimeS
  rw [show primesThrough 1 = ∅ by decide]
  simp

theorem paperPrimeC_two : paperPrimeC 2 = 2 / 3 := by
  rw [paperPrimeC_eq (by norm_num), show ⌊(2 : ℝ)⌋₊ = 2 from Nat.floor_ofNat 2]
  unfold finitePrimeC finitePrimeFactor
  rw [show primesThrough 2 = {2} by decide]
  norm_num

theorem paperPrimeS_two : paperPrimeS 2 = Real.log 3 / 3 := by
  rw [paperPrimeS_eq (by norm_num), show ⌊(2 : ℝ)⌋₊ = 2 from Nat.floor_ofNat 2]
  unfold finitePrimeS finitePrimeLogTerm
  rw [show primesThrough 2 = {2} by decide]
  norm_num

/-- Non-vacuity of `Lemma_2_1`: `70` is weird and `3` is a prime coprime to it. -/
theorem lemma_2_1_nonvacuous : ∃ n p : ℕ, n.Weird ∧ p.Prime ∧ Nat.Coprime p n :=
  ⟨70, 3, Nat.weird_seventy, Nat.prime_three, by decide⟩

/-- Non-vacuity of `Lemma_4_1`: `Σ = 1`, `P = 2`, `X = 3` meet its hypotheses (for any `K`). -/
theorem lemma_4_1_nonvacuous : ∃ _K Sig P X : ℝ, 0 < Sig ∧ 3 / 2 ≤ P ∧ P < X :=
  ⟨0, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩

end LeanProofs.E469.Main
