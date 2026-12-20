import LeanProofs.OCP.GuoZengParity.Count

/-!
Copied from open-conjectures-public problems/guo-zeng-parity/lean/GZParity.lean at commit ba5d7c6
(namespace and imports changed only).

# Conjecture 6.2 of Guo and Zeng (arXiv:1008.3316), first half and corrected second half

`gzSum ε a n r = ∑_{k=0}^{n} ε^k (2k+1)^(2r+1) C(2n+1, n-k)^(2a+1)`.
-/

namespace LeanProofs.OCP.GuoZengParity
open Finset

/-- The numerator in Conjecture 6.2; `ε = 1` or `ε = -1`. -/
def gzSum (ε : ℤ) (a n r : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * r + 1)
    * (((2 * n + 1).choose (n - k) : ℕ) : ℤ) ^ (2 * a + 1)

lemma gzSum_eq (alt : Bool) (a n r : ℕ) : gzSum (sg alt) a n r = Nsum alt r n (2 * a + 1) := rfl

lemma inter_empty_iff (n : ℕ) :
    bs n ∩ bs (2 * n + 1) = ∅ ↔ Even n ∧ ∀ i, ¬ (n.testBit i = true ∧ n.testBit (i + 1) = true) := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_inter, mem_bs_odd, mem_bs]
  constructor
  · intro h
    refine ⟨?_, fun i hi => h (i + 1) ⟨hi.2, Or.inr ⟨i, rfl, hi.1⟩⟩⟩
    have h0 := h 0
    simp only [true_or, and_true, Nat.testBit_zero, decide_eq_true_eq] at h0
    exact Nat.even_iff.mpr (by omega)
  · rintro ⟨he, hadj⟩ x ⟨hx, hcase⟩
    rcases hcase with rfl | ⟨j, rfl, hj⟩
    · rw [Nat.testBit_zero, decide_eq_true_eq] at hx
      have := Nat.even_iff.mp he
      omega
    · exact hadj j ⟨hj, hx⟩

lemma closure_iff (n : ℕ) :
    (∀ j, n.testBit (j + 1) = true → n.testBit j = true) ↔ ∃ b, n = 2 ^ b - 1 := by
  constructor
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, rfl⟩
      · have down : ∀ i, n.testBit i = true → n.testBit 0 = true := by
          intro i
          induction i with
          | zero => exact id
          | succ i ihi => exact fun hi => ihi (h i hi)
        obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (by omega : n ≠ 0)
        have h0 := down i hi
        rw [Nat.testBit_zero, decide_eq_true_eq] at h0
        have hm : ∀ j, (n / 2).testBit (j + 1) = true → (n / 2).testBit j = true := by
          intro j hj
          rw [← Nat.testBit_add_one] at hj ⊢
          exact h (j + 1) hj
        obtain ⟨b, hb⟩ := ih (n / 2) (by omega) hm
        refine ⟨b + 1, ?_⟩
        have := Nat.one_le_two_pow (n := b)
        rw [pow_succ]
        omega
  · rintro ⟨b, rfl⟩ j hj
    simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj ⊢
    omega

lemma subset_iff_mersenne (n : ℕ) : bs n ⊆ bs (2 * n + 1) ↔ ∃ b, n = 2 ^ b - 1 := by
  rw [← closure_iff, Finset.subset_iff]
  simp only [mem_bs_odd, mem_bs]
  constructor
  · intro h j hj
    rcases h hj with h1 | ⟨j', hj', h2⟩
    · omega
    · rwa [show j = j' by omega]
  · intro h i hi
    cases i with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, rfl, h j hi⟩

lemma quotient_eq (alt : Bool) (a n r : ℕ) (ha : 1 ≤ a) :
    gzSum (sg alt) a n r / (((2 * n).choose n : ℕ) : ℤ) = (2 * (n : ℤ) + 1) * Gch alt r n (2 * a - 1) n := by
  have hC : (((2 * n).choose n : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [gzSum_eq, Nsum_eq alt r n a ha,
    show (2 * (n : ℤ) + 1) * (((2 * n).choose n : ℕ) : ℤ) * Gch alt r n (2 * a - 1) n
      = (((2 * n).choose n : ℕ) : ℤ) * ((2 * (n : ℤ) + 1) * Gch alt r n (2 * a - 1) n) by ring,
    Int.mul_ediv_cancel_left _ hC]

lemma odd_quotient_iff (alt : Bool) (a n r : ℕ) (ha : 1 ≤ a) :
    Odd (gzSum (sg alt) a n r / (((2 * n).choose n : ℕ) : ℤ)) ↔ Odd (Gch alt r n (2 * a - 1) n) := by
  rw [quotient_eq alt a n r ha, Int.odd_mul]
  have : Odd (2 * (n : ℤ) + 1) := ⟨n, by ring⟩
  simp [this]

/-- Conjecture 6.2 of Guo and Zeng: the first assertion, and the corrected second assertion,
for every `a ≥ 1`, every `n ≥ 0` and every `r ≥ 0`. Divisibility by `(2n+1) C(2n,n)`
(their Corollary 6.1 for odd exponents) is proved here, not assumed. -/
theorem guo_zeng_6_2 (a n r : ℕ) (ha : 1 ≤ a) :
    ((2 * (n : ℤ) + 1) * (((2 * n).choose n : ℕ) : ℤ) ∣ gzSum 1 a n r) ∧
    ((2 * (n : ℤ) + 1) * (((2 * n).choose n : ℕ) : ℤ) ∣ gzSum (-1) a n r) ∧
    (Odd (gzSum 1 a n r / (((2 * n).choose n : ℕ) : ℤ)) ↔ ∃ b : ℕ, n = 2 ^ b - 1) ∧
    (Odd (gzSum (-1) a n r / (((2 * n).choose n : ℕ) : ℤ)) ↔
      Even n ∧ ∀ i : ℕ, ¬ (n.testBit i = true ∧ n.testBit (i + 1) = true)) := by
  have hp : gzSum 1 a n r = gzSum (sg false) a n r := rfl
  have hm : gzSum (-1) a n r = gzSum (sg true) a n r := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp, gzSum_eq, Nsum_eq false r n a ha]
    exact dvd_mul_right _ _
  · rw [hm, gzSum_eq, Nsum_eq true r n a ha]
    exact dvd_mul_right _ _
  · rw [hp, odd_quotient_iff false a n r ha, odd_Gch_pos r n a ha, subset_iff_mersenne]
  · rw [hm, odd_quotient_iff true a n r ha, odd_Gch_alt r n a ha, inter_empty_iff]

/-- The value at `n = 6`, `a = 1`, `r = 0`: the quotient is `352716`. -/
theorem value_six : gzSum (-1) 1 6 0 = 924 * 352716 := by
  decide


theorem printed_second_half_false :
    ¬ ∀ a n r : ℕ, 1 ≤ a → 1 ≤ n →
      (Odd (gzSum (-1) a n r / (((2 * n).choose n : ℕ) : ℤ)) ↔ ∃ b c : ℕ, n = 2 ^ b + 2 ^ c) := by
  intro h
  have h6 := (h 1 6 0 le_rfl (by norm_num)).mpr ⟨1, 2, by norm_num⟩
  rw [(guo_zeng_6_2 1 6 0 le_rfl).2.2.2] at h6
  exact h6.2 1 ⟨by decide, by decide⟩

/-- The same failure when the exponents `b, c` in the printed condition must be positive. -/
theorem printed_second_half_false_pos :
    ¬ ∀ a n r : ℕ, 1 ≤ a → 1 ≤ n →
      (Odd (gzSum (-1) a n r / (((2 * n).choose n : ℕ) : ℤ)) ↔
        ∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ n = 2 ^ b + 2 ^ c) := by
  intro h
  have h6 := (h 1 6 0 le_rfl (by norm_num)).mpr ⟨1, 2, le_rfl, by norm_num, by norm_num⟩
  rw [(guo_zeng_6_2 1 6 0 le_rfl).2.2.2] at h6
  exact h6.2 1 ⟨by decide, by decide⟩

/-- The converse direction also fails: `n = 42` is not a sum of two powers of two, yet the
quotient is odd. -/
theorem printed_second_half_false_converse :
    Odd (gzSum (-1) 1 42 0 / (((2 * 42).choose 42 : ℕ) : ℤ)) ∧ ¬ ∃ b c : ℕ, 42 = 2 ^ b + 2 ^ c := by
  refine ⟨?_, ?_⟩
  · rw [(guo_zeng_6_2 1 42 0 le_rfl).2.2.2]
    refine ⟨by decide, fun i hi => ?_⟩
    have hlt : i < 6 := by
      by_contra hc
      have := Nat.testBit_lt_two_pow (x := 42) (i := i) (by
        calc 42 < 2 ^ 6 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [this] at hi
      exact absurd hi.1 (by simp)
    interval_cases i <;> revert hi <;> decide
  · rintro ⟨b, c, h⟩
    have hb : b < 6 := by
      by_contra hc
      have : 2 ^ 6 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
      have := Nat.zero_le (2 ^ c)
      omega
    have hc : c < 6 := by
      by_contra hc
      have : 2 ^ 6 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
      have := Nat.zero_le (2 ^ b)
      omega
    interval_cases b <;> interval_cases c <;> omega

end LeanProofs.OCP.GuoZengParity

