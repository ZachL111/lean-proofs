import LeanProofs.OCP.GuoZengParity.Parity
import LeanProofs.OCP.GuoZengParity.Statements
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Bridges from the paper's Lean (guo-zeng-parity) to the statements -/

namespace LeanProofs.OCP.GuoZengParity

open Finset

theorem sg_cases {ε : ℤ} (h : ε = 1 ∨ ε = -1) : ∃ alt, ε = sg alt := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem N_eq (alt : Bool) (a r n : ℕ) : Paper.N (sg alt) a r n = gzSum (sg alt) a n r := rfl

theorem c_eq (alt : Bool) (u : ℕ) : Paper.c (sg alt) u = ecoef alt 0 u := by
  cases alt <;> simp [Paper.c, sg, ecoef]

theorem e_eq (alt : Bool) : ∀ r u, Paper.e (sg alt) r u = ecoef alt r u
  | 0, u => c_eq alt u
  | r + 1, 0 => by simp [Paper.e, ecoef, e_eq alt r 0]
  | r + 1, u + 1 => by
    simp only [Paper.e, ecoef, e_eq alt r (u + 1), e_eq alt r u, Nat.add_sub_cancel]

theorem G_eq (alt : Bool) (r n : ℕ) : ∀ t z, Paper.G (sg alt) r n t z = Gch alt r n t z
  | 0, z => by simp [Paper.G, Gch, e_eq]
  | t + 1, z => by simp [Paper.G, Gch, G_eq alt r n t]

theorem hsum_eq' (alt : Bool) (r u : ℕ) : Paper.hsum (sg alt) r u = hsum alt r u := by
  simp [Paper.hsum, hsum, wt]

/-- The chain identity for every exponent `p = t + 2 ≥ 2` (the paper's Lean states it for odd `p`;
the same proof works for all `p`). -/
theorem Nsum_eq_all (alt : Bool) (r n t : ℕ) :
    Nsum alt r n (t + 2) = (2 * (n : ℤ) + 1) * (((2 * n).choose n : ℕ) : ℤ) * Gch alt r n t n := by
  have h1 := G_main alt r n t n le_rfl
  rw [Asum_top] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h2
  rw [Nat.factorial_succ, ← h2] at h1
  have hne : ((n.factorial : ℤ)) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  push_cast at h1
  linear_combination h1

theorem theorem_4 : Paper.Theorem_4 := by
  intro p r n hp ε hε
  obtain ⟨alt, rfl⟩ := sg_cases hε
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel, G_eq]
  exact Nsum_eq_all alt r n t

theorem Q_eq (ε : ℤ) (a r n : ℕ) : Paper.Q ε a r n = gzSum ε a n r / (((2 * n).choose n : ℕ) : ℤ) := rfl

theorem theorem_1 : Paper.Theorem_1 := by
  intro a r n ha
  obtain ⟨h1, h2, h3, h4⟩ := guo_zeng_6_2 a n r ha
  refine ⟨fun ε hε => ?_, h3, ?_⟩
  · rcases hε with rfl | rfl
    · exact h1
    · exact h2
  · rw [Q_eq, h4, not_exists]

theorem lemma_5 : Paper.Lemma_5 := by
  intro ε hε r u
  obtain ⟨alt, rfl⟩ := sg_cases hε
  refine ⟨by rw [hsum_eq', e_eq]; exact hsum_eq alt r u, ?_, ?_⟩
  · rw [e_eq]
    induction r with
    | zero => cases alt <;> rfl
    | succ r ih => simp [ecoef, ih]
  · rw [e_eq, c_eq]
    have := (ZMod.intCast_eq_intCast_iff (ecoef alt r u) (ecoef alt 0 u) 2).1 (ecoef_mod_two alt r u)
    exact_mod_cast this

theorem lemma_6 : Paper.Lemma_6 := fun n k z _ hz => vand n z k hz

/-! ## Corollary 2 -/

/-- The corrected criterion with bounded quantifiers, for `n < 128`. -/
def critB (n : ℕ) : Bool :=
  n % 2 == 0 && (List.range 7).all fun i => !(n.testBit i && n.testBit (i + 1))

theorem crit_iff {n : ℕ} (hn : n < 128) :
    (Even n ∧ ¬ ∃ i : ℕ, n.testBit i = true ∧ n.testBit (i + 1) = true) ↔ critB n = true := by
  simp only [critB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff, Nat.even_iff, not_exists, not_and]
  refine and_congr Iff.rfl ⟨fun h i _ => ?_, fun h i hi => ?_⟩
  · by_cases hi : n.testBit i = true
    · exact Or.inr (by simpa using h i hi)
    · exact Or.inl (by simpa using hi)
  · by_cases hlt : i < 7
    · rcases h i hlt with h' | h'
      · rw [h'] at hi; exact absurd hi (by simp)
      · simpa using h'
    · have : n.testBit (i + 1) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (by
          calc (128 : ℕ) = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this]

/-- `n = 2^b + 2^c` with bounded exponents, for `n ≤ 64`. -/
def formB (n : ℕ) (lo : ℕ) : Bool :=
  (List.range 7).any fun b => (List.range 7).any fun c => decide (lo ≤ b ∧ lo ≤ c ∧ n = 2 ^ b + 2 ^ c)

theorem form_iff {n lo : ℕ} (hn : n ≤ 64) :
    (∃ b c : ℕ, lo ≤ b ∧ lo ≤ c ∧ n = 2 ^ b + 2 ^ c) ↔ formB n lo = true := by
  simp only [formB, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨b, c, hb, hc, rfl⟩
    have hb7 : b < 7 := by
      by_contra h
      have h1 : 2 ^ 7 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h0 := Nat.zero_le (2 ^ c)
      have h7 : (2 : ℕ) ^ 7 = 128 := by norm_num
      linarith
    have hc7 : c < 7 := by
      by_contra h
      have h1 : 2 ^ 7 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h0 := Nat.zero_le (2 ^ b)
      have h7 : (2 : ℕ) ^ 7 = 128 := by norm_num
      linarith
    exact ⟨b, hb7, c, hc7, hb, hc, rfl⟩
  · rintro ⟨b, -, c, -, h⟩; exact ⟨b, c, h⟩

theorem odd_Q_iff (a r n : ℕ) (ha : 1 ≤ a) (hn : n < 128) :
    Odd (Paper.Q (-1) a r n) ↔ critB n = true := by
  rw [← crit_iff hn]; exact (theorem_1 a r n ha).2.2

theorem list_0 (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    (¬ (critB n = true ↔ formB n 0 = true)) ↔ n ∈ [3, 5, 6, 9, 12, 17, 24, 33, 42, 48] := by
  interval_cases n <;> decide

theorem list_1 (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 64) :
    (¬ (critB n = true ↔ formB n 1 = true)) ↔ n ∈ [2, 6, 12, 24, 42, 48] := by
  interval_cases n <;> decide

theorem form0 (n : ℕ) : (∃ b c : ℕ, n = 2 ^ b + 2 ^ c) ↔ ∃ b c : ℕ, 0 ≤ b ∧ 0 ≤ c ∧ n = 2 ^ b + 2 ^ c := by
  simp

theorem N_value_6 : Paper.N (-1) 1 0 6 = 924 * 352716 := value_six

theorem Q_value_6 : Paper.Q (-1) 1 0 6 = 352716 := by
  rw [Q_eq, value_six]; decide

theorem Q_value_3 : Paper.Q (-1) 1 0 3 = 840 := by decide

theorem corollary_2 : Paper.Corollary_2 := by
  refine ⟨fun h => printed_second_half_false h, fun h => printed_second_half_false_pos h,
    ⟨by norm_num, N_value_6, Q_value_6, by rw [Q_value_6]; decide⟩, ?_, ⟨by norm_num, Q_value_3⟩, ?_⟩
  · obtain ⟨hodd, hform⟩ := printed_second_half_false_converse
    have hc := (crit_iff (n := 42) (by norm_num)).2 (by decide)
    exact ⟨hform, hc.1, hc.2, hodd⟩
  · intro a r ha
    constructor
    · ext n
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h⟩
        rw [odd_Q_iff a r n ha (by omega), form0, form_iff h2] at h
        simpa using (list_0 n h1 h2).1 h
      · intro hn
        have hmem : n ∈ [3, 5, 6, 9, 12, 17, 24, 33, 42, 48] := by simpa using hn
        have h1 : 1 ≤ n := by simp at hmem; omega
        have h2 : n ≤ 64 := by simp at hmem; omega
        refine ⟨h1, h2, ?_⟩
        rw [odd_Q_iff a r n ha (by omega), form0, form_iff h2]
        exact (list_0 n h1 h2).2 hmem
    · ext n
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h⟩
        rw [odd_Q_iff a r n ha (by omega), form_iff h2] at h
        simpa using (list_1 n h1 h2).1 h
      · intro hn
        have hmem : n ∈ [2, 6, 12, 24, 42, 48] := by simpa using hn
        have h1 : 1 ≤ n := by simp at hmem; omega
        have h2 : n ≤ 64 := by simp at hmem; omega
        refine ⟨h1, h2, ?_⟩
        rw [odd_Q_iff a r n ha (by omega), form_iff h2]
        exact (list_1 n h1 h2).2 hmem

end LeanProofs.OCP.GuoZengParity

namespace LeanProofs.OCP.GuoZengParity

/-! Non-vacuity: the hypotheses of the statements can be met (with the paper's example values). -/

theorem theorem_1_nonvacuous : ∃ a r n : ℕ, 1 ≤ a ∧ Paper.Q (-1) a r n = 352716 :=
  ⟨1, 0, 6, le_rfl, Q_value_6⟩

theorem theorem_4_nonvacuous : ∃ p : ℕ, 2 ≤ p ∧ ∃ ε : ℤ, ε = 1 ∨ ε = -1 := ⟨2, le_rfl, 1, Or.inl rfl⟩

theorem lemma_5_nonvacuous : ∃ ε : ℤ, ε = 1 ∨ ε = -1 := ⟨-1, Or.inr rfl⟩

theorem lemma_6_nonvacuous : ∃ n k z : ℕ, k ≤ n ∧ z ≤ n := ⟨1, 1, 1, le_rfl, le_rfl⟩

end LeanProofs.OCP.GuoZengParity
