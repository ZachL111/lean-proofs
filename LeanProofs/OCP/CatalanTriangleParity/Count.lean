import LeanProofs.OCP.CatalanTriangleParity.Chain
import LeanProofs.OCP.CatalanTriangleParity.Bits

/-!
Copied from open-conjectures-public problems/catalan-triangle-parity/lean/CatParity/Count.lean at commit
ba5d7c6 (namespace and imports changed only).

# The chain sums modulo two

For `bs z ⊆ bs n`,
`G_t(z) ≡ [0 ∈ bs z] * t ^ |bs z \ {0}| * [t = 0 ∨ bs n \ {0} ⊆ bs (2n)]  (mod 2)`.
-/

namespace LeanProofs.OCP.CatalanTriangleParity
open Finset

section core
variable {Rg : Type*} [CommRing Rg]

lemma sub_sum (Z : Finset ℕ) (x : Rg) :
    ∑ U ∈ Z.powerset, (if 0 ∈ U then (1 : Rg) else 0) * x ^ (U.erase 0).card
      = (if 0 ∈ Z then (1 : Rg) else 0) * (x + 1) ^ (Z.erase 0).card := by
  by_cases h0 : 0 ∈ Z
  · have hZ : Z = insert 0 (Z.erase 0) := (insert_erase h0).symm
    have hn : (0 : ℕ) ∉ Z.erase 0 := notMem_erase 0 Z
    conv_lhs => rw [hZ]
    rw [sum_powerset_insert hn]
    have e1 : ∀ U ∈ (Z.erase 0).powerset,
        (if 0 ∈ U then (1 : Rg) else 0) * x ^ (U.erase 0).card = 0 := by
      intro U hU
      have : (0 : ℕ) ∉ U := fun h => hn (mem_powerset.mp hU h)
      simp [this]
    have e2 : ∀ U ∈ (Z.erase 0).powerset,
        (if 0 ∈ insert 0 U then (1 : Rg) else 0) * x ^ ((insert 0 U).erase 0).card
          = x ^ U.card * 1 ^ ((Z.erase 0).card - U.card) := by
      intro U hU
      have : (0 : ℕ) ∉ U := fun h => hn (mem_powerset.mp hU h)
      simp [erase_insert this]
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_const_zero, zero_add,
      Finset.sum_pow_mul_eq_add_pow, if_pos h0, one_mul]
  · rw [if_neg h0, zero_mul]
    refine sum_eq_zero (fun U hU => ?_)
    have : (0 : ℕ) ∉ U := fun h => h0 (mem_powerset.mp hU h)
    simp [this]

end core

lemma zmod_two_pow_two (x : ZMod 2) : x ^ 2 = x := by
  fin_cases x <;> rfl

lemma ue_mod_two (R u : ℕ) : (((u : ℤ) * ecoef R u : ℤ) : ZMod 2) = (u : ZMod 2) := by
  induction R generalizing u with
  | zero =>
    by_cases hu : u = 0
    · subst hu; simp [ecoef]
    · simp [ecoef, hu]
  | succ R ih =>
    have h := ih u
    simp only [ecoef]
    push_cast at h ⊢
    have key : ∀ X E E' : ZMod 2, X * E = X → X * (X ^ 2 * E - X * (X - 1) * E') = X := by
      decide
    exact key _ _ _ h

lemma choose_bs_self {u n : ℕ} (h : bs u ⊆ bs n) : ((n.choose u : ℕ) : ZMod 2) = 1 := by
  rw [choose_mod_two, if_pos h]

lemma cast_ofs_mod_two (U : Finset ℕ) : ((ofs U : ℕ) : ZMod 2) = if 0 ∈ U then 1 else 0 := by
  have h := zero_mem_bs (ofs U)
  rw [bs_ofs] at h
  rw [← ZMod.natCast_mod]
  by_cases h0 : 0 ∈ U
  · rw [if_pos h0, h.mp h0]; rfl
  · rw [if_neg h0]
    have : ofs U % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (ofs U) with h' | h'
      · exact h'
      · exact absurd (h.mpr h') h0
    rw [this]; rfl

variable (R n : ℕ)

/-- The chain sums modulo two. -/
theorem Gch_mod_two (t z : ℕ) (hz : bs z ⊆ bs n) :
    ((Gch R n t z : ℤ) : ZMod 2)
      = (if 0 ∈ bs z then (1 : ZMod 2) else 0) * (t : ZMod 2) ^ ((bs z).erase 0).card
        * (if t = 0 ∨ (bs n).erase 0 ⊆ bs (2 * n) then (1 : ZMod 2) else 0) := by
  induction t generalizing z with
  | zero =>
    simp only [Gch, true_or, if_true, mul_one, Nat.cast_zero]
    push_cast
    have hs := sum_choose_mod_two z
      (fun u => ((n.choose u : ℕ) : ZMod 2) * (((u : ℤ) * ecoef R u : ℤ) : ZMod 2))
    push_cast at hs
    simp only [mul_assoc] at hs ⊢
    rw [hs]
    have hterm : ∀ U ∈ (bs z).powerset,
        ((n.choose (ofs U) : ℕ) : ZMod 2) * ((ofs U : ZMod 2) * ((ecoef R (ofs U) : ℤ) : ZMod 2))
          = (if 0 ∈ U then (1 : ZMod 2) else 0) * (1 : ZMod 2) ^ (U.erase 0).card := by
      intro U hU
      have hUn : bs (ofs U) ⊆ bs n := by rw [bs_ofs]; exact subset_trans (mem_powerset.mp hU) hz
      have h1 := ue_mod_two R (ofs U)
      push_cast at h1
      rw [choose_bs_self hUn, one_mul, h1, cast_ofs_mod_two, one_pow, mul_one]
    rw [sum_congr rfl hterm, sub_sum]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2]
  | succ t ih =>
    simp only [Gch]
    push_cast
    have hs := sum_choose_mod_two z
      (fun u => (((2 * n).choose (n - u) : ℕ) : ZMod 2) * ((Gch R n t u : ℤ) : ZMod 2))
    simp only [mul_assoc] at hs ⊢
    rw [hs]
    have hterm : ∀ U ∈ (bs z).powerset,
        (((2 * n).choose (n - ofs U) : ℕ) : ZMod 2) * ((Gch R n t (ofs U) : ℤ) : ZMod 2)
          = (if bs n \ U ⊆ bs (2 * n) then (1 : ZMod 2) else 0)
            * ((if 0 ∈ U then (1 : ZMod 2) else 0) * ((t : ZMod 2) ^ (U.erase 0).card
              * (if t = 0 ∨ (bs n).erase 0 ⊆ bs (2 * n) then (1 : ZMod 2) else 0))) := by
      intro U hU
      have hUn : bs (ofs U) ⊆ bs n := by rw [bs_ofs]; exact subset_trans (mem_powerset.mp hU) hz
      have := ih (ofs U) hUn
      rw [bs_ofs] at this
      rw [choose_mod_two, bs_sub hUn, bs_ofs, this]
      ring
    rw [sum_congr rfl hterm]
    have hS : (bs n).erase 0 = bs n \ {0} := (sdiff_singleton_eq_erase 0 (bs n)).symm
    by_cases hc : (bs n).erase 0 ⊆ bs (2 * n)
    · have e : ∀ U ∈ (bs z).powerset,
          (if bs n \ U ⊆ bs (2 * n) then (1 : ZMod 2) else 0)
            * ((if 0 ∈ U then (1 : ZMod 2) else 0) * ((t : ZMod 2) ^ (U.erase 0).card
              * (if t = 0 ∨ (bs n).erase 0 ⊆ bs (2 * n) then (1 : ZMod 2) else 0)))
          = (if 0 ∈ U then (1 : ZMod 2) else 0) * (t : ZMod 2) ^ (U.erase 0).card := by
        intro U _
        rw [if_pos (Or.inr hc), mul_one]
        by_cases h0 : 0 ∈ U
        · have hsub : bs n \ U ⊆ bs (2 * n) := by
            refine subset_trans ?_ hc
            rw [hS]
            exact sdiff_subset_sdiff (subset_refl _) (singleton_subset_iff.mpr h0)
          rw [if_pos hsub, one_mul]
        · simp [h0]
      rw [sum_congr rfl e, sub_sum, if_pos (Or.inr hc), mul_one]
    · simp only [false_or, if_neg hc, mul_zero]
      refine sum_eq_zero (fun U _ => ?_)
      by_cases ht : t = 0
      · subst ht
        by_cases h0 : 0 ∈ U
        · by_cases he : (U.erase 0).card = 0
          · have hU : U = {0} := by
              rw [card_eq_zero] at he
              rw [← insert_erase h0, he]; rfl
            have hns : ¬ (bs n \ U ⊆ bs (2 * n)) := by
              rw [hU, sdiff_singleton_eq_erase]; exact hc
            rw [if_neg hns, zero_mul]
          · simp [Nat.cast_zero, zero_pow he]
        · simp [h0]
      · simp [ht, hc]

lemma cond_iff (n : ℕ) :
    (bs n).erase 0 ⊆ bs (2 * n) ↔ ∀ j, n.testBit (j + 1) = true → n.testBit j = true := by
  constructor
  · intro h j hj
    have hm : j + 1 ∈ (bs n).erase 0 := mem_erase.mpr ⟨by omega, mem_bs.mpr hj⟩
    obtain ⟨j', hj', h'⟩ := (mem_bs_double n (j + 1)).mp (h hm)
    rwa [show j = j' by omega]
  · intro h i hi
    obtain ⟨hi0, hin⟩ := mem_erase.mp hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hi0)
    rw [mem_bs_double]
    exact ⟨j, by omega, h j (by rw [add_comm]; exact mem_bs.mp hin)⟩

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

lemma odd_iff_zmod (x : ℤ) : Odd x ↔ (x : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.symm

/-- Odd `n`, odd chain length: `G_t(n)` is odd exactly for `n = 2^a - 1`. -/
theorem odd_Gch_odd (t : ℕ) (hn : n % 2 = 1) (ht : t % 2 = 1) :
    Odd (Gch R n t n) ↔ ∃ a, n = 2 ^ a - 1 := by
  rw [odd_iff_zmod, Gch_mod_two R n t n subset_rfl, ← closure_iff, ← cond_iff]
  have h0 : 0 ∈ bs n := (zero_mem_bs n).mpr hn
  have htz : (t : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod, ht]; rfl
  have htne : t ≠ 0 := by omega
  rw [if_pos h0, htz, one_pow, one_mul]
  by_cases hc : (bs n).erase 0 ⊆ bs (2 * n)
  · simp [hc]
  · simp [hc, htne]

/-- Odd `n`, even chain length: `G_t(n)` is odd exactly for `n = 1`. -/
theorem odd_Gch_even (t : ℕ) (hn : n % 2 = 1) (ht : t % 2 = 0) :
    Odd (Gch R n t n) ↔ n = 1 := by
  rw [odd_iff_zmod, Gch_mod_two R n t n subset_rfl]
  have h0 : 0 ∈ bs n := (zero_mem_bs n).mpr hn
  have htz : (t : ZMod 2) = 0 := by
    rw [← ZMod.natCast_mod, ht]; rfl
  rw [if_pos h0, htz, one_mul]
  have key : ((bs n).erase 0).card = 0 ↔ n = 1 := by
    rw [card_eq_zero]
    constructor
    · intro he
      have hb : bs n = {0} := by rw [← insert_erase h0, he]; rfl
      rw [← ofs_bs n, hb]; simp [ofs]
    · rintro rfl
      decide
  by_cases he : ((bs n).erase 0).card = 0
  · have hc : (bs n).erase 0 ⊆ bs (2 * n) := by
      rw [card_eq_zero] at he; rw [he]; exact empty_subset _
    rw [he, pow_zero, if_pos (Or.inr hc)]
    simp [key.mp he]
  · rw [zero_pow he, zero_mul]
    simp only [zero_ne_one, false_iff]
    exact fun h => he (key.mpr h)

end LeanProofs.OCP.CatalanTriangleParity
