import LeanProofs.OCP.GuoZengParity.Chain
import LeanProofs.OCP.GuoZengParity.Bits

/-!
Copied from open-conjectures-public problems/guo-zeng-parity/lean/GZParity/Count.lean at commit ba5d7c6
(namespace and imports changed only).

# Counting odd chains modulo two
-/

namespace LeanProofs.OCP.GuoZengParity
open Finset

section core
variable {R : Type*} [CommRing R]

lemma core_sum (B Z : Finset ℕ) (α β : R) :
    ∑ U ∈ Z.powerset, (if Z \ U ⊆ B then (1 : R) else 0) * α ^ (U ∩ B).card * β ^ (U \ B).card
      = (α + 1) ^ (Z ∩ B).card * β ^ (Z \ B).card := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert x Z hx ih =>
    rw [Finset.sum_powerset_insert hx]
    have hU : ∀ U ∈ Z.powerset, x ∉ U := fun U hU h => hx (mem_powerset.mp hU h)
    by_cases hxB : x ∈ B
    · have e1 : ∀ U ∈ Z.powerset,
          (if insert x Z \ U ⊆ B then (1 : R) else 0) * α ^ (U ∩ B).card * β ^ (U \ B).card
            = (if Z \ U ⊆ B then (1 : R) else 0) * α ^ (U ∩ B).card * β ^ (U \ B).card := by
        intro U hU'
        simp only [insert_sdiff_of_notMem _ (hU U hU'), insert_subset_iff, hxB, true_and]
      have e2 : ∀ U ∈ Z.powerset,
          (if insert x Z \ insert x U ⊆ B then (1 : R) else 0) * α ^ (insert x U ∩ B).card
              * β ^ (insert x U \ B).card
            = α * ((if Z \ U ⊆ B then (1 : R) else 0) * α ^ (U ∩ B).card * β ^ (U \ B).card) := by
        intro U hU'
        have hxU := hU U hU'
        rw [insert_sdiff_insert, sdiff_insert_of_notMem hx, insert_inter_of_mem hxB,
          card_insert_of_notMem (fun h => hxU (mem_inter.mp h).1), insert_sdiff_of_mem _ hxB]
        ring
      rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ih, insert_inter_of_mem hxB,
        card_insert_of_notMem (fun h => hx (mem_inter.mp h).1), insert_sdiff_of_mem _ hxB]
      ring
    · have e1 : ∀ U ∈ Z.powerset,
          (if insert x Z \ U ⊆ B then (1 : R) else 0) * α ^ (U ∩ B).card * β ^ (U \ B).card
            = 0 := by
        intro U hU'
        simp [insert_sdiff_of_notMem _ (hU U hU'), insert_subset_iff, hxB]
      have e2 : ∀ U ∈ Z.powerset,
          (if insert x Z \ insert x U ⊆ B then (1 : R) else 0) * α ^ (insert x U ∩ B).card
              * β ^ (insert x U \ B).card
            = β * ((if Z \ U ⊆ B then (1 : R) else 0) * α ^ (U ∩ B).card * β ^ (U \ B).card) := by
        intro U hU'
        have hxU := hU U hU'
        rw [insert_sdiff_insert, sdiff_insert_of_notMem hx, insert_inter_of_notMem hxB,
          insert_sdiff_of_notMem _ hxB,
          card_insert_of_notMem (fun h => hxU (mem_sdiff.mp h).1)]
        ring
      rw [sum_congr rfl e1, sum_congr rfl e2, sum_const_zero, zero_add, ← mul_sum, ih,
        insert_inter_of_notMem hxB, insert_sdiff_of_notMem _ hxB,
        card_insert_of_notMem (fun h => hx (mem_sdiff.mp h).1)]
      ring

lemma core_bracket (S B Z : Finset ℕ) (hZ : Z ⊆ S) (α β : R) :
    ∑ U ∈ Z.powerset, (if S \ U ⊆ B then (1 : R) else 0) * α ^ (U ∩ B).card * β ^ (U \ B).card
      = (if S \ Z ⊆ B then (1 : R) else 0) * ((α + 1) ^ (Z ∩ B).card * β ^ (Z \ B).card) := by
  rw [← core_sum, mul_sum]
  refine sum_congr rfl (fun U hU => ?_)
  have hUZ := mem_powerset.mp hU
  have key : S \ U ⊆ B ↔ S \ Z ⊆ B ∧ Z \ U ⊆ B := by
    simp only [Finset.subset_iff, mem_sdiff]
    constructor
    · intro h
      exact ⟨fun x hx => h ⟨hx.1, fun hxU => hx.2 (hUZ hxU)⟩,
        fun x hx => h ⟨hZ hx.1, hx.2⟩⟩
    · rintro ⟨h1, h2⟩ x ⟨hxS, hxU⟩
      by_cases hxZ : x ∈ Z
      · exact h2 ⟨hxZ, hxU⟩
      · exact h1 ⟨hxS, hxZ⟩
  rw [if_congr key rfl rfl, ite_and]
  split_ifs <;> simp

end core

lemma ecoef_mod_two (alt : Bool) (r u : ℕ) :
    ((ecoef alt r u : ℤ) : ZMod 2) = ((ecoef alt 0 u : ℤ) : ZMod 2) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    have h2 : (2 : ZMod 2) = 0 := by decide
    have h4 : (4 : ZMod 2) = 0 := by decide
    show ((((2 * u + 1) ^ 2 * ecoef alt r u - 4 * u ^ 2 * ecoef alt r (u - 1) : ℤ)) : ZMod 2) = _
    push_cast
    rw [ih, ih, h2, h4]
    ring

lemma bracket_idem {P : Prop} [Decidable P] (x : ZMod 2) :
    (if P then (1 : ZMod 2) else 0) * ((if P then (1 : ZMod 2) else 0) * x)
      = (if P then (1 : ZMod 2) else 0) * x := by
  split_ifs <;> simp

/-- The chain sums modulo two, for `z` whose bits lie among those of `n`. -/
theorem Gch_mod_two (alt : Bool) (r n t z : ℕ) (hz : bs z ⊆ bs n) :
    (if bs n \ bs z ⊆ bs (2 * n + 1) then (1 : ZMod 2) else 0) * ((Gch alt r n t z : ℤ) : ZMod 2)
      = (if bs n \ bs z ⊆ bs (2 * n + 1) then (1 : ZMod 2) else 0)
        * (((if alt then 1 else 0) + (t : ZMod 2)) ^ (bs z ∩ bs (2 * n + 1)).card
          * (if alt then (1 : ZMod 2) else 0) ^ (bs z \ bs (2 * n + 1)).card) := by
  induction t generalizing z with
  | zero =>
    congr 1
    simp only [Gch]
    push_cast
    have hs := sum_choose_mod_two z
      (fun u => ((n.choose u : ℕ) : ZMod 2) * ((ecoef alt r u : ℤ) : ZMod 2))
    simp only [← mul_assoc] at hs
    rw [hs]
    have hterm : ∀ U ∈ (bs z).powerset,
        ((n.choose (ofs U) : ℕ) : ZMod 2) * ((ecoef alt r (ofs U) : ℤ) : ZMod 2)
          = if alt then (if U = ∅ then 1 else 0) else 1 := by
      intro U hU
      rw [choose_mod_two, bs_ofs, if_pos (subset_trans (mem_powerset.mp hU) hz), one_mul,
        ecoef_mod_two]
      cases alt <;> simp [ecoef, ofs_eq_zero]
    rw [sum_congr rfl hterm]
    cases alt with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, if_false, sum_const, card_powerset, nsmul_eq_mul, mul_one,
        add_zero, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_add, card_inter_add_card_sdiff]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2]
  | succ t ih =>
    simp only [Gch]
    push_cast
    have hs := sum_choose_mod_two z
      (fun u => (((2 * n + 1).choose (n - u) : ℕ) : ZMod 2) * ((Gch alt r n t u : ℤ) : ZMod 2))
    simp only [← mul_assoc] at hs
    rw [hs]
    have hterm : ∀ U ∈ (bs z).powerset,
        (((2 * n + 1).choose (n - ofs U) : ℕ) : ZMod 2) * ((Gch alt r n t (ofs U) : ℤ) : ZMod 2)
          = (if bs n \ U ⊆ bs (2 * n + 1) then (1 : ZMod 2) else 0)
            * (((if alt then 1 else 0) + (t : ZMod 2)) ^ (U ∩ bs (2 * n + 1)).card
              * (if alt then (1 : ZMod 2) else 0) ^ (U \ bs (2 * n + 1)).card) := by
      intro U hU
      have hUn : bs (ofs U) ⊆ bs n := by rw [bs_ofs]; exact subset_trans (mem_powerset.mp hU) hz
      have := ih (ofs U) hUn
      rw [bs_ofs] at this
      rw [choose_mod_two, bs_sub hUn, bs_ofs]
      exact this
    rw [sum_congr rfl hterm]
    have hc := core_bracket (R := ZMod 2) (bs n) (bs (2 * n + 1)) (bs z) hz
      ((if alt then 1 else 0) + (t : ZMod 2)) (if alt then (1 : ZMod 2) else 0)
    simp only [mul_assoc] at hc ⊢
    rw [hc, bracket_idem]
    ring_nf

theorem Gch_top_mod_two (alt : Bool) (r n t : ℕ) :
    ((Gch alt r n t n : ℤ) : ZMod 2)
      = ((if alt then 1 else 0) + (t : ZMod 2)) ^ (bs n ∩ bs (2 * n + 1)).card
          * (if alt then (1 : ZMod 2) else 0) ^ (bs n \ bs (2 * n + 1)).card := by
  have := Gch_mod_two alt r n t n le_rfl
  simpa using this

lemma odd_iff_zmod (x : ℤ) : Odd x ↔ (x : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.symm

theorem odd_Gch_pos (r n a : ℕ) (ha : 1 ≤ a) :
    Odd (Gch false r n (2 * a - 1) n) ↔ bs n ⊆ bs (2 * n + 1) := by
  rw [odd_iff_zmod, Gch_top_mod_two]
  have ht : ((2 * a - 1 : ℕ) : ZMod 2) = 1 := by
    rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]; ring
  simp only [Bool.false_eq_true, if_false, zero_add, ht, one_pow, one_mul]
  rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]
  rcases Nat.eq_zero_or_pos (bs n \ bs (2 * n + 1)).card with h | h
  · simp [h]
  · rw [zero_pow (by omega)]
    simp only [zero_ne_one, false_iff]
    omega

theorem odd_Gch_alt (r n a : ℕ) (ha : 1 ≤ a) :
    Odd (Gch true r n (2 * a - 1) n) ↔ bs n ∩ bs (2 * n + 1) = ∅ := by
  rw [odd_iff_zmod, Gch_top_mod_two]
  have ht : (1 : ZMod 2) + ((2 * a - 1 : ℕ) : ZMod 2) = 0 := by
    rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]; ring_nf; decide
  simp only [if_true, ht, one_pow, mul_one]
  rw [← card_eq_zero]
  rcases Nat.eq_zero_or_pos (bs n ∩ bs (2 * n + 1)).card with h | h
  · simp [h]
  · rw [zero_pow (by omega)]
    simp only [zero_ne_one, false_iff]
    omega

end LeanProofs.OCP.GuoZengParity
