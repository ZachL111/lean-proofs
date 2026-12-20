import LeanProofs.OCP.DavenportCodes.Lemma4Leaf
import LeanProofs.OCP.DavenportCodes.Lemma4Total
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination


namespace LeanProofs.OCP.DavenportCodes.L4

open Finset Matrix

/-- The coefficients on the three coordinate projections determined by the others. -/
def detPart (b' : Fin 10 → ZMod 3) (j : Fin 3) : ZMod 3 := -∑ i : Fin 10, b' i * formL (Fin.castAdd 3 i) j

/-- Extension of a choice on the first ten forms by the determined coefficients. -/
def ext (b' : Fin 10 → ZMod 3) : Fin 13 → ZMod 3 := Fin.append b' (detPart b')

def restr (b : Fin 13 → ZMod 3) : Fin 10 → ZMod 3 := fun i => b (Fin.castAdd 3 i)

theorem formL_natAdd : ∀ j' j : Fin 3, formL (Fin.natAdd 10 j') j = if j' = j then 1 else 0 := by decide

theorem lin_apply (b : Fin 13 → ZMod 3) (j : Fin 3) :
    (∑ l, b l • formL l) j = (∑ i : Fin 10, b (Fin.castAdd 3 i) * formL (Fin.castAdd 3 i) j) + b (Fin.natAdd 10 j) := by
  rw [Finset.sum_apply]
  change ∑ l : Fin (10 + 3), b l * formL l j = _
  rw [Fin.sum_univ_add]
  congr 1
  simp [formL_natAdd]

theorem fin13_cases (l : Fin 13) : (∃ i : Fin 10, l = Fin.castAdd 3 i) ∨ ∃ j : Fin 3, l = Fin.natAdd 10 j := by
  rcases Nat.lt_or_ge l 10 with h | h
  · exact Or.inl ⟨⟨l, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨l - 10, by omega⟩, Fin.ext (by simp; omega)⟩

theorem lin_iff (b : Fin 13 → ZMod 3) : ∑ l, b l • formL l = 0 ↔ ∀ j, b (Fin.natAdd 10 j) = detPart (restr b) j := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [lin_apply, detPart, restr, Pi.zero_apply]
  constructor <;> intro h <;> linear_combination h

theorem restr_ext (b' : Fin 10 → ZMod 3) : restr (ext b') = b' := by
  funext i; simp [restr, ext]

theorem lin_ext (b' : Fin 10 → ZMod 3) : ∑ l, ext b' l • formL l = 0 := by
  rw [lin_iff, restr_ext]; intro j; simp [ext]

theorem ext_restr {b : Fin 13 → ZMod 3} (h : ∑ l, b l • formL l = 0) : ext (restr b) = b := by
  rw [lin_iff] at h
  funext l
  rcases fin13_cases l with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp [ext, restr]
  · simp [ext, h j]

/-- The choice on the first ten forms given by the digits of `a`. -/
def dec (a : ℕ) : Fin 10 → ZMod 3 := fun i => ((d3 a i : ℕ) : ZMod 3)

theorem neg_val (n : ℕ) : (-(n : ZMod 3)).val = (3 - n % 3) % 3 := by
  rw [← ZMod.natCast_mod]
  have h : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize n % 3 = r at h ⊢
  interval_cases r <;> decide

theorem formL_cast (l : Fin 13) (j : Fin 3) : formL l j = ((fN l j : ℕ) : ZMod 3) := by
  rw [← formL_val, ZMod.natCast_zmod_val]

theorem ext_val (a : ℕ) (l : Fin 13) : (ext (dec a) l).val = bv a l := by
  rcases fin13_cases l with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp only [ext, Fin.append_left, dec, Fin.val_castAdd, bv, if_pos i.isLt]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (d3_lt a i)]
  · simp only [ext, Fin.append_right, Fin.val_natAdd, bv, show ¬ (10 + (j : ℕ) < 10) by omega, if_false,
      show 10 + (j : ℕ) - 10 = j by omega]
    have e : detPart (dec a) j = -(((∑ l ∈ range 10, d3 a l * fN l j : ℕ)) : ZMod 3) := by
      rw [detPart]
      congr 1
      push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun l => ((d3 a l : ℕ) : ZMod 3) * ((fN l j : ℕ) : ZMod 3)) 10]
      refine sum_congr rfl fun i _ => ?_
      rw [dec, formL_cast]; rfl
    rw [e, ← Sa_digit a j j.isLt, neg_val]; rfl

theorem nz_eq (u : ℕ) : nz u = if u = 0 then 0 else 1 := by
  rcases u with _ | u
  · rfl
  · show cond (Nat.beq (u + 1) 0) 0 1 = if u + 1 = 0 then 0 else 1
    rw [if_neg (Nat.succ_ne_zero u)]; rfl

theorem supp_ext (a : ℕ) : suppL (ext (dec a)) = suppA a := by
  rw [suppL, card_eq_sum_ones, sum_filter]
  have e : ∀ l : Fin 13, (if ext (dec a) l ≠ 0 then 1 else 0) = nz (bv a l) := by
    intro l
    rw [nz_eq, ← ext_val]
    by_cases h : ext (dec a) l = 0
    · simp [h]
    · have h' : (ext (dec a) l).val ≠ 0 := fun h' => h ((ZMod.val_eq_zero _).mp h')
      simp [h, h']
  rw [sum_congr rfl fun l _ => e l, Fin.sum_univ_eq_sum_range (fun l => nz (bv a l)) 13,
    show (13 : ℕ) = 10 + 3 from rfl, sum_range_add]
  have h10 : ∑ l ∈ range 10, nz (bv a l) = ∑ l ∈ range 10, nz (d3 a l) :=
    sum_congr rfl fun l hl => by rw [bv, if_pos (mem_range.mp hl)]
  rw [h10]
  simp [sum_range_succ, bv, suppA, add_assoc]

/-- The second condition of (profile). -/
def P2 (b : Fin 13 → ZMod 3) (h : Fin 3 → ZMod 3) : Prop :=
  ∀ x : Fin 3 → ZMod 3, x ≠ 0 → h ⬝ᵥ x + (((∑ l, bal3 (b l) * bal3 (formL l ⬝ᵥ x)) / 3 : ℤ) : ZMod 3) ≠ 0

theorem profile_iff (b : Fin 13 → ZMod 3) (h : Fin 3 → ZMod 3) :
    Profile b h ↔ ∑ l, b l • formL l = 0 ∧ P2 b h := Iff.rfl

theorem numer_eq (a xc : ℕ) (hx : xc < 27) :
    ∑ l, bal3 (ext (dec a) l) * bal3 (formL l ⬝ᵥ vec3 xc) = (Mx a xc : ℤ) - 13 := by
  have e : ∀ l : Fin 13, bal3 (ext (dec a) l) * bal3 (formL l ⬝ᵥ vec3 xc) = ((w (bv a l) (dotN l xc) : ℕ) : ℤ) - 1 := by
    intro l
    rw [bal_mul, ext_val, show (formL l ⬝ᵥ vec3 xc).val = dotN l xc from dot_val l ⟨xc, hx⟩]
  rw [sum_congr rfl fun l _ => e l, Fin.sum_univ_eq_sum_range (fun l => ((w (bv a l) (dotN l xc) : ℕ) : ℤ) - 1) 13,
    sum_sub_distrib, Mx]
  push_cast
  simp

theorem intdiv_val (M : ℕ) : ((((M : ℤ) - 13) / 3 : ℤ) : ZMod 3).val = (M + 14) / 3 % 3 := by
  have h := ZMod.val_intCast (n := 3) (((M : ℤ) - 13) / 3)
  have : (((M + 14) / 3 % 3 : ℕ) : ℤ) = ((M : ℤ) - 13) / 3 % 3 := by omega
  omega

theorem add_ne_zero_iff (A B : ZMod 3) : A + B ≠ 0 ↔ (A.val + B.val) % 3 ≠ 0 := by
  rw [Ne, ← ZMod.val_eq_zero, ZMod.val_add]

theorem P2_iff (a hc : ℕ) (hh : hc < 27) :
    P2 (ext (dec a)) (vec3 hc) ↔ ∀ x : ℕ, x < 27 → 1 ≤ x → (hdN hc x + (Mx a x + 14) / 3 % 3) % 3 ≠ 0 := by
  have key : ∀ xc, xc < 27 → (vec3 hc ⬝ᵥ vec3 xc +
      (((∑ l, bal3 (ext (dec a) l) * bal3 (formL l ⬝ᵥ vec3 xc)) / 3 : ℤ) : ZMod 3) ≠ 0 ↔
      (hdN hc xc + (Mx a xc + 14) / 3 % 3) % 3 ≠ 0) := by
    intro xc hx
    rw [add_ne_zero_iff, numer_eq a xc hx, intdiv_val, show (vec3 hc ⬝ᵥ vec3 xc).val = hdN hc xc from
      hdot_val ⟨hc, hh⟩ ⟨xc, hx⟩]
  constructor
  · intro H xc hx h1
    rw [← key xc hx]
    refine H _ fun h0 => ?_
    have := code_vec3 ⟨xc, hx⟩
    simp only at this
    rw [h0, (code_eq_zero 0).mpr rfl] at this
    omega
  · intro H x hx
    have e := vec3_code x
    rw [← e]
    refine (key _ (code_lt x)).mpr (H _ (code_lt x) ?_)
    by_contra h0
    exact hx ((code_eq_zero x).mp (by omega))

open Classical in
theorem cnt_ext (a : ℕ) : (univ.filter fun h => P2 (ext (dec a)) h).card = cntA a := by
  rw [cntA]
  refine card_nbij' code vec3 ?_ ?_ ?_ ?_
  · intro h hh
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hh
    simp only [coe_filter, mem_range, Set.mem_setOf_eq]
    refine ⟨code_lt h, ?_⟩
    rw [← P2_iff a _ (code_lt h), vec3_code]; exact hh
  · intro c hc
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    exact (P2_iff a c hc.1).mpr hc.2
  · intro h _; exact vec3_code h
  · intro c hc
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hc
    exact code_vec3 ⟨c, hc.1⟩

/-- Base-3 coding of the ten free coefficients. -/
def eqv : (Fin 10 → ZMod 3) ≃ Fin (3 ^ 10) := finFunctionFinEquiv

theorem eqv_digit (b' : Fin 10 → ZMod 3) (i : Fin 10) : ((eqv b' : ℕ) / 3 ^ (i : ℕ) % 3) = (b' i).val := by
  have h := finFunctionFinEquiv_symm_apply_val (m := 3) (n := 10) (eqv b') i
  have h2 : (finFunctionFinEquiv (m := 3) (n := 10)).symm (eqv b') = (b' : Fin 10 → Fin 3) :=
    Equiv.symm_apply_apply _ _
  rw [h2] at h
  exact h.symm

theorem dec_eqv (b' : Fin 10 → ZMod 3) : dec (eqv b' : ℕ) = b' := by
  funext i
  rw [dec, d3, eqv_digit]
  exact ZMod.natCast_zmod_val (b' i)

open Classical in
theorem count_eq (s : ℕ) :
    (univ.filter fun p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3) => Profile p.1 p.2 ∧ suppL p.1 = s).card =
      ∑ a ∈ range (3 ^ 10), if suppA a = s then cntA a else 0 := by
  -- sum over b of the number of h
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  have e1 : ∀ b : Fin 13 → ZMod 3, (∑ h : Fin 3 → ZMod 3, if Profile b h ∧ suppL b = s then 1 else 0) =
      if ∑ l, b l • formL l = 0 then (if suppL b = s then (univ.filter fun h => P2 b h).card else 0) else 0 := by
    intro b
    simp only [profile_iff]
    split_ifs with h1 h2
    · rw [card_eq_sum_ones, sum_filter]; simp [h1, h2]
    · simp [h2]
    · simp [h1]
  rw [sum_congr rfl fun b _ => e1 b, ← sum_filter]
  rw [sum_nbij' restr ext (t := univ)
    (g := fun b' => if suppL (ext b') = s then (univ.filter fun h => P2 (ext b') h).card else 0)
    (fun _ _ => mem_univ _) (fun b' _ => by simp [lin_ext]) (fun b hb => ext_restr (mem_filter.mp hb).2)
    (fun b' _ => restr_ext b') (fun b hb => by rw [ext_restr (mem_filter.mp hb).2])]
  rw [Fintype.sum_equiv eqv
    (fun b' => if suppL (ext b') = s then (univ.filter fun h => P2 (ext b') h).card else 0)
    (fun c : Fin (3 ^ 10) => if suppA c = s then cntA c else 0)
    (fun b' => by
      try simp only []
      rw [← supp_ext, ← cnt_ext, dec_eqv])]
  exact Fin.sum_univ_eq_sum_range (fun a => if suppA a = s then cntA a else 0) (3 ^ 10)

theorem suppA_le (a : ℕ) : suppA a ≤ 13 := by
  have h1 : ∀ u, nz u ≤ 1 := fun u => by rw [nz_eq]; split_ifs <;> omega
  have h2 : ∑ l ∈ range 10, nz (d3 a l) ≤ 10 :=
    (sum_le_sum fun l _ => h1 _).trans (by simp)
  unfold suppA
  have := h1 (bdet (Sa a) 0); have := h1 (bdet (Sa a) 1); have := h1 (bdet (Sa a) 2)
  omega

/-- The count of pairs of support `s`, from the total of the enumeration. -/
theorem count_digit (s : ℕ) (hs : s < 14) :
    (∑ a ∈ range (3 ^ 10), if suppA a = s then cntA a else 0) = TOTAL / (2 ^ 21) ^ s % 2 ^ 21 := by
  set C : ℕ → ℕ := fun s => ∑ a ∈ range (3 ^ 10), if suppA a = s then cntA a else 0 with hC
  have hCle : ∀ t, C t ≤ ∑ a ∈ range (3 ^ 10), cntA a := fun t =>
    sum_le_sum fun a _ => by split_ifs <;> omega
  have hsum : ∑ a ∈ range (3 ^ 10), cntA a ≤ 3 ^ 10 * 27 :=
    (sum_le_sum fun a _ => cntA_le a).trans (by simp)
  have hlt : ∀ t, C t < 2 ^ 21 := fun t => by have := hCle t; omega
  have hT : TOTAL = ∑ t ∈ range 14, C t * (2 ^ 21) ^ t := by
    rw [← node10_val, node10_eq]
    simp only [hC, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq (range 14) (suppA a) (fun t => cntA a * (2 ^ 21) ^ t), if_pos (mem_range.mpr (by
      have := suppA_le a; omega)), pow_mul]
  rw [hT, digit_pack (2 ^ 21) C hlt 14 s hs]

open Classical in
theorem lemma_4_counts : ∀ s : ℕ,
    (Finset.univ.filter fun p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3) =>
      Profile p.1 p.2 ∧ suppL p.1 = s).card =
      if s = 7 then 3744 else if s = 10 then 3744 else if s = 13 then 288 else 0 := by
  intro s
  rw [count_eq]
  rcases Nat.lt_or_ge s 14 with hs | hs
  · rw [count_digit s hs]
    interval_cases s <;> rfl
  · rw [sum_eq_zero fun a _ => if_neg (by have := suppA_le a; omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end LeanProofs.OCP.DavenportCodes.L4
