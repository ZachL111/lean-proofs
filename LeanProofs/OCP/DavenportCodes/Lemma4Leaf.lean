import LeanProofs.OCP.DavenportCodes.Lemma4Tables


namespace LeanProofs.OCP.DavenportCodes.L4

open Finset

theorem leaf_eq (M S s : ℕ) : leaf M S s =
    popc (andMasks (M + (wl 10 (bdet S 0) + (wl 11 (bdet S 1) + wl 12 (bdet S 2)))) 26) *
      2 ^ (21 * (s + (nz (bdet S 0) + (nz (bdet S 1) + nz (bdet S 2))))) := by
  simp only [leaf, force_eq]; rfl

theorem testBit_andMasks (M h : ℕ) : ∀ n, Nat.testBit (andMasks M n) h = true ↔
    h < 27 ∧ ∀ x < n, Nat.testBit (km (x + 1) (dig5 M (x + 1))) h = true
  | 0 => by
    change Nat.testBit (2 ^ 27 - 1) h = true ↔ _
    rw [Nat.testBit_two_pow_sub_one]; simp
  | n + 1 => by
    change Nat.testBit (andMasks M n &&& km (n + 1) (dig5 M (n + 1))) h = true ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_andMasks M h n]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun x hx => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
      · exact h2 x hx
      · exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun x hx => h2 x (by omega)⟩, h2 n (by omega)⟩

theorem popc_eq (A : ℕ) : popc A = ((range 27).filter fun h => Nat.testBit A h = true).card := by
  rw [popc, rsum_eq, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun h _ => ?_
  change (A >>> h) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (A / 2 ^ h) with e | e <;> simp [e]

/-- Coefficient of form `l` at the digit string `a`. -/
def Sa (a : ℕ) : ℕ := ∑ l ∈ range 10, fl l (d3 a l)

def bv (a l : ℕ) : ℕ := if l < 10 then d3 a l else bdet (Sa a) (l - 10)

theorem bv_lt (a l : ℕ) : bv a l < 3 := by
  unfold bv; split_ifs
  · exact d3_lt a l
  · exact Nat.mod_lt _ (by norm_num)

theorem fN_sum_lt : ∀ j : Fin 3, ∑ l ∈ range 10, 2 * fN l j < 32 := by decide

theorem fN_le : ∀ (l : Fin 13) (j : Fin 3), fN l j ≤ 2 := by decide

theorem Sa_digit (a j : ℕ) (hj : j < 3) : dig5 (Sa a) j = ∑ l ∈ range 10, d3 a l * fN l j := by
  set c : ℕ → ℕ := fun j => if j < 3 then ∑ l ∈ range 10, d3 a l * fN l j else 0 with hc
  have hS : Sa a = ∑ j ∈ range 3, c j * 32 ^ j := by
    rw [Sa]
    have e : ∀ l ∈ range 10, fl l (d3 a l) = ∑ j ∈ range 3, d3 a l * fN l j * 32 ^ j := by
      intro l hl
      rw [mem_range] at hl
      have := fl_table ⟨l, hl⟩ ⟨d3 a l, d3_lt a l⟩
      simpa [rsum_eq] using this
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [hc, if_pos hj, sum_mul]
  have hlt : ∀ j, c j < 32 := by
    intro j
    simp only [hc]
    split_ifs with h
    · refine lt_of_le_of_lt (sum_le_sum fun l hl => ?_) (fN_sum_lt ⟨j, h⟩)
      exact Nat.mul_le_mul_right _ (by have := d3_lt a l; omega)
    · norm_num
  rw [dig5_eq, hS, digit_pack 32 c hlt 3 j hj]
  simp [hc, hj]

/-- `∑_l w(b_l, l(x))` at the digit string `a`. -/
def Mx (a x : ℕ) : ℕ := ∑ l ∈ range 13, w (bv a l) (dotN l x)

theorem Mx_le (a x : ℕ) : Mx a x ≤ 26 := by
  unfold Mx
  calc ∑ l ∈ range 13, w (bv a l) (dotN l x) ≤ ∑ l ∈ range 13, 2 := sum_le_sum fun l _ => w_le _ _
    _ = 26 := by simp

/-- The accumulator `M` at the leaf of `a`. -/
def Mfull (a : ℕ) : ℕ := (∑ l ∈ range 10, wl l (d3 a l)) +
  (wl 10 (bdet (Sa a) 0) + (wl 11 (bdet (Sa a) 1) + wl 12 (bdet (Sa a) 2)))

theorem Mfull_eq (a : ℕ) : Mfull a = ∑ x ∈ range 27, Mx a x * 32 ^ x := by
  have e1 : Mfull a = ∑ l ∈ range 13, wl l (bv a l) := by
    rw [show (13 : ℕ) = 10 + 3 from rfl, sum_range_add]
    have h10 : ∑ l ∈ range 10, wl l (bv a l) = ∑ l ∈ range 10, wl l (d3 a l) :=
      sum_congr rfl fun l hl => by rw [bv, if_pos (mem_range.mp hl)]
    rw [h10]
    simp [sum_range_succ, bv, Mfull, add_assoc]
  rw [e1]
  have e2 : ∀ l ∈ range 13, wl l (bv a l) = ∑ x ∈ range 27, w (bv a l) (dotN l x) * 32 ^ x := by
    intro l hl
    have := wl_table ⟨l, mem_range.mp hl⟩ ⟨bv a l, bv_lt a l⟩
    simpa [rsum_eq] using this
  rw [sum_congr rfl e2, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Mx, sum_mul]

theorem Mfull_digit (a x : ℕ) (hx : x < 27) : dig5 (Mfull a) x = Mx a x := by
  rw [dig5_eq, Mfull_eq, digit_pack 32 (Mx a) (fun y => by have := Mx_le a y; omega) 27 x hx]

/-- The support at the digit string `a`. -/
def suppA (a : ℕ) : ℕ := (∑ l ∈ range 10, nz (d3 a l)) + (nz (bdet (Sa a) 0) + (nz (bdet (Sa a) 1) + nz (bdet (Sa a) 2)))

/-- The count of forms `h` at the digit string `a`. -/
def cntA (a : ℕ) : ℕ :=
  (Finset.filter (fun h : ℕ => ∀ x : ℕ, x < 27 → 1 ≤ x → (hdN h x + (Mx a x + 14) / 3 % 3) % 3 ≠ 0) (range 27)).card

theorem cntA_le (a : ℕ) : cntA a ≤ 27 := by
  unfold cntA
  exact (card_filter_le _ _).trans (by simp)

theorem leaf_at (a : ℕ) : leaf (0 + ∑ l ∈ range 10, wl l (d3 a l)) (0 + ∑ l ∈ range 10, fl l (d3 a l))
    (0 + ∑ l ∈ range 10, nz (d3 a l)) = cntA a * 2 ^ (21 * suppA a) := by
  simp only [zero_add]
  rw [leaf_eq]
  show popc (andMasks (Mfull a) 26) * 2 ^ (21 * suppA a) = _
  congr 1
  rw [popc_eq, cntA]
  congr 1
  refine filter_congr fun h hh => ?_
  rw [mem_range] at hh
  rw [testBit_andMasks]
  constructor
  · rintro ⟨_, H⟩ x hx2 hx1
    have := H (x - 1) (by omega)
    rw [show x - 1 + 1 = x by omega, Mfull_digit a x hx2, km_table x _ h hx2 (by have := Mx_le a x; omega) hh] at this
    simpa using this
  · intro H
    refine ⟨hh, fun x hx => ?_⟩
    rw [Mfull_digit a (x + 1) (by omega), km_table (x + 1) _ h (by omega) (by have := Mx_le a (x + 1); omega) hh]
    simpa using H (x + 1) (by omega) (by omega)

/-- The whole enumeration as a sum over digit strings. -/
theorem node10_eq : node 10 0 0 0 = ∑ a ∈ range (3 ^ 10), cntA a * 2 ^ (21 * suppA a) := by
  rw [node_eq]
  exact sum_congr rfl fun a _ => leaf_at a

end LeanProofs.OCP.DavenportCodes.L4
