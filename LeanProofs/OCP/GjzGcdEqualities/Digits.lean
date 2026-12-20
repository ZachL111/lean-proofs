import LeanProofs.OCP.GjzGcdEqualities.Chain
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic


namespace LeanProofs.OCP.GjzGcdEqualities.Digits
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

lemma lucas_zmod (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod p) = ((n % p).choose (k % p) : ℕ) * ((n / p).choose (k / p) : ℕ) := by
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [← ZMod.natCast_eq_natCast_iff] at this
  exact_mod_cast this

lemma sub_digits {X w : ℕ} (hw : w ≤ X) (h : w % p ≤ X % p) :
    (X - w) % p = X % p - w % p ∧ (X - w) / p = X / p - w / p := by
  have p0 : 0 < p := hp.out.pos
  have h1 := Nat.mod_add_div X p
  have h2 := Nat.mod_add_div w p
  have h3 : w / p ≤ X / p := Nat.div_le_div_right hw
  have hm : p * (X / p - w / p) = p * (X / p) - p * (w / p) := Nat.mul_sub _ _ _
  have hle : p * (w / p) ≤ p * (X / p) := Nat.mul_le_mul_left _ h3
  have e : X - w = (X % p - w % p) + p * (X / p - w / p) := by omega
  have hlt : X % p - w % p < p := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ p0)
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ p0,
    Nat.div_eq_of_lt hlt, zero_add]
  exact ⟨rfl, rfl⟩

/-- One step of Proposition 9: the chain sum factors over the last digit and the rest. -/
theorem chain_lucas (X Y t : ℕ) : ∀ z, z ≤ X → z % p ≤ X % p →
    ((chainFrom X Y t z : ℕ) : ZMod p) =
      (chainFrom (X % p) (Y % p) t (z % p) : ℕ) * (chainFrom (X / p) (Y / p) t (z / p) : ℕ) := by
  have p0 : 0 < p := hp.out.pos
  induction t with
  | zero => intro z _ _; simp [chainFrom]
  | succ t ih =>
    intro z hzX hzp
    simp only [chainFrom]
    push_cast
    -- the factored right side as a double sum
    rw [sum_mul_sum, ← sum_product']
    -- drop the terms with `w % p > z % p`, which vanish mod `p`
    set G : ℕ → ZMod p := fun w => ((z.choose w : ℕ) : ZMod p) * ((Y.choose (X - w) : ℕ) : ZMod p) *
      ((chainFrom X Y t w : ℕ) : ZMod p) with hG
    have hdrop : ∑ w ∈ range (z + 1), G w = ∑ w ∈ (range (z + 1)).filter (fun w => w % p ≤ z % p), G w := by
      rw [sum_filter]
      refine sum_congr rfl fun w _ => ?_
      split_ifs with h
      · rfl
      · simp only [hG]; rw [lucas_zmod z w, Nat.choose_eq_zero_of_lt (by omega)]; simp
    change ∑ w ∈ range (z + 1), G w = _
    rw [hdrop]
    refine sum_nbij' (fun w => (w % p, w / p)) (fun rq => rq.1 + p * rq.2) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_coe, mem_filter, mem_range, mem_product] at hw ⊢
      exact ⟨by omega, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
    · intro rq hrq
      simp only [mem_coe, mem_filter, mem_range, mem_product] at hrq ⊢
      have hr : rq.1 < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp hrq.1) (Nat.mod_lt _ p0)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      refine ⟨?_, by omega⟩
      have h1 := Nat.mod_add_div z p
      have h2 : p * rq.2 ≤ p * (z / p) := Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp hrq.2)
      omega
    · intro w _; simp [Nat.mod_add_div]
    · intro rq hrq
      simp only [mem_coe, mem_filter, mem_range, mem_product] at hrq
      have hr : rq.1 < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp hrq.1) (Nat.mod_lt _ p0)
      ext
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      · simp [Nat.add_mul_div_left _ _ p0, Nat.div_eq_of_lt hr]
    · intro w hw
      simp only [mem_coe, mem_filter, mem_range] at hw
      have hwX : w ≤ X := by omega
      have hwp : w % p ≤ X % p := le_trans hw.2 hzp
      obtain ⟨d1, d2⟩ := sub_digits hwX hwp
      simp only [hG]
      rw [lucas_zmod z w, lucas_zmod Y (X - w), d1, d2, ih w hwX hwp]
      ring

lemma Z_zero_zero (t : ℕ) : Z t 0 0 = 1 := by
  unfold Z
  induction t with
  | zero => rfl
  | succ t ih => simp [chainFrom, ih]

lemma Z_digits_aux (t : ℕ) : ∀ N X Y, X < p ^ N → Y < p ^ N →
    ((Z t X Y : ℕ) : ZMod p) = ∏ i ∈ range N, ((Z t (digit p X i) (digit p Y i) : ℕ) : ZMod p) := by
  have p0 : 0 < p := hp.out.pos
  intro N
  induction N with
  | zero =>
    intro X Y hX hY
    simp at hX hY
    subst hX hY
    simp [Z_zero_zero]
  | succ N ih =>
    intro X Y hX hY
    rw [prod_range_succ']
    have hX' : X / p < p ^ N := by rw [Nat.div_lt_iff_lt_mul p0, ← pow_succ]; exact hX
    have hY' : Y / p < p ^ N := by rw [Nat.div_lt_iff_lt_mul p0, ← pow_succ]; exact hY
    have hd : ∀ n i, digit p n (i + 1) = digit p (n / p) i := by
      intro n i; simp only [digit, pow_succ', Nat.div_div_eq_div_mul]
    simp only [hd]
    rw [← ih _ _ hX' hY']
    unfold Z
    rw [chain_lucas X Y t X le_rfl le_rfl]
    simp [digit, mul_comm]

/-- Proposition 9 (prop:digits). -/
theorem proposition_9 : Proposition_9 := by
  intro p t X Y hp'
  have : Fact p.Prime := ⟨hp'⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have h2 : 1 < p := hp'.one_lt
  apply Z_digits_aux
  · exact lt_of_lt_of_le (Nat.lt_pow_self h2) (Nat.pow_le_pow_right hp'.pos (by omega))
  · exact lt_of_lt_of_le (Nat.lt_pow_self h2) (Nat.pow_le_pow_right hp'.pos (by omega))

lemma double_digit (n i : ℕ) : digit p (2 * n) i = (2 * digit p n i + carry p n i) % p := by
  have p0 : 0 < p ^ i := pow_pos hp.out.pos i
  unfold digit carry
  have h1 := Nat.div_add_mod n (p ^ i)
  have e : 2 * n = (2 * (n % p ^ i)) + p ^ i * (2 * (n / p ^ i)) := by
    calc 2 * n = 2 * (p ^ i * (n / p ^ i) + n % p ^ i) := by rw [h1]
      _ = _ := by ring
  rw [e, Nat.add_mul_div_left _ _ p0]
  have h2 : Nat.ModEq p (2 * (n / p ^ i)) (2 * (n / p ^ i % p)) := ((Nat.mod_modEq _ _).symm).mul_left 2
  have := h2.add_left (2 * (n % p ^ i) / p ^ i)
  rw [Nat.add_comm (2 * (n / p ^ i % p))]; exact this

lemma carry_le (n i : ℕ) : carry p n i ≤ 1 := by
  have p0 : 0 < p ^ i := pow_pos hp.out.pos i
  unfold carry
  have := Nat.mod_lt n p0
  rw [Nat.div_le_iff_le_mul_add_pred p0]
  omega

lemma chainFrom_congr (x Y Y' : ℕ) (h : ∀ c ≤ x, ((Y.choose c : ℕ) : ZMod p) = ((Y'.choose c : ℕ) : ZMod p)) :
    ∀ t z, ((chainFrom x Y t z : ℕ) : ZMod p) = ((chainFrom x Y' t z : ℕ) : ZMod p) := by
  intro t
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    simp only [chainFrom]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    rw [h (x - w) (Nat.sub_le _ _), ih w]

/-- The local factor of a digit: `Z_t(x, y) ≡ ℓ` where `y = (2x+b) mod p`. -/
lemma local_factor (x b t : ℕ) (hx : x < p) :
    ((Z t x ((2 * x + b) % p) : ℕ) : ZMod p) = ((Z t x (2 * x + b) : ℕ) : ZMod p) := by
  unfold Z
  apply chainFrom_congr
  intro c hc
  rw [lucas_zmod (2 * x + b) c, Nat.mod_eq_of_lt (lt_of_le_of_lt hc hx), Nat.div_eq_of_lt (lt_of_le_of_lt hc hx)]
  simp

/-- Theorem 10 (thm:digits, digit factorization). -/
theorem theorem_10 : Theorem_10 := by
  intro p n s hp' hs
  have : Fact p.Prime := ⟨hp'⟩
  have p1 : 1 < p := hp'.one_lt
  rw [← ZMod.intCast_eq_intCast_iff, (Chain.proposition_7.2.2 n s hs).2.1]
  push_cast
  rw [Z_digits_aux (s - 2) (2 * n + 1) n (2 * n)
    (lt_of_lt_of_le (Nat.lt_pow_self p1) (Nat.pow_le_pow_right hp'.pos (by omega)))
    (lt_of_lt_of_le (Nat.lt_pow_self p1) (Nat.pow_le_pow_right hp'.pos (by omega)))]
  refine prod_congr rfl fun i _ => ?_
  rw [double_digit, local_factor (digit p n i) (carry p n i) (s - 2) (Nat.mod_lt _ hp'.pos)]
  rfl

end LeanProofs.OCP.GjzGcdEqualities.Digits
