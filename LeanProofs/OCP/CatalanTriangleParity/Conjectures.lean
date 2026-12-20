import LeanProofs.OCP.CatalanTriangleParity.Count
import LeanProofs.OCP.CatalanTriangleParity.Square

/-!
Copied from open-conjectures-public problems/catalan-triangle-parity/lean/CatParity.lean at commit
ba5d7c6 (namespace and imports changed only).

# Conjectures 7.2, 7.3 and 7.4 of Guo and Zeng (arXiv:0909.0307)

`catSum m p n = ∑_{k=1}^{n} k^m B_{n,k}^p` with `B_{n,k} = (k/n) C(2n, n-k)`.
`D n = C(2n, n)` and `H n = C(2n-1, n)` as integers.
-/

namespace LeanProofs.OCP.CatalanTriangleParity
open Finset Classical

/-- `C(2n, n)`. -/
def D (n : ℕ) : ℤ := ((2 * n).choose n : ℕ)

/-- `C(2n-1, n)`. -/
def H (n : ℕ) : ℤ := ((2 * n - 1).choose n : ℕ)

lemma D_eq (n : ℕ) (hn : 1 ≤ n) : D n = 2 * H n := by
  unfold D H
  rw [central_eq_two_mul n hn]
  push_cast; ring

lemma H_ne_zero (n : ℕ) (hn : 1 ≤ n) : H n ≠ 0 := by
  unfold H
  exact_mod_cast (Nat.choose_pos (by omega)).ne'

lemma modeq_H_iff (h Q : ℤ) (hh : h ≠ 0) : h * Q ≡ h [ZMOD 2 * h] ↔ Odd Q := by
  rw [Int.modEq_iff_dvd, show h - h * Q = h * (1 - Q) by ring, show 2 * h = h * 2 by ring,
    mul_dvd_mul_iff_left hh, Int.odd_iff]
  omega

lemma modeq_zero_iff (h Q : ℤ) (hh : h ≠ 0) : h * Q ≡ 0 [ZMOD 2 * h] ↔ Even Q := by
  rw [Int.modEq_iff_dvd, show 0 - h * Q = h * (-Q) by ring, show 2 * h = h * 2 by ring,
    mul_dvd_mul_iff_left hh, Int.even_iff]
  omega

/-- For odd `n`, if `H n` divides the sum (true by Guo and Wang, Theorem 1.3 at `q = 1`), the
quotient has the parity of the chain cofactor. -/
lemma odd_quotient (m p n : ℕ) (hn : n % 2 = 1) (hp : 2 ≤ p) (hmp : (m + p) % 2 = 1) (Q : ℤ)
    (hQ : catSum m p n = H n * Q) : Odd Q ↔ Odd (Gch ((m + p - 1) / 2) n (p - 2) n) := by
  have hc := chain_catalan m p n hp hmp
  have hn1 : 1 ≤ n := by omega
  rw [hQ, show (((2 * n).choose n : ℕ) : ℤ) = D n from rfl, D_eq n hn1] at hc
  have hH := H_ne_zero n hn1
  have e : (n : ℤ) ^ p * Q = Gch ((m + p - 1) / 2) n (p - 2) n := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hH)
    linear_combination hc
  rw [← e, Int.odd_mul]
  have : Odd ((n : ℤ) ^ p) := by
    apply Odd.pow
    rw [Int.odd_iff]; omega
  simp [this]

lemma odd_form (n : ℕ) (hn : n % 2 = 1) :
    (∃ a b, b < a ∧ n = 2 ^ a - 2 ^ b) ↔ ∃ a, n = 2 ^ a - 1 := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    rcases b with _ | b
    · exact ⟨a, by simp⟩
    · exfalso
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have : 2 ^ (b + 1 + c + 1) - 2 ^ (b + 1) = 2 * (2 ^ (b + c + 1) - 2 ^ b) := by
        rw [Nat.mul_sub, ← pow_succ', ← pow_succ']
        ring_nf
      omega
  · rintro ⟨a, rfl⟩
    rcases a with _ | a
    · simp at hn
    · exact ⟨a + 1, 0, by omega, by simp⟩

/-- Conjecture 7.2 for odd `n`, given the divisibility `H n ∣ ∑ B^(2r+1)`. -/
theorem conj_7_2_odd (n r : ℕ) (hr : 1 ≤ r) (hn : n % 2 = 1)
    (hint : H n ∣ catSum 0 (2 * r + 1) n) :
    catSum 0 (2 * r + 1) n ≡ H n [ZMOD D n] ↔ ∃ a b, b < a ∧ n = 2 ^ a - 2 ^ b := by
  obtain ⟨Q, hQ⟩ := hint
  have hpar := odd_quotient 0 (2 * r + 1) n hn (by omega) (by omega) Q hQ
  rw [odd_Gch_odd _ n _ hn (by omega)] at hpar
  rw [odd_form n hn, hQ, D_eq n (by omega), modeq_H_iff _ _ (H_ne_zero n (by omega)), hpar]

/-- Conjecture 7.4 for odd `n`, given the divisibility `H n ∣ ∑ k^(2r) B^(2s+1)`. -/
theorem conj_7_4_odd (n r s : ℕ) (_hr : 1 ≤ r) (hs : 1 ≤ s) (hn : n % 2 = 1)
    (hint : H n ∣ catSum (2 * r) (2 * s + 1) n) :
    catSum (2 * r) (2 * s + 1) n ≡ (if ∃ a, n = 2 ^ a - 1 then H n else 0) [ZMOD D n] := by
  obtain ⟨Q, hQ⟩ := hint
  have hpar := odd_quotient (2 * r) (2 * s + 1) n hn (by omega) (by omega) Q hQ
  rw [odd_Gch_odd _ n _ hn (by omega)] at hpar
  have hH := H_ne_zero n (by omega)
  rw [hQ, D_eq n (by omega)]
  split_ifs with h
  · exact (modeq_H_iff _ _ hH).mpr (hpar.mpr h)
  · exact (modeq_zero_iff _ _ hH).mpr (Int.not_odd_iff_even.mp (fun ho => h (hpar.mp ho)))

/-- The parity half of Conjecture 7.3 for odd `n ≥ 3`: the sum is `0` modulo `C(2n,n)`,
given the divisibility `H n ∣ ∑ k^(2r+1) B^(2s)`. -/
theorem conj_7_3_odd_parity (n r s : ℕ) (hs : 1 ≤ s) (hn : n % 2 = 1) (hn3 : 3 ≤ n)
    (hint : H n ∣ catSum (2 * r + 1) (2 * s) n) :
    catSum (2 * r + 1) (2 * s) n ≡ 0 [ZMOD D n] := by
  obtain ⟨Q, hQ⟩ := hint
  have hpar := odd_quotient (2 * r + 1) (2 * s) n hn (by omega) (by omega) Q hQ
  rw [odd_Gch_even _ n _ hn (by omega)] at hpar
  rw [hQ, D_eq n (by omega)]
  exact (modeq_zero_iff _ _ (H_ne_zero n (by omega))).mpr
    (Int.not_odd_iff_even.mp (fun ho => by have := hpar.mp ho; omega))

/-- Conjecture 7.3 as printed (arXiv v2, p. 13): for `n ≥ 4^s - 1`. -/
def Printed73 (r s n : ℕ) : Prop :=
  catSum (2 * r + 1) (2 * s) n
    ≡ (if n = 4 ^ s - 1 ∨ ∃ a, n = 2 ^ a + 1 then H n * 4 ^ (s - 1) else 0)
      [ZMOD D n * 4 ^ (s - 1)]


def Corrected73 (r s n : ℕ) : Prop :=
  catSum (2 * r + 1) (2 * s) n
    ≡ (if n = 4 ^ s - 1 ∨ ∃ a, n = 2 ^ a + 1 then H n * 2 ^ (2 * s - 1) else 0)
      [ZMOD D n * 2 ^ (2 * s - 1)]

/-- The corrected Conjecture 7.3 holds for `s = 1`, every `r ≥ 0` and every `n ≥ 3`. -/
theorem corrected73_s1 (r n : ℕ) (hn : 3 ≤ n) : Corrected73 r 1 n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hcond : (N + 1 = 4 ^ 1 - 1 ∨ ∃ a, N + 1 = 2 ^ a + 1) ↔ ∃ a, N = 2 ^ a := by
    constructor
    · rintro (h | ⟨a, ha⟩)
      · exact ⟨1, by norm_num at h; omega⟩
      · exact ⟨a, by omega⟩
    · rintro ⟨a, ha⟩
      exact Or.inr ⟨a, by omega⟩
  have hS := two_catSum_sq r N
  have hD := D_eq (N + 1) (by omega)
  have hQ := Qs_mod_four r N (by omega)
  rw [show (((2 * (N + 1)).choose (N + 1) : ℕ) : ℤ) = D (N + 1) from rfl, hD] at hS
  unfold Corrected73
  rw [if_congr hcond rfl rfl, hD, Int.modEq_iff_dvd]
  norm_num
  have h2 : (2 : ℤ) ≠ 0 := two_ne_zero
  split_ifs at hQ ⊢ with h
  · have h4 : (4 : ℤ) ∣ 2 - Qs r N :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp (by rw [hQ]; rfl)
    obtain ⟨w, hw⟩ := h4
    have hS' : catSum (2 * r + 1) 2 (N + 1) = 2 * H (N + 1) * (1 - 2 * w) := by
      apply mul_left_cancel₀ h2
      linear_combination hS - 2 * H (N + 1) * hw
    exact ⟨w, by rw [hS']; ring⟩
  · have h4 : (4 : ℤ) ∣ 0 - Qs r N :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp (by rw [hQ]; rfl)
    obtain ⟨w, hw⟩ := h4
    have hS' : catSum (2 * r + 1) 2 (N + 1) = 2 * H (N + 1) * (-2 * w) := by
      apply mul_left_cancel₀ h2
      linear_combination hS - 2 * H (N + 1) * hw
    exact ⟨w, by rw [hS']; ring⟩

/-- For `s = 1` the printed Conjecture 7.3 fails at every special `n ≥ 3`, for every `r`. -/
theorem printed73_fails_s1 (r n : ℕ) (hn : 3 ≤ n) (hsp : ∃ a, n = 2 ^ a + 1) :
    ¬ Printed73 r 1 n := by
  intro hp
  have hc := corrected73_s1 r n hn
  unfold Printed73 at hp
  unfold Corrected73 at hc
  rw [if_pos (Or.inr hsp)] at hp hc
  norm_num at hp hc
  have hD := D_eq n (by omega)
  have hH := H_ne_zero n (by omega)
  rw [Int.modEq_iff_dvd] at hp hc
  rw [hD] at hp hc
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hc
  have e : H n * (1 + 2 * x - 4 * y) = 0 := by linear_combination hy - hx
  rcases mul_eq_zero.mp e with h | h
  · exact hH h
  · omega


theorem printed73_false : ¬ ∀ r s n : ℕ, 1 ≤ s → 4 ^ s - 1 ≤ n → Printed73 r s n :=
  fun h => printed73_fails_s1 0 3 le_rfl ⟨1, rfl⟩ (h 0 1 3 le_rfl (by norm_num))

/-- The smallest instance: `B_{3,k} = 5, 4, 1` and `∑ k B_{3,k}^2 = 60`, while `C(6,3) = 20`. -/
theorem value_n3 : catSum 1 2 3 = 60 ∧ D 3 = 20 ∧ H 3 = 10 := by
  refine ⟨?_, by decide, by decide⟩
  decide


end LeanProofs.OCP.CatalanTriangleParity
