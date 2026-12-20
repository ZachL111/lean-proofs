import LeanProofs.OCP.CatalanTriangleParity.Catalan
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.Basic

/-!
Copied from open-conjectures-public problems/catalan-triangle-parity/lean/CatParity/Square.lean at commit
ba5d7c6 (namespace and imports changed only).

# The case `p = 2`: `∑ k^(2r+1) B_{n,k}^2`

Here `2 ∑_{k=1}^{N+1} k^(2r+1) B_{N+1,k}^2 = C(2N+2, N+1) Q` with
`Q = ∑_{j=0}^{N} C(N,j)^2 f_r(j+1)`, and `Q ≡ 2 [N is a power of 2] (mod 4)` for `N ≥ 2`.
-/

namespace LeanProofs.OCP.CatalanTriangleParity
open Finset
open Classical

/-- `f_0 = 1`, `f_{r+1}(u) = u^2 f_r(u) - (u-1)^2 f_r(u-1)`. -/
def fco : ℕ → ℕ → ℤ
  | 0, _ => 1
  | r + 1, u => (u : ℤ) ^ 2 * fco r u - ((u : ℤ) - 1) ^ 2 * fco r (u - 1)

lemma ecoef_eq (r u : ℕ) : ecoef (r + 1) u = (u : ℤ) * fco r u := by
  induction r generalizing u with
  | zero =>
    rcases u with _ | _ | w
    · simp [ecoef]
    · simp [ecoef, fco]
    · simp only [ecoef, fco, Nat.add_one_ne_zero, if_false, show w + 1 + 1 - 1 = w + 1 by omega]
      push_cast
      ring
  | succ r ih =>
    rcases u with _ | w
    · simp [ecoef]
    · rw [ecoef.eq_2, show w + 1 - 1 = w by omega, ih (w + 1), ih w, fco.eq_2,
        show w + 1 - 1 = w by omega]
      push_cast
      ring

/-- The quotient for `p = 2`. -/
def Qs (r N : ℕ) : ℤ := ∑ j ∈ range (N + 1), ((N.choose j : ℕ) : ℤ) ^ 2 * fco r (j + 1)

lemma Gch_zero_top (r N : ℕ) :
    Gch (r + 1) (N + 1) 0 (N + 1) = ((N : ℤ) + 1) ^ 2 * Qs r N := by
  simp only [Gch, Qs]
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl (fun j _ => ?_)
  rw [ecoef_eq]
  have E := congrArg (fun x : ℕ => (x : ℤ)) (Nat.add_one_mul_choose_eq N j)
  push_cast at E ⊢
  linear_combination (-(((N + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) + ((N : ℤ) + 1) * (N.choose j : ℤ)))
    * fco r (j + 1) * E

theorem two_catSum_sq (r N : ℕ) :
    2 * catSum (2 * r + 1) 2 (N + 1)
      = (((2 * (N + 1)).choose (N + 1) : ℕ) : ℤ) * Qs r N := by
  have h := chain_catalan (2 * r + 1) 2 (N + 1) le_rfl (by omega)
  rw [show (2 * r + 1 + 2 - 1) / 2 = r + 1 by omega, show 2 - 2 = 0 by rfl, Gch_zero_top] at h
  have hne : (((N + 1 : ℕ) : ℤ)) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  push_cast at h ⊢
  linear_combination h

lemma fco_mod_four (r u : ℕ) (hu : 1 ≤ u) :
    ((fco (r + 1) u : ℤ) : ZMod 4) = 2 * (u : ZMod 4) - 1 := by
  induction r generalizing u with
  | zero =>
    simp only [fco]
    push_cast
    ring
  | succ r ih =>
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hu
    rcases w with _ | w
    · have h := ih 1 le_rfl
      show ((fco (r + 1 + 1) 1 : ℤ) : ZMod 4) = 2 * ((1 : ℕ) : ZMod 4) - 1
      rw [fco.eq_2, show 1 - 1 = 0 by rfl]
      push_cast at h ⊢
      rw [h]
      ring
    · have h1 := ih (1 + (w + 1)) hu
      have h0 := ih (w + 1) (by omega)
      have key : ∀ Y E E' : ZMod 4, E = 2 * (Y + 2) - 1 → E' = 2 * (Y + 1) - 1 →
          (Y + 2) ^ 2 * E - (Y + 2 - 1) ^ 2 * E' = 2 * (Y + 2) - 1 := by decide
      rw [show 1 + (w + 1) = w + 2 by omega] at h1 ⊢
      rw [fco.eq_2, show w + 2 - 1 = w + 1 by omega]
      push_cast at h1 h0 ⊢
      exact key _ _ _ h1 h0

lemma sum_odd_weight (N : ℕ) :
    ∑ j ∈ range (N + 1), ((N.choose j : ℕ) : ℤ) ^ 2 * (2 * (j : ℤ) + 1)
      = ((N : ℤ) + 1) * (((2 * N).choose N : ℕ) : ℤ) := by
  have hsq := congrArg (fun x : ℕ => (x : ℤ)) (Nat.sum_range_choose_sq N)
  push_cast at hsq
  have hrefl : ∑ j ∈ range (N + 1), ((N.choose j : ℕ) : ℤ) ^ 2 * (2 * (j : ℤ) + 1)
      = ∑ j ∈ range (N + 1), ((N.choose j : ℕ) : ℤ) ^ 2 * (2 * ((N : ℤ) - j) + 1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show N + 1 - 1 - j = N - j by omega, Nat.choose_symm hj']
    push_cast [Nat.cast_sub hj']
    ring
  have h2 : ∑ j ∈ range (N + 1), ((N.choose j : ℕ) : ℤ) ^ 2 * (2 * (j : ℤ) + 1)
      + ∑ j ∈ range (N + 1), ((N.choose j : ℕ) : ℤ) ^ 2 * (2 * ((N : ℤ) - j) + 1)
      = (2 * (N : ℤ) + 2) * ∑ j ∈ range (N + 1), ((N.choose j : ℕ) : ℤ) ^ 2 := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [← hrefl, hsq] at h2
  linarith

/-- Binary digit sum. -/
def s2 (N : ℕ) : ℕ := (Nat.digits 2 N).sum

lemma s2_step (N : ℕ) (h : 0 < N) : s2 N = N % 2 + s2 (N / 2) := by
  unfold s2
  rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

lemma s2_zero_iff (N : ℕ) : s2 N = 0 ↔ N = 0 := by
  constructor
  · intro h
    by_contra hN
    have h1 := s2_step N (Nat.pos_of_ne_zero hN)
    rcases Nat.eq_zero_or_pos (N / 2) with h2 | h2
    · omega
    · have := s2_step (N / 2) h2
      have h3 : s2 (N / 2) = 0 := by omega
      exact absurd ((s2_zero_iff_aux (N / 2) h3)) (by omega)
  · rintro rfl; simp [s2]
where
  s2_zero_iff_aux (M : ℕ) (h : s2 M = 0) : M = 0 := by
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      by_contra hM
      have h1 := s2_step M (Nat.pos_of_ne_zero hM)
      have h3 : s2 (M / 2) = 0 := by omega
      have h4 := ih (M / 2) (by omega) h3
      omega

lemma s2_one_iff (N : ℕ) : s2 N = 1 ↔ ∃ a, N = 2 ^ a := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [s2, Nat.digits_zero, List.sum_nil, zero_ne_one, false_iff, not_exists]
      intro a h
      have := Nat.one_le_two_pow (n := a)
      omega
    · rw [s2_step N hN]
      constructor
      · intro h
        rcases Nat.mod_two_eq_zero_or_one N with h2 | h2
        · obtain ⟨a, ha⟩ := (ih (N / 2) (by omega)).mp (by omega)
          exact ⟨a + 1, by rw [pow_succ]; omega⟩
        · have h3 : s2 (N / 2) = 0 := by omega
          have h4 := (s2_zero_iff (N / 2)).mp h3
          exact ⟨0, by omega⟩
      · rintro ⟨a, rfl⟩
        rcases a with _ | b
        · simp [s2]
        · have h2 : 2 ^ (b + 1) / 2 = 2 ^ b := by rw [pow_succ]; omega
          have h3 : 2 ^ (b + 1) % 2 = 0 := by rw [pow_succ]; omega
          rw [h2, h3, (ih (2 ^ b) (by rw [pow_succ]; have := Nat.one_le_two_pow (n := b); omega)).mpr
            ⟨b, rfl⟩]

lemma padic_central (N : ℕ) (hN : 0 < N) : padicValNat 2 ((2 * N).choose N) = s2 N := by
  have K := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := N) (n := N)
  have hd : s2 (N + N) = s2 N := by
    rw [s2_step (N + N) (by omega), show (N + N) % 2 = 0 by omega, show (N + N) / 2 = N by omega,
      zero_add]
  unfold s2 at hd
  rw [hd, show (2 - 1 : ℕ) = 1 by rfl, one_mul] at K
  rw [show 2 * N = N + N by ring, K]
  unfold s2
  omega

lemma central_mod_four (N : ℕ) (hN : 0 < N) :
    ((((2 * N).choose N : ℕ) : ℤ) : ZMod 4) = if ∃ a, N = 2 ^ a then 2 else 0 := by
  have hne : (2 * N).choose N ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := padic_central N hN
  have hpos : 1 ≤ s2 N := by
    rcases Nat.eq_zero_or_pos (s2 N) with h | h
    · exact absurd ((s2_zero_iff N).mp h) (by omega)
    · exact h
  have d2 : 2 ^ 1 ∣ (2 * N).choose N := by
    rw [@padicValNat_dvd_iff_le 2 ⟨Nat.prime_two⟩ _ _ hne, hv]; exact hpos
  push_cast
  rw [← ZMod.natCast_mod ((2 * N).choose N) 4]
  split_ifs with h
  · have h1 : s2 N = 1 := (s2_one_iff N).mpr h
    have nd4 : ¬ 2 ^ 2 ∣ (2 * N).choose N := by
      rw [@padicValNat_dvd_iff_le 2 ⟨Nat.prime_two⟩ _ _ hne, hv, h1]; omega
    have : (2 * N).choose N % 4 = 2 := by
      simp only [pow_one] at d2
      norm_num at nd4
      omega
    rw [this]; rfl
  · have h2 : 2 ≤ s2 N := by
      rcases Nat.lt_or_ge (s2 N) 2 with h' | h'
      · exact absurd ((s2_one_iff N).mp (by omega)) h
      · exact h'
    have d4 : 2 ^ 2 ∣ (2 * N).choose N := by
      rw [@padicValNat_dvd_iff_le 2 ⟨Nat.prime_two⟩ _ _ hne, hv]; exact h2
    have : (2 * N).choose N % 4 = 0 := by norm_num at d4; omega
    rw [this]; rfl

/-- `Q ≡ 2 [N is a power of two] (mod 4)` for `N ≥ 2`. -/
theorem Qs_mod_four (r N : ℕ) (hN : 2 ≤ N) :
    ((Qs r N : ℤ) : ZMod 4) = if ∃ a, N = 2 ^ a then 2 else 0 := by
  have hc := central_mod_four N (by omega)
  cases r with
  | zero =>
    have hsq := congrArg (fun x : ℕ => (x : ℤ)) (Nat.sum_range_choose_sq N)
    push_cast at hsq
    have : Qs 0 N = (((2 * N).choose N : ℕ) : ℤ) := by
      simp only [Qs, fco, mul_one]; exact hsq
    rw [this, hc]
  | succ r =>
    have hQ : ((Qs (r + 1) N : ℤ) : ZMod 4)
        = ((((N : ℤ) + 1) * (((2 * N).choose N : ℕ) : ℤ) : ℤ) : ZMod 4) := by
      rw [← sum_odd_weight]
      simp only [Qs]
      push_cast
      refine sum_congr rfl (fun j _ => ?_)
      rw [fco_mod_four r (j + 1) (by omega)]
      push_cast
      ring
    rw [hQ]
    push_cast at hc ⊢
    rw [hc]
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      have ha1 : 1 ≤ a := by
        rcases a with _ | a
        · simp at ha; omega
        · omega
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha1
      have : (N : ZMod 4) = 2 * ((2 ^ b : ℕ) : ZMod 4) := by
        rw [ha, pow_add]; push_cast; ring
      rw [this]
      have key : ∀ X : ZMod 4, (2 * X + 1) * 2 = 2 := by decide
      exact key _
    · ring

end LeanProofs.OCP.CatalanTriangleParity
