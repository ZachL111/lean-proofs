import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Moments of the divisor function: `∑_{a ≤ W} τ(a)^K / a ≤ (1 + log W)^{2^K}`

Shared by erdos-straus-profile and erdos-straus-packets (Lemma 4 of each). Route: with `Z s = ζ^{*s}` (the
`s`-fold divisor function), `τ^K ≤ Z (2^K)` pointwise (both multiplicative; at a prime power this is
`(e+1)^K ≤ C(e + 2^K - 1, e)`), and `∑_{a ≤ W} Z s (a)/a ≤ (∑_{a ≤ W} 1/a)^s` (induction on `s`, opening one
convolution).
-/

namespace LeanProofs.DivisorMoment

open Finset ArithmeticFunction

/-- `Z s = ζ^{*s}`, the `s`-fold divisor function. -/
def Z (s : ℕ) : ArithmeticFunction ℕ := (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ s

lemma Z_succ_apply (s n : ℕ) : Z (s + 1) n = ∑ i ∈ n.divisors, Z s i := by
  rw [Z, pow_succ', zeta_mul_apply]; rfl

lemma Z_isMultiplicative (s : ℕ) : (Z s).IsMultiplicative := isMultiplicative_zeta.pow

lemma sum_range_choose_add (s e : ℕ) : ∑ k ∈ range (e + 1), (k + s).choose k = (e + s + 1).choose e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, ih]
    have := Nat.choose_succ_succ (e + s + 1) e
    rw [show e + 1 + s + 1 = e + s + 1 + 1 by ring, this, show e + 1 + s = e + s + 1 by ring]

lemma Z_prime_pow {p : ℕ} (hp : p.Prime) (s e : ℕ) : Z (s + 1) (p ^ e) = (e + s).choose e := by
  induction s generalizing e with
  | zero => simp [Z, hp.ne_zero]
  | succ s ih =>
    rw [Z_succ_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [sum_range_choose_add]; ring_nf

lemma choose_ineq (s e : ℕ) : (e + 1) * (e + s).choose e ≤ (e + (2 * s + 1)).choose e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : (e + s + 1).choose (e + 1) * (e + 1) = (e + s + 1) * (e + s).choose e := by
      have := Nat.add_one_mul_choose_eq (e + s) e
      linarith
    have h2 : (e + (2 * s + 1) + 1).choose (e + 1) * (e + 1) =
        (e + (2 * s + 1) + 1) * (e + (2 * s + 1)).choose e := by
      have := Nat.add_one_mul_choose_eq (e + (2 * s + 1)) e
      linarith
    rw [show e + 1 + s = e + s + 1 by ring, show e + 1 + (2 * s + 1) = e + (2 * s + 1) + 1 by ring]
    -- multiply the goal by `e + 1 > 0`
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos e)
    calc (e + 1 + 1) * (e + s + 1).choose (e + 1) * (e + 1)
        = (e + 2) * ((e + s + 1) * (e + s).choose e) := by rw [mul_assoc, h1]
      _ ≤ (e + (2 * s + 1) + 1) * ((e + 1) * (e + s).choose e) := by
          have hx : (e + 2) * (e + s + 1) ≤ (e + (2 * s + 1) + 1) * (e + 1) := by nlinarith
          calc (e + 2) * ((e + s + 1) * (e + s).choose e) = ((e + 2) * (e + s + 1)) * (e + s).choose e := by ring
            _ ≤ ((e + (2 * s + 1) + 1) * (e + 1)) * (e + s).choose e := Nat.mul_le_mul_right _ hx
            _ = _ := by ring
      _ ≤ (e + (2 * s + 1) + 1) * (e + (2 * s + 1)).choose e := Nat.mul_le_mul_left _ ih
      _ = (e + (2 * s + 1) + 1).choose (e + 1) * (e + 1) := h2.symm

/-- Comparison of two multiplicative functions through their values at prime powers. -/
lemma le_of_primePow {f g : ArithmeticFunction ℕ} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ p e : ℕ, p.Prime → f (p ^ e) ≤ g (p ^ e)) {n : ℕ} (hn : n ≠ 0) : f n ≤ g n := by
  rw [hf.multiplicative_factorization f hn, hg.multiplicative_factorization g hn]
  unfold Finsupp.prod
  apply Finset.prod_le_prod' (fun p hp => h p _ (Nat.prime_of_mem_primeFactors hp))

/-- `Z (s+1)(n) τ(n) ≤ Z (2s+2)(n)`. -/
lemma Z_mul_tau_le (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Z (s + 1) n * n.divisors.card ≤ Z (2 * s + 2) n := by
  have hm : ((Z (s + 1)).pmul (sigma 0)).IsMultiplicative := (Z_isMultiplicative _).pmul isMultiplicative_sigma
  have := le_of_primePow hm (Z_isMultiplicative (2 * s + 2)) (fun p e hp => by
    rw [pmul_apply, sigma_zero_apply, Nat.divisors_prime_pow hp, card_map, card_range, Z_prime_pow hp,
      show 2 * s + 2 = (2 * s + 1) + 1 by ring, Z_prime_pow hp, mul_comm]
    exact choose_ineq s e) hn
  rwa [pmul_apply, sigma_zero_apply] at this

/-- `τ(n)^K ≤ Z (2^K)(n)` for `n ≠ 0`. -/
lemma tau_pow_le_Z (K : ℕ) {n : ℕ} (hn : n ≠ 0) : n.divisors.card ^ K ≤ Z (2 ^ K) n := by
  induction K with
  | zero => simp [Z, hn]
  | succ K ih =>
    obtain ⟨s, hs⟩ : ∃ s, 2 ^ K = s + 1 := ⟨2 ^ K - 1, by have := Nat.one_le_two_pow (n := K); omega⟩
    rw [pow_succ, show 2 ^ (K + 1) = 2 * s + 2 by rw [pow_succ, hs]; ring]
    calc n.divisors.card ^ K * n.divisors.card ≤ Z (2 ^ K) n * n.divisors.card := Nat.mul_le_mul_right _ ih
      _ = Z (s + 1) n * n.divisors.card := by rw [hs]
      _ ≤ Z (2 * s + 2) n := Z_mul_tau_le s hn

/-- `∑_{a ≤ W, i ∣ a} 1/a ≤ (1/i) ∑_{c ≤ W} 1/c`. -/
lemma sum_multiples_le (W i : ℕ) (hi : 0 < i) :
    ∑ a ∈ (Icc 1 W).filter (i ∣ ·), (1 : ℝ) / a ≤ (1 / i) * ∑ c ∈ Icc 1 W, (1 : ℝ) / c := by
  have himg : (Icc 1 W).filter (i ∣ ·) = ((Icc 1 W).filter (fun c => i * c ≤ W)).image (i * ·) := by
    ext a; simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, c, rfl⟩
      refine ⟨c, ⟨⟨?_, ?_⟩, h2⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos c with h | h
        · subst h; simp at h1
        · exact h
      · exact le_trans (Nat.le_mul_of_pos_left c hi) h2
    · rintro ⟨c, ⟨⟨h1, -⟩, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hi h1, h2⟩, dvd_mul_right _ _⟩
  rw [himg, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hi h)]
  rw [mul_sum]
  calc ∑ c ∈ (Icc 1 W).filter (fun c => i * c ≤ W), (1 : ℝ) / ((i * c : ℕ) : ℝ)
      = ∑ c ∈ (Icc 1 W).filter (fun c => i * c ≤ W), (1 / (i : ℝ)) * (1 / (c : ℝ)) := by
        apply sum_congr rfl; intro c _; push_cast; field_simp
    _ ≤ ∑ c ∈ Icc 1 W, (1 / (i : ℝ)) * (1 / (c : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro c _ _; positivity

/-- `∑_{a ≤ W} Z s (a)/a ≤ (∑_{c ≤ W} 1/c)^s`. -/
lemma sum_Z_div_le (W s : ℕ) :
    ∑ a ∈ Icc 1 W, (Z s a : ℝ) / a ≤ (∑ c ∈ Icc 1 W, (1 : ℝ) / c) ^ s := by
  induction s with
  | zero =>
    simp only [Z, pow_zero]
    rcases Nat.eq_zero_or_pos W with rfl | hW
    · simp
    · rw [← Finset.sum_erase_add _ _ (mem_Icc.2 ⟨le_rfl, hW⟩)]
      rw [sum_eq_zero (fun a ha => by
        have : a ≠ 1 := (mem_erase.1 ha).1
        simp [ArithmeticFunction.one_apply_ne this])]
      simp
  | succ s ih =>
    set H := ∑ c ∈ Icc 1 W, (1 : ℝ) / c
    have hH : 0 ≤ H := sum_nonneg fun c _ => by positivity
    calc ∑ a ∈ Icc 1 W, (Z (s + 1) a : ℝ) / a
        = ∑ a ∈ Icc 1 W, ∑ i ∈ a.divisors, (Z s i : ℝ) * (1 / a) := by
          apply sum_congr rfl; intro a _
          rw [Z_succ_apply, Nat.cast_sum, sum_div]
          apply sum_congr rfl; intro i _; rw [div_eq_mul_one_div]
      _ = ∑ i ∈ Icc 1 W, ∑ a ∈ (Icc 1 W).filter (i ∣ ·), (Z s i : ℝ) * (1 / a) := by
          apply sum_comm'
          intro a i
          simp only [mem_Icc, Nat.mem_divisors, mem_filter]
          constructor
          · rintro ⟨⟨h1, h2⟩, hd, -⟩
            exact ⟨⟨⟨h1, h2⟩, hd⟩, Nat.pos_of_dvd_of_pos hd h1, le_trans (Nat.le_of_dvd h1 hd) h2⟩
          · rintro ⟨⟨⟨h1, h2⟩, hd⟩, -, -⟩
            exact ⟨⟨h1, h2⟩, hd, by omega⟩
      _ = ∑ i ∈ Icc 1 W, (Z s i : ℝ) * ∑ a ∈ (Icc 1 W).filter (i ∣ ·), (1 : ℝ) / a := by
          apply sum_congr rfl; intro i _; rw [mul_sum]
      _ ≤ ∑ i ∈ Icc 1 W, (Z s i : ℝ) * ((1 / i) * H) := by
          apply sum_le_sum; intro i hi
          exact mul_le_mul_of_nonneg_left (sum_multiples_le W i (mem_Icc.1 hi).1) (by positivity)
      _ = (∑ i ∈ Icc 1 W, (Z s i : ℝ) / i) * H := by
          rw [sum_mul]; apply sum_congr rfl; intro i _; ring
      _ ≤ H ^ s * H := mul_le_mul_of_nonneg_right ih hH
      _ = H ^ (s + 1) := by ring

lemma harmonic_Icc_le (W : ℕ) : ∑ c ∈ Icc 1 W, (1 : ℝ) / c ≤ 1 + Real.log W := by
  have h := harmonic_le_one_add_log W
  have : (harmonic W : ℝ) = ∑ c ∈ Icc 1 W, (1 : ℝ) / c := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  linarith

/-- `∑_{a ≤ W} τ(a)^K / a ≤ (1 + log W)^{2^K}`. -/
theorem sum_tau_pow_div_le (W K : ℕ) :
    ∑ a ∈ Icc 1 W, ((a.divisors.card : ℝ) ^ K) / a ≤ (1 + Real.log W) ^ (2 ^ K) := by
  calc ∑ a ∈ Icc 1 W, ((a.divisors.card : ℝ) ^ K) / a ≤ ∑ a ∈ Icc 1 W, (Z (2 ^ K) a : ℝ) / a := by
        apply sum_le_sum; intro a ha
        have ha0 : a ≠ 0 := by have := (mem_Icc.1 ha).1; omega
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast tau_pow_le_Z K ha0
    _ ≤ (∑ c ∈ Icc 1 W, (1 : ℝ) / c) ^ (2 ^ K) := sum_Z_div_le W _
    _ ≤ (1 + Real.log W) ^ (2 ^ K) :=
        pow_le_pow_left₀ (sum_nonneg fun c _ => by positivity) (harmonic_Icc_le W) _

end LeanProofs.DivisorMoment
