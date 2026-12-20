import LeanProofs.OCP.GjzGcdEqualities.Digits
import Mathlib.Data.Nat.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic


namespace LeanProofs.OCP.GjzGcdEqualities.Third
open Finset

/-- `T_s(x, b) = Σ_{k ∈ R_b} λ_k C(2x+b, x-k)^s` (Definition 8). -/
def T (b s x : ℕ) : ℤ :=
  if b = 0 then ∑ k ∈ Icc (-(x : ℤ)) x, (-1 : ℤ) ^ k.natAbs * ((Nat.choose (2 * x) (x - k).toNat : ℕ) : ℤ) ^ s
  else ∑ k ∈ range (x + 1), (-1 : ℤ) ^ k * (2 * k + 1) * ((Nat.choose (2 * x + 1) (x - k) : ℕ) : ℤ) ^ s

lemma ell_mul (b s x : ℕ) (hb : b ≤ 1) (hs : 2 ≤ s) :
    (ell s x b : ℤ) * (2 * x + b).factorial = (x.factorial : ℤ) ^ 2 * T b s x := by
  have hY : ((2 * x + b).factorial : ℚ) ≠ 0 := by positivity
  suffices h : ((ell s x b : ℤ) : ℚ) * (2 * x + b).factorial = (x.factorial : ℚ) ^ 2 * (T b s x : ℚ) by
    exact_mod_cast h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · have h := Chain.prop7_zero x s hs
    simp only [ell, add_zero, T, if_pos] at h ⊢
    push_cast
    rw [h]; field_simp
  · have h := Chain.prop7_one x s hs
    simp only [ell, T, one_ne_zero, if_false] at h ⊢
    push_cast
    rw [h]; field_simp

lemma ell_two (x b : ℕ) : ell 2 x b = 1 := by simp [ell, Z, chainFrom]

/-- `c^(2 + h p (p-1)) ≡ c^2 (mod p²)` for every natural `c`. -/
lemma pow_period (p : ℕ) (hp : p.Prime) (h c : ℕ) :
    ((c : ZMod (p ^ 2)) ^ (2 + h * (p * (p - 1)))) = (c : ZMod (p ^ 2)) ^ 2 := by
  by_cases hc : p ∣ c
  · obtain ⟨m, rfl⟩ := hc
    have h0 : ((p * m : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact ⟨m ^ 2, by ring⟩
    rw [pow_add, h0, zero_mul]
  · have hcop : Nat.Coprime c (p ^ 2) := (Nat.Coprime.pow_right 2 ((Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc))))
    have ht := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime_pow hp (by norm_num), show 2 - 1 = 1 by rfl, pow_one] at ht
    rw [← ZMod.natCast_eq_natCast_iff] at ht
    push_cast at ht
    rw [pow_add, mul_comm h, pow_mul, ht, one_pow, mul_one]

lemma T_period (p : ℕ) (hp : p.Prime) (b x h : ℕ) :
    ((T b (2 + h * (p * (p - 1))) x : ℤ) : ZMod (p ^ 2)) = ((T b 2 x : ℤ) : ZMod (p ^ 2)) := by
  unfold T
  split_ifs
  · push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [pow_period p hp]
  · push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [pow_period p hp]

lemma not_sq_dvd_factorial (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : m < 2 * p) : ¬ p ^ 2 ∣ m.factorial := by
  rw [hp.pow_dvd_factorial_iff (b := 2)]
  · simp only [Nat.Ico_succ_singleton, sum_singleton, pow_one, not_le]
    have : m / p < 2 := by rw [Nat.div_lt_iff_lt_mul hp.pos]; omega
    omega
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    apply Nat.log_lt_of_lt_pow (by omega)
    calc m < 2 * p := hm
      _ ≤ p * p := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ 2 := by ring

/-- Lemma 12 (lem:period), the consequence used for Theorem 3: `ℓ_{2+hp(p-1)}(x,b) ≡ 1 (mod p)`. -/
lemma ell_period (p : ℕ) (hp : p.Prime) (x b h : ℕ) (hx : x < p) (hb : b ≤ 1) :
    (p : ℤ) ∣ (ell (2 + h * (p * (p - 1))) x b : ℤ) - 1 := by
  set s' := 2 + h * (p * (p - 1))
  have e1 := ell_mul b s' x hb (by omega)
  have e2 := ell_mul b 2 x hb le_rfl
  rw [ell_two] at e2
  -- `(2x+b)! (ℓ - 1) = x!² (T_{s'} - T_2) ≡ 0 (mod p²)`
  have key : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * x + b).factorial : ℤ) * ((ell s' x b : ℤ) - 1) := by
    have : ((2 * x + b).factorial : ℤ) * ((ell s' x b : ℤ) - 1) = (x.factorial : ℤ) ^ 2 * (T b s' x - T b 2 x) := by
      rw [mul_sub, mul_comm, e1, mul_one]; rw [Nat.cast_one, one_mul] at e2; rw [e2]; ring
    rw [this, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [T_period p hp b x h, sub_self, mul_zero]
  have hnd := not_sq_dvd_factorial p hp (2 * x + b) (by omega)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hdf : (p : ℤ) ∣ ((2 * x + b).factorial : ℤ)
  · obtain ⟨u, hu⟩ := hdf
    have hu' : ¬ (p : ℤ) ∣ u := by
      rintro ⟨v, rfl⟩
      apply hnd
      have : ((2 * x + b).factorial : ℤ) = ((p ^ 2 * v : ℤ)) := by rw [hu]; ring
      exact_mod_cast (show ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * x + b).factorial : ℤ) from ⟨v, by rw [this]; push_cast; ring⟩)
    rw [hu] at key
    have : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * (u * ((ell s' x b : ℤ) - 1)) := by
      push_cast at key; rw [show (p : ℤ) ^ 2 = p * p by ring] at key
      rw [← mul_assoc]; exact key
    have := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp this
    exact (hpz.dvd_or_dvd this).resolve_left hu'
  · have : (p : ℤ) ∣ ((2 * x + b).factorial : ℤ) * ((ell s' x b : ℤ) - 1) :=
      dvd_trans ⟨p, by push_cast; ring⟩ key
    exact (hpz.dvd_or_dvd this).resolve_left hdf

/-- `H_{2+hp(p-1)}(n) ≡ 1 (mod p)` (proof of Theorem 3). -/
lemma H_period (p : ℕ) (hp : p.Prime) (n h : ℕ) : (p : ℤ) ∣ H (2 + h * (p * (p - 1))) n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have t10 := Digits.theorem_10 p n (2 + h * (p * (p - 1))) hp (by omega)
  rw [← ZMod.intCast_eq_intCast_iff] at t10
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, t10]
  push_cast
  rw [prod_eq_one, sub_self]
  intro i _
  have hc := ell_period p hp (digit p n i) (carry p n i) h (Nat.mod_lt _ hp.pos) (Digits.carry_le n i)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub] at hc
  push_cast at hc
  exact sub_eq_zero.mp hc

/-- Theorem 3 (thm:third). -/
theorem theorem_3 : Theorem_3 := by
  intro n h hn hh
  have hSH : ∀ s, 2 ≤ s → S s n = (Nat.choose (2 * n) n : ℤ) * H s n := by
    intro s hs
    rw [Chain.prop7_S n s hs, (Chain.proposition_7.2.2 n s hs).2.1]
  have hC : (Nat.choose (2 * n) n : ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  refine ⟨fun r _ => ⟨_, hSH _ (by omega)⟩, fun d hd => ?_⟩
  have hg : 0 < Int.gcd d (Nat.choose (2 * n) n : ℤ) := Int.gcd_pos_of_ne_zero_right _ hC
  obtain ⟨g, d', C', g0, hcop, rfl, hCe⟩ := Int.exists_gcd_one' hg
  have hdH : ∀ r, 1 ≤ r → d' ∣ H (h * r + 2) n := by
    intro r hr
    have h1 : d' * g ∣ S (h * r + 2) n := hd r hr
    rw [hSH (h * r + 2) (by omega), hCe] at h1
    have h2 : d' ∣ C' * H (h * r + 2) n := by
      have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast g0.ne'
      have h1' : (g : ℤ) * d' ∣ (g : ℤ) * (C' * H (h * r + 2) n) := by
        rw [mul_comm (g : ℤ) d']; convert h1 using 1; ring
      exact (mul_dvd_mul_iff_left hg0).mp h1'
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hcop).dvd_of_dvd_mul_left h2
  by_cases hu : d'.natAbs = 1
  · rw [hCe]
    rcases Int.natAbs_eq_iff.mp hu with h1 | h1 <;> rw [h1] <;> simp
  · exfalso
    obtain ⟨q, hq, hqd⟩ := Int.exists_prime_and_dvd hu
    have hqp : Nat.Prime q.natAbs := Int.prime_iff_natAbs_prime.mp hq
    set p := q.natAbs
    have hr : 1 ≤ p * (p - 1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hqp.ne_zero (by have := hqp.two_le; omega))
    have h1 := hdH (p * (p - 1)) hr
    have h2 := H_period p hqp n h
    rw [show 2 + h * (p * (p - 1)) = h * (p * (p - 1)) + 2 by ring] at h2
    have hpH : (p : ℤ) ∣ H (h * (p * (p - 1)) + 2) n := by
      have : (p : ℤ) ∣ q := Int.natAbs_dvd.mpr dvd_rfl
      exact this.trans (hqd.trans h1)
    have : (p : ℤ) ∣ 1 := by
      have := dvd_sub hpH h2
      simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hqp.one_lt
    omega

end LeanProofs.OCP.GjzGcdEqualities.Third
