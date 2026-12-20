import LeanProofs.OCP.ErdosMoserReciprocals.Statements
import LeanProofs.OCP.ErdosMoserReciprocals.Sharp

/-! Proof of Theorem 1 of `erdos-moser-reciprocals`. The bound `m ≥ p² + 2p + 4` is the ported
`Reciprocal.sharp`; the residue classification is proved here from the ported unit-count lemmas. -/

namespace LeanProofs.OCP.ErdosMoserReciprocals

open Finset

private theorem residue9 (m : ℕ) (h : (m / 3 + 2) % 3 = m % 3) (h3 : ¬ 3 ∣ m) :
    m % 9 = 2 ∨ m % 9 = 7 := by
  have rem : m % 3 ≠ 0 := fun hh => h3 (Nat.dvd_of_mod_eq_zero hh)
  have dv : m / 3 = m % 9 / 3 + 3 * (m / 9) := by omega
  rw [dv, Nat.add_right_comm, Nat.add_mul_mod_self_left] at h
  have hmod : m % 9 % 3 = m % 3 := Nat.mod_mod_of_dvd m (by decide)
  rw [← hmod] at rem h
  have hd : ∀ r : Fin 9, (r.val / 3 + 2) % 3 = r.val % 3 → r.val % 3 ≠ 0 →
      r.val = 2 ∨ r.val = 7 := by decide
  exact hd ⟨m % 9, Nat.mod_lt _ (by decide)⟩ h rem

private theorem table : ∀ a b : Fin 9, a.val % 3 ≠ 0 →
    ((a.val ^ 2 + b.val * (a.val + 1) + 2) % 9 = 2 ∨ (a.val ^ 2 + b.val * (a.val + 1) + 2) % 9 = 7) →
    a.val % 3 = 1 ∧ (b.val % 3 = 2 ∨ b.val = 4) := by decide

theorem theorem_1 : Theorem_1 := by
  rintro m k ⟨hm, hk2, he⟩ p ⟨hp, hp2, hd⟩
  have hk : 0 < k := by omega
  have he' : (∑ i ∈ range m, i ^ k) = m ^ k := he
  have hsharp := Reciprocal.sharp hp hp2 hk hd hm he'
  refine ⟨hsharp, fun hp3 hlt => ?_⟩
  have h2 : 2 ∣ k := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
    exact dvd_trans (show 2 ∣ p - 1 from ⟨a, by omega⟩) hd
  have div : m ∣ ∑ i ∈ range m, i ^ k := he'.symm ▸ dvd_pow (dvd_refl m) (Nat.ne_of_gt hk)
  have nodiv {q : ℕ} (hq : Nat.Prime q) (h : q - 1 ∣ k) : ¬ q ∣ m :=
    MoserDenominator.excludes hq hk h h2 hm div
  have odd := nodiv Nat.prime_two (one_dvd _)
  have un3 := nodiv Nat.prime_three h2
  have unp := nodiv hp hd
  have d3 := MoserDenominator.digit Nat.prime_three hk h2 un3 he'
  change (m / 3 + 2) % 3 = m % 3 at d3
  have m9 := residue9 m d3 un3
  have dp := MoserDenominator.digit hp hk hd unp he'
  change (m / p + 2) % p = m % p at dp
  -- m = p a + r and a + 2 = p c + r
  set a := m / p with ha
  set r := m % p with hr
  have hm1 : p * a + r = m := Nat.div_add_mod m p
  have hrp : r < p := Nat.mod_lt m hp.pos
  have hr0 : r ≠ 0 := fun h => unp (Nat.dvd_of_mod_eq_zero h)
  set c := (a + 2) / p with hc
  have ha1 : p * c + r = a + 2 := by rw [← dp]; exact Nat.div_add_mod (a + 2) p
  have hp5 : 5 ≤ p := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    omega
  -- integer form: m = p^2 c + (r - 2)(p + 1) + 2
  have key : (m : ℤ) = (p : ℤ) ^ 2 * c + ((r : ℤ) - 2) * (p + 1) + 2 := by
    have e1 : (m : ℤ) = p * a + r := by exact_mod_cast hm1.symm
    have e2 : (a : ℤ) = p * c + r - 2 := by
      have : ((p * c + r : ℕ) : ℤ) = ((a + 2 : ℕ) : ℤ) := by rw [ha1]
      push_cast at this; linarith
    rw [e1, e2]; ring
  have hsharpZ : (p : ℤ) ^ 2 + 2 * p + 4 ≤ m := by exact_mod_cast hsharp
  have hltZ : (m : ℤ) < 3 * (p : ℤ) ^ 2 - p + 1 := by
    have h1 : p ≤ 3 * p ^ 2 := by nlinarith
    have : m + p < 3 * p ^ 2 + 1 := by omega
    have : (m : ℤ) + p < 3 * (p : ℤ) ^ 2 + 1 := by exact_mod_cast this
    linarith
  have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hrZ : (r : ℤ) + 1 ≤ p := by exact_mod_cast hrp
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have hc3 : c < 3 := by
    by_contra hcon
    have : (3 : ℤ) ≤ c := by exact_mod_cast (not_lt.mp hcon)
    nlinarith
  have hc0 : c ≠ 0 := by
    rintro hc0
    rw [hc0] at key
    push_cast at key
    nlinarith
  have hc2 : c ≠ 2 := by
    rintro hc2
    rw [hc2] at key
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    have hm2 : (2 : ℤ) ∣ m := by
      refine ⟨(p : ℤ) ^ 2 + ((r : ℤ) - 2) * (t + 1) + 1, ?_⟩
      have : (p : ℤ) = 2 * t + 1 := by exact_mod_cast ht
      rw [key, this]; push_cast; ring
    exact odd (by exact_mod_cast hm2)
  have hc1 : c = 1 :=
    le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.le_of_lt_succ hc3) hc2)) (Nat.one_le_iff_ne_zero.mpr hc0)
  rw [hc1] at key
  have hr2 : 2 ≤ r := by
    by_contra hcon
    have : r = 1 := by omega
    rw [this] at key
    push_cast at key
    nlinarith
  -- now m = p^2 + d (p+1) + 2 with d = r - 2
  have hmN : m = p ^ 2 + (r - 2) * (p + 1) + 2 := by
    have : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by push_cast [Nat.cast_sub hr2]; ring
    have : (m : ℤ) = ((p ^ 2 + (r - 2) * (p + 1) + 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hr2]; push_cast at key; linarith
    exact_mod_cast this
  have hp3' : p % 3 ≠ 0 := by
    intro h
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this
    omega
  have hm9 : m % 9 = ((p % 9) ^ 2 + ((r - 2) % 9) * (p % 9 + 1) + 2) % 9 := by
    rw [hmN, Nat.add_mod, Nat.add_mod (p ^ 2), Nat.pow_mod, Nat.mul_mod, Nat.add_mod p 1]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have t := table ⟨p % 9, Nat.mod_lt _ (by decide)⟩ ⟨(r - 2) % 9, Nat.mod_lt _ (by decide)⟩
    (by simp only; omega) (by simp only; rw [← hm9]; exact m9)
  simp only at t
  refine ⟨by omega, r - 2, hmN, ?_, by omega, by omega⟩
  omega

end LeanProofs.OCP.ErdosMoserReciprocals
