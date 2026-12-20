import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring


namespace LeanProofs.OCP.ErdosMoserReciprocals


/-! A bound on every odd prime of the Bernoulli denominator in an
Erdős–Moser solution. All variables use natural-number arithmetic. -/
namespace MoserDenominator
open Finset

private theorem unit {p k i : ℕ} (hp : Nat.Prime p)
    (h : p-1 ∣ k) (hi : ¬ p ∣ i) : i^k ≡ 1 [MOD p] := by
  have hx := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hi).symm
  rw [Nat.totient_prime hp] at hx
  obtain ⟨d,rfl⟩ := h
  rw [pow_mul]
  simpa only [one_pow] using hx.pow d

/-- The count of positive units up to and including t, modulo p. -/
theorem count {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (h : p-1 ∣ k) (t : ℕ) :
    (∑ i ∈ range (t+1), i^k) + t/p ≡ t [MOD p] := by
  induction t with
  | zero =>
    simp only [sum_range_succ, range_zero, sum_empty, zero_pow (Nat.ne_of_gt hk),
      Nat.zero_div, Nat.add_zero]
    exact Nat.ModEq.rfl
  | succ t ih =>
    rw [sum_range_succ, Nat.succ_div]
    have step : (t+1)^k + (if p ∣ t+1 then 1 else 0) ≡ 1 [MOD p] := by
      split
      · rename_i ht
        have hz : (t+1)^k ≡ 0 [MOD p] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_pow ht (Nat.ne_of_gt hk))
        exact hz.add_right 1
      · rename_i ht
        rw [Nat.add_zero]
        exact unit hp h ht
    rw [Nat.add_add_add_comm]
    exact ih.add step

/-- For the original power sum, the quotient m/p fixes m modulo p. -/
theorem digit {p k m : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (h : p-1 ∣ k) (hm : ¬ p ∣ m)
    (he : (∑ i ∈ range m, i^k) = m^k) :
    m/p + 2 ≡ m [MOD p] := by
  have hc := count hp hk h m
  rw [sum_range_succ, he, Nat.add_comm _ (m/p)] at hc
  exact (Nat.ModEq.add Nat.ModEq.rfl ((unit hp h hm).add (unit hp h hm))).symm.trans hc

/-- The sharp integer inequality following from the first unit count.
The oddness of m and the unit hypothesis at p are explicit inputs. -/
theorem square_bound {p k m : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 0 < k)
    (h : p-1 ∣ k) (ho : Odd m) (hm : ¬ p ∣ m)
    (he : (∑ i ∈ range m, i^k) = m^k) :
    p^2 + 1 ≤ m + p := by
  by_contra hbad
  have hf := digit hp hk h hm he
  have hpos := hp.pos
  have h2 := hp.two_le
  have hq : m/p < p-1 := by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [Nat.sub_mul, Nat.one_mul]
    rw [pow_two] at hbad
    have hr : m % p ≠ 0 := fun hh => hm (Nat.dvd_of_mod_eq_zero hh)
    have hne : m ≠ p*p-p := by
      intro hb
      apply hm
      rw [hb, ← Nat.mul_sub_one]
      exact dvd_mul_right _ _
    omega
  have hl : m/p + 2 < p := by
    have hne : m/p + 2 ≠ p := by
      intro hc
      rw [hc] at hf
      exact hm (Nat.modEq_zero_iff_dvd.mp (hf.symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))))
    omega
  have hmod : m/p + 2 = m % p := by
    change (m/p + 2) % p = m % p at hf
    rwa [Nat.mod_eq_of_lt hl] at hf
  have hd := Nat.mod_add_div m p
  rw [← hmod] at hd
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp2
  obtain ⟨b,hb⟩ := ho
  have heven : m = 2*((a+1)*(m/p)+1) := by
    calc
      m = m/p + 2 + p*(m/p) := hd.symm
      _ = m/p + 2 + (2*a+1)*(m/p) := by rw [← ha]
      _ = _ := by ring
  omega

private theorem linear (t n i k : ℕ) :
    (n*t+i)^(k+1) ≡ i^(k+1)+(k+1)*n*t*i^k [MOD t^2] := by
  induction k with
  | zero => rw [pow_zero, mul_one, zero_add, one_mul, pow_one, pow_one, add_comm]
  | succ k ih =>
    rw [pow_succ _ (k+1)]
    refine (ih.mul_right (n*t+i)).trans ?_
    have he : (i^(k+1)+(k+1)*n*t*i^k)*(n*t+i) =
        i^(k+1+1)+(k+1+1)*n*t*i^(k+1)+t^2*((k+1)*n^2*i^k) := by ring
    rw [he]
    have hz : t^2*((k+1)*n^2*i^k) ≡ 0 [MOD t^2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [Nat.add_zero] using hz.add_left (i^(k+1+1)+(k+1+1)*n*t*i^(k+1))

private theorem blocks (n t d k : ℕ) (hd : k+1 = 2*d) :
    (∑ i ∈ range (n*t), i^(k+1)) ≡
    n*(∑ i ∈ range t, i^(k+1)) + n*(n-1)*t*d*(∑ i ∈ range t, i^k) [MOD t^2] := by
  induction n with
  | zero => simp only [zero_mul,range_zero,sum_empty,add_zero]; exact Nat.ModEq.rfl
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add]
    have hb (a : ℕ) : (∑ i ∈ range a, (n*t+i)^(k+1)) ≡
        (∑ i ∈ range a, i^(k+1))+(k+1)*n*t*(∑ i ∈ range a, i^k) [MOD t^2] := by
      induction a with
      | zero => simp only [range_zero,sum_empty,mul_zero,add_zero]; exact Nat.ModEq.rfl
      | succ a ha =>
        rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_add, Nat.add_add_add_comm]
        exact ha.add (linear t n a k)
    apply (ih.add (hb t)).trans
    have ha : n*(n-1)+2*n = (n+1)*n := by
      cases n with
      | zero => simp
      | succ m => rw [Nat.succ_sub_one]; ring
    rw [Nat.succ_sub_one, ← ha]
    simp only [hd]
    apply Nat.ModEq.of_dvd (dvd_refl (t^2))
    convert Nat.ModEq.rfl using 1
    ring

/-- Divisibility by the base excludes primes in the Bernoulli denominator. -/
theorem excludes {p k m : ℕ} (hp : Nat.Prime p) (hk : 0 < k)
    (h : p-1 ∣ k) (h2 : 2 ∣ k) (hm : 0 < m)
    (he : m ∣ ∑ i ∈ range m, i^k) : ¬ p ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm'
    have hc := count hp hk h m
    rw [sum_range_succ] at hc
    have hs : p ∣ (∑ i ∈ range m, i^k) + m^k :=
      dvd_add (dvd_trans hm' he) (dvd_pow hm' (Nat.ne_of_gt hk))
    have ht : p ∣ m/p :=
      (Nat.dvd_add_iff_right hs).mpr ((hc.dvd_iff (dvd_refl p)).mpr hm')
    have hm'' := Nat.mul_div_cancel' hm'
    have htt : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm hm') hp.pos
    apply ih (m/p) (Nat.div_lt_self hm hp.one_lt) htt _ ht
    have hb : (∑ i ∈ range (p*(m/p)), i^k) ≡ p*(∑ i ∈ range (m/p), i^k) [MOD p*(m/p)] := by
      obtain ⟨d,hd⟩ := h2
      cases k with
      | zero => omega
      | succ j =>
        have hz := (blocks p (m/p) d j hd).of_dvd
          (show p*(m/p) ∣ (m/p)^2 by rw [pow_two]; exact Nat.mul_dvd_mul ht (dvd_refl _))
        have hy : p*(p-1)*(m/p)*d*(∑ i ∈ range (m/p), i^j) ≡ 0 [MOD p*(m/p)] := by
          apply Nat.modEq_zero_iff_dvd.mpr
          exact ⟨(p-1)*d*(∑ i ∈ range (m/p), i^j), by ring⟩
        exact hz.trans (by simpa only [Nat.add_zero] using hy.add_left (p*(∑ i ∈ range (m/p), i^(j+1))))
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos
      ((hb.dvd_iff (dvd_refl _)).mp (by rw [hm'']; exact he))

/-- Square-root restriction without assuming oddness of m or coprimality. -/
theorem denominator {p k m : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 0 < k)
    (h : p-1 ∣ k) (hm : 0 < m) (he : (∑ i ∈ range m, i^k) = m^k) :
    p^2 + 1 ≤ m + p := by
  have h2 : 2 ∣ k := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp2
    exact dvd_trans (show 2 ∣ p-1 from ⟨a,by omega⟩) h
  have hd : m ∣ ∑ i ∈ range m, i^k := by
    rw [he]
    exact dvd_pow (dvd_refl _) (Nat.ne_of_gt hk)
  have ho : Odd m := Nat.not_even_iff_odd.mp (fun ht =>
    excludes Nat.prime_two hk (one_dvd k) h2 hm hd (even_iff_two_dvd.mp ht))
  exact square_bound hp hp2 hk h ho (excludes hp hk h h2 hm hd) he

/-- Above the extremal value the next whole interval is excluded for p > 3. -/
theorem boundary {p k m : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 0 < k)
    (h : p-1 ∣ k) (hm : 0 < m) (he : (∑ i ∈ range m, i^k) = m^k) :
    m + p = p^2 + 1 ∨ (p = 3 ∧ m = 11) ∨ p^2 + p + 3 ≤ m := by
  have h2 : 2 ∣ k := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp2
    exact dvd_trans (show 2 ∣ p-1 from ⟨a,by omega⟩) h
  have hd : m ∣ ∑ i ∈ range m, i^k := by
    rw [he]
    exact dvd_pow (dvd_refl _) (Nat.ne_of_gt hk)
  have hf := digit hp hk h (excludes hp hk h h2 hm hd) he
  have hl := denominator hp hp2 hk h hm he
  have hg := hp.two_le
  have h3 : 3 ≤ p := by omega
  have hpos := hp.pos
  have hpp : p ≤ p*p := Nat.le_mul_of_pos_left _ hpos
  rw [pow_two] at hl ⊢
  have hlo : p-1 ≤ m/p := by
    apply (Nat.le_div_iff_mul_le hpos).2
    rw [Nat.sub_mul,one_mul]
    omega
  have ident := Nat.mod_add_div m p
  change (m/p + 2) % p = m % p at hf
  by_cases heq : m/p = p-1
  · left
    rw [heq, show p-1 + 2 = 1+p by omega, Nat.add_mod_right,
       Nat.mod_eq_of_lt hp.one_lt] at hf
    rw [heq, Nat.mul_sub, mul_one] at ident
    omega
  right
  by_cases hz : m/p = p
  · rw [hz, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 2 < p)] at hf
    rw [hz] at ident
    have hm2 : m = p*p+2 := by omega
    by_cases h3p : p = 3
    · left
      rw [h3p] at hm2
      exact ⟨h3p, hm2⟩
    have hu : ¬ 3 ∣ p := fun hdiv => h3p ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdiv).symm
    have hz3 := unit Nat.prime_three (show 3-1 ∣ 2 from dvd_refl _) hu
    rw [pow_two] at hz3
    have hm3 : m ≡ 3 [MOD 3] := by
      rw [hm2]
      exact hz3.add_right 2
    exact False.elim ((excludes Nat.prime_three hk h2 h2 hm hd)
      ((hm3.dvd_iff (dvd_refl _)).mpr (dvd_refl _)))
  right
  by_cases hr : m/p = p+1
  · rw [hr, Nat.mul_add, mul_one] at ident
    by_cases hp3 : p = 3
    · subst p
      have hx : ¬ 3 ∣ m := excludes hp hk h h2 hm hd
      omega
    rw [hr, Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1+2 < p)] at hf
    omega
  have big := Nat.mul_le_mul_left p (show p+2 ≤ m/p by omega)
  rw [Nat.mul_add, Nat.mul_two] at big
  omega

/-- An exact cutoff and monotonicity of the normalized sum exclude eleven. -/
theorem eleven {k : ℕ} (hk : 0 < k) (he : (∑ i ∈ range 11, i^k) = 11^k) : False := by
  by_cases hle : k < 8
  · have htest : ∀ a : Fin 8, 0 < a.val → (∑ i ∈ range 11, i^a.val) ≠ 11^a.val := by decide
    exact htest ⟨k, hle⟩ hk he
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hle)
  have h8 : (∑ i ∈ range 11, i^8) < 11^8 := by decide
  have hlt : (∑ i ∈ range 11, i^(8+t)) < 11^(8+t) := by
    calc
      _ ≤ ∑ i ∈ range 11, i^8 * 11^t := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt (Finset.mem_range.mp hi)) t)
      _ = (∑ i ∈ range 11, i^8) * 11^t := (Finset.sum_mul _ _ _).symm
      _ < 11^8 * 11^t := Nat.mul_lt_mul_of_pos_right h8 (Nat.pow_pos (by decide))
      _ = _ := (pow_add _ _ _).symm
  exact (ne_of_lt hlt) he

/-- Either the exact endpoint is attained, or the next 2p+1 integers are excluded. -/
theorem sharp_gap {p k m : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 0 < k)
    (h : p-1 ∣ k) (hm : 0 < m) (he : (∑ i ∈ range m, i^k) = m^k) :
    m + p = p^2 + 1 ∨ p^2 + p + 3 ≤ m := by
  rcases boundary hp hp2 hk h hm he with hl | ⟨_, rfl⟩ | hr
  · exact .inl hl
  · exact (eleven hk he).elim
  · exact .inr hr


end MoserDenominator


end LeanProofs.OCP.ErdosMoserReciprocals
