import LeanProofs.OCP.ErdosMoserReciprocals.Reciprocal
import Mathlib.Tactic.LinearCombination


namespace LeanProofs.OCP.ErdosMoserReciprocals


/-! Exclusion of the old equality case, with the original equation as hypothesis. -/
namespace Reciprocal
open Finset

private theorem exponent {q k N : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hd : q ∣ N) (he : (∑ i ∈ range (N+1), i^k) = (N+1)^k) : q-1 ∣ k := by
  let : Fact q.Prime := ⟨hq⟩
  have qpos := hq.one_lt
  by_contra hn
  have hr : k % (q-1) ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have red (x : ZMod q) : x^k = x^(k%(q-1)) := by
    by_cases hx : x = 0
    · rw [hx, zero_pow (Nat.ne_of_gt hk), zero_pow hr]
    have hh := ZMod.pow_card_sub_one_eq_one hx
    conv_lhs => rw [← Nat.mod_add_div k (q-1), pow_add, pow_mul, hh, one_pow, mul_one]
  have hz : ∑ i ∈ range q, (i:ZMod q)^k = 0 := by
    have h := FiniteField.sum_pow_lt_card_sub_one (ZMod q) (k%(q-1))
      (by rw [ZMod.card]; exact Nat.mod_lt _ (by omega))
    rw [← h]
    apply sum_bij (fun (i : ℕ) _ => (i:ZMod q))
    · intro i hi; exact mem_univ _
    · intro i hi j hj hij
      have hh := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] at hh
    · intro b _
      exact ⟨b.val, mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
    · intro i _; exact red _
  have block (m : ℕ) : ∑ i ∈ range (q*m), (i:ZMod q)^k = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simpa using hz
  have hnz : (N:ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hd
  have hs := congrArg (fun t : ℕ => (t:ZMod q)) he
  simp only [sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_sum, hnz, zero_pow (Nat.ne_of_gt hk), add_zero, zero_add, one_pow] at hs
  have hbb := block (N/q)
  rw [Nat.mul_div_cancel' hd] at hbb
  exact zero_ne_one (hbb.symm.trans hs)

private theorem units {q k : ℕ} (hq : Nat.Prime q) (hk : 2 ≤ k)
    (h : (q^2).totient ∣ k) (t : ℕ) :
    (∑ i ∈ range (t+1), i^k) + t/q ≡ t [MOD q^2] := by
  induction t with
  | zero =>
    simp only [sum_range_succ, range_zero, sum_empty, zero_pow (by omega : k ≠ 0),
      Nat.zero_div, Nat.add_zero]
    exact Nat.ModEq.rfl
  | succ t ih =>
    rw [sum_range_succ, Nat.succ_div]
    have step : (t+1)^k + (if q ∣ t+1 then 1 else 0) ≡ 1 [MOD q^2] := by
      split
      · rename_i ht
        have hz : (t+1)^k ≡ 0 [MOD q^2] :=
          Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow_of_dvd ht 2).trans
            (pow_dvd_pow _ hk))
        exact hz.add_right 1
      · rename_i ht
        rw [Nat.add_zero]
        have hx := Nat.ModEq.pow_totient ((hq.coprime_iff_not_dvd.mpr ht).pow_left 2).symm
        obtain ⟨d,rfl⟩ := h
        rw [pow_mul]
        simpa only [one_pow] using hx.pow d
    rw [Nat.add_add_add_comm]
    exact ih.add step

private theorem digit {u k q : ℕ} (hk : 2 ≤ k) (huk : u ∣ k)
    (he : (∑ i ∈ range ((u+1)*u+1), i^k) = ((u+1)*u+1)^k)
    (hq : Nat.Prime q) (hd : q ∣ u) : q^2 ∣ u/q+1+2*q := by
  have hq1 := hq.one_lt
  let N := (u+1)*u
  have hn : q ∣ N := dvd_mul_of_dvd_right hd _
  have h : (q^2).totient ∣ k := by
    rw [Nat.totient_prime_pow hq (show 0 < 2 by decide), show 2-1=1 by decide, pow_one]
    exact ((Nat.coprime_self_sub_right (show 1 ≤ q by omega)).mpr (Nat.coprime_one_right _)).mul_dvd_of_dvd_of_dvd
      (hd.trans huk) (exponent hq (by omega) hn he)
  have h1 : ¬q ∣ N+1 := fun hh => hq.not_dvd_one ((Nat.dvd_add_iff_right hn).mpr hh)
  have hx := Nat.ModEq.pow_totient ((hq.coprime_iff_not_dvd.mpr h1).pow_left 2).symm
  have hunit : (N+1)^k ≡ 1 [MOD q^2] := by
    obtain ⟨d,rfl⟩ := h
    rw [pow_mul]
    simpa only [one_pow] using hx.pow d
  have hc := units hq hk h N
  change (∑ i ∈ range (N+1), i^k) = (N+1)^k at he
  rw [he] at hc
  have hh := (hunit.symm.add_right (N/q)).trans hc
  have hn' : N/q = (u+1)*(u/q) := by
    unfold N
    exact Nat.mul_div_assoc _ hd
  rw [hn', show N = (u+1)*u from rfl] at hh
  have hs := (ZMod.natCast_eq_natCast_iff _ _ (q^2)).mpr hh
  have eq : (u:ZMod (q^2)) = q * ((u/q:ℕ):ZMod (q^2)) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  have qq : (q:ZMod (q^2))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  push_cast at hs
  rw [eq] at hs
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  generalize ((u/q:ℕ):ZMod (q^2)) = y at hs ⊢
  have hz : (q:ZMod (q^2)) * (y + 1) = 0 := by
    linear_combination (q:ZMod (q^2))*hs + (q*y^2-y^2+y)*qq
  linear_combination hs - (y-2)*hz + y^2*qq

private theorem prod {u : ℕ} (hu : 0 < u)
    (hs : ∀ q : ℕ, Nat.Prime q → q ∣ u → ¬q^2 ∣ u) :
    ∃ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q) ∧ (∏ q ∈ s, q) = u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h1 : u = 1
    · exact ⟨∅, by simp, by simp [h1]⟩
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h1
    have hdu := Nat.div_dvd_of_dvd hd
    have hpos := Nat.div_pos (Nat.le_of_dvd hu hd) hq.pos
    obtain ⟨s,hps,hprod⟩ := ih (u/q) (Nat.div_lt_self hu hq.one_lt) hpos
      (fun p hp hdiv hsq => hs p hp (hdiv.trans hdu) (hsq.trans hdu))
    have hnot : q ∉ s := by
      intro hmem
      have hq' := dvd_prod_of_mem (fun z => z) hmem
      rw [hprod] at hq'
      apply hs q hq hd
      have hf := Nat.mul_dvd_mul_left q hq'
      rwa [Nat.mul_div_cancel' hd, ← pow_two] at hf
    refine ⟨insert q s, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with h | h
      · exact h.symm ▸ hq
      · exact hps z h
    · rw [prod_insert hnot, hprod, Nat.mul_div_cancel' hd]

theorem endpoint_large {u k : ℕ} (hu : 12 ≤ u) (hk : 2 ≤ k) (huk : u ∣ k)
    (he : (∑ i ∈ range ((u+1)*u+1), i^k) = ((u+1)*u+1)^k) : False := by
  have hs (q : ℕ) (hq : Nat.Prime q) (hd : q ∣ u) : ¬q^2 ∣ u := by
    intro hz
    have hy : q ∣ u/q := by
      rw [pow_two] at hz
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos (by rwa [Nat.mul_div_cancel' hd])
    have hh := digit hk huk he hq hd
    have hq1 : q ∣ u/q+1+2*q := (dvd_pow (dvd_refl q) (by decide : 2 ≠ 0)).trans hh
    have hq2 : q ∣ u/q + 1 := by
      have htt := dvd_mul_left q 2
      exact (Nat.dvd_add_iff_left htt).mpr hq1
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hy).mpr hq2)
  obtain ⟨s,hp,hprod⟩ := prod (by omega : 0 < u) hs
  apply obstruction hu hp hprod
  intro q hq _
  exact digit hk huk he (hp q hq) (by rw [← hprod]; exact dvd_prod_of_mem _ hq)


private theorem excludes43 {k : ℕ}
    (he : (∑ i ∈ range 43, i^k) = 43^k) : False := by
  by_cases h : k < 29
  · have ht : (43:ℕ)^28 < ∑ i ∈ range 43, i^28 := by decide
    obtain ⟨t, ht'⟩ := Nat.exists_eq_add_of_le (show k ≤ 28 by omega)
    rw [ht', pow_add] at ht
    have aux : (∑ i ∈ range 43, i^(k+t)) ≤ 43^k * 43^t := by
      rw [← he, sum_mul]
      apply sum_le_sum
      intro i hi
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt (mem_range.mp hi)) _)
    exact (not_lt_of_ge aux) ht
  · have ht : (∑ i ∈ range 43, i^29) < (43:ℕ)^29 := by decide
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have aux : (∑ i ∈ range 43, i^(29+t)) ≤ (∑ i ∈ range 43, i^29) * 43^t := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt (mem_range.mp hi)) _)
    have hx := lt_of_le_of_lt aux (Nat.mul_lt_mul_of_pos_right ht (Nat.pow_pos (by decide : 0 < 43)))
    rw [he, pow_add] at hx
    exact (lt_irrefl _ hx)

theorem endpoint_even {u k : ℕ} (hu : 2 ∣ u) (hk : 2 ≤ k) (huk : u ∣ k)
    (he : (∑ i ∈ range ((u+1)*u+1), i^k) = ((u+1)*u+1)^k) : False := by
  by_cases h : 12 ≤ u
  · exact endpoint_large h hk huk he
  have hh := digit hk huk he Nat.prime_two hu
  norm_num at hh
  have h6 : u = 6 := by omega
  subst u
  exact excludes43 he

/-- The equality case is impossible, directly from the equation and
the definition of an odd denominator prime. -/
theorem endpoint {p k m : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 0 < k)
    (hd : p-1 ∣ k) (he : (∑ i ∈ range m, i^k) = m^k) :
    m + p ≠ p^2 + 1 := by
  intro h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp2
  have hev : 2 ∣ p-1 := ⟨a,by omega⟩
  have h2 : 2 ≤ k := Nat.le_of_dvd hk (hev.trans hd)
  have eq : m = ((p-1)+1)*(p-1)+1 := by
    rw [show p-1+1 = p by omega, Nat.mul_sub_one]
    rw [pow_two] at h
    have hh : p ≤ p*p := Nat.le_mul_of_pos_left p hp.pos
    omega
  rw [eq] at he
  exact endpoint_even hev h2 hd he

end Reciprocal


end LeanProofs.OCP.ErdosMoserReciprocals
