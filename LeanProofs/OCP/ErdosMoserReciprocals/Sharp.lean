import LeanProofs.OCP.ErdosMoserReciprocals.Endpoint
import LeanProofs.OCP.ErdosMoserReciprocals.Denominator


namespace LeanProofs.OCP.ErdosMoserReciprocals


/-! A direct bound on primes in the denominator from a nontrivial
Erdős--Moser equation. Denominator is the earlier unit-count proof. -/
namespace Reciprocal
open Finset

private theorem modNine (p : ℕ) :
    (p^2+p+3)%9 ≠ 2 ∧ (p^2+p+3)%9 ≠ 7 := by
  have small : ∀ r : Fin 9,
      (r.val^2+r.val+3)%9 ≠ 2 ∧ (r.val^2+r.val+3)%9 ≠ 7 := by decide
  have hh := small ⟨p%9, Nat.mod_lt _ (by decide)⟩
  have hv : p%9 ≡ p [MOD 9] := by simp [Nat.ModEq]
  have hw := ((hv.pow 2).add hv).add_right 3
  change ((p%9)^2+p%9+3)%9 = (p^2+p+3)%9 at hw
  rwa [← hw]

private theorem goodResidue (m : ℕ) (h : (m/3+2)%3 = m%3) (h3 : ¬3 ∣ m) :
    m%9 = 2 ∨ m%9 = 7 := by
  have rem : m%3 ≠ 0 := fun hh => h3 (Nat.dvd_of_mod_eq_zero hh)
  have dv : m/3 = m%9/3 + 3*(m/9) := by
    calc
      m/3 = (m%9 + 9*(m/9))/3 := congrArg (fun z : ℕ => z/3) (Nat.mod_add_div m 9).symm
      _ = _ := by
        rw [show 9*(m/9) = 3*(3*(m/9)) by ring, Nat.add_mul_div_left _ _ (by decide)]
  rw [dv, Nat.add_right_comm, Nat.add_mul_mod_self_left] at h
  have hmod : m%9%3 = m%3 := Nat.mod_mod_of_dvd m (by decide)
  rw [← hmod] at rem h
  have hd : ∀ r : Fin 9, (r.val/3+2)%3 = r.val%3 → r.val%3 ≠ 0 →
      r.val = 2 ∨ r.val = 7 := by decide
  exact hd ⟨m%9,Nat.mod_lt _ (by decide)⟩ h rem

/-- Each odd prime p with p−1 dividing the positive exponent has
p² + 2p + 4 ≤ m, directly from the power-sum equation. -/
theorem sharp {p k m : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 0 < k)
    (hd : p-1 ∣ k) (hm : 0 < m) (he : (∑ i ∈ range m, i^k) = m^k) :
    p^2 + 2*p + 4 ≤ m := by
  have initial := MoserDenominator.sharp_gap hp hp2 hk hd hm he
  have lower := initial.resolve_left (endpoint hp hp2 hk hd he)
  have h2 : 2 ∣ k := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp2
    exact dvd_trans (show 2 ∣ p-1 from ⟨a,by omega⟩) hd
  have div : m ∣ ∑ i ∈ range m, i^k := he.symm ▸ dvd_pow (dvd_refl m) (Nat.ne_of_gt hk)
  have nodiv {q : ℕ} (hq : Nat.Prime q) (h : q-1 ∣ k) : ¬q ∣ m :=
    MoserDenominator.excludes hq hk h h2 hm div
  have h3 : 3-1 ∣ k := h2
  have odd := nodiv Nat.prime_two (one_dvd _)
  have un := nodiv Nat.prime_three h3
  have d3 := MoserDenominator.digit Nat.prime_three hk h3 un he
  change (m/3+2)%3 = m%3 at d3
  have allowed := goodResidue m d3 un
  have dp := MoserDenominator.digit hp hk hd (nodiv hp hd) he
  change (m/p+2)%p = m%p at dp
  by_contra bad
  have hp3 := hp.two_le
  have hp4 : 4 ≤ p := by
    by_contra low
    have p3 : p = 3 := by omega
    subst p
    norm_num at lower bad
    omega
  have lo : p+1 ≤ m/p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    rw [Nat.add_mul, one_mul, ← pow_two]
    omega
  have hi : m/p < p+3 := by
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    rw [Nat.add_mul, ← pow_two]
    omega
  have ident := Nat.mod_add_div m p
  rcases (show m/p = p+1 ∨ m/p = p+2 by omega) with h | h
  · rw [h, Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt (show 1+2 < p by omega)] at dp
    rw [h, ← dp, Nat.mul_add, Nat.mul_one, ← pow_two] at ident
    have eq : m = p^2+p+3 := by omega
    rw [eq] at allowed
    exact allowed.elim (modNine p).1 (modNine p).2
  · have hp5 : 5 ≤ p := by
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp2
      omega
    rw [h, Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt (show 2+2 < p by omega)] at dp
    rw [h, ← dp, Nat.mul_add, Nat.mul_two, ← pow_two] at ident
    omega

end Reciprocal


end LeanProofs.OCP.ErdosMoserReciprocals
