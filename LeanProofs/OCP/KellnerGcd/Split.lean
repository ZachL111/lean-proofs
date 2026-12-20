import Mathlib.Data.Nat.GCD.Basic


namespace LeanProofs.OCP.KellnerGcd


/-!
Separate the part of d supported on the primes of R by repeatedly
removing gcd(d,R). This also covers R = 0, in which case h = 1.
-/

theorem split_coprime (d R : ℕ) (hd : 0 < d) :
    ∃ g h : ℕ, 0 < g ∧ 0 < h ∧ d = g*h ∧ Nat.Coprime h R ∧ Nat.Coprime h g ∧
      ∀ D : ℕ, Nat.Coprime D R → Nat.Coprime D g := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hcop : Nat.Coprime d R
    · exact ⟨1, d, Nat.one_pos, hd, (Nat.one_mul d).symm, hcop,
        Nat.coprime_one_right d, fun D _ => Nat.coprime_one_right D⟩
    let c := Nat.gcd d R
    have hc : 0 < c := Nat.gcd_pos_of_pos_left R hd
    have big : 1 < c := by
      have : c ≠ 1 := hcop
      omega
    obtain ⟨e, he⟩ : c ∣ d := Nat.gcd_dvd_left d R
    have pos : 0 < e := Nat.pos_of_dvd_of_pos ⟨c, by rw [he, Nat.mul_comm]⟩ hd
    have small : e < d := by
      calc
        e = 1*e := (Nat.one_mul e).symm
        _ < c*e := Nat.mul_lt_mul_of_pos_right big pos
        _ = d := he.symm
    obtain ⟨g,h,hg,hh,ef,hR,_,support⟩ := ih e small pos
    have next : ∀ D : ℕ, Nat.Coprime D R → Nat.Coprime D (c*g) := by
      intro D hD
      exact (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right d R) hD).mul_right (support D hD)
    refine ⟨c*g, h, Nat.mul_pos hc hg, hh, ?_, hR, next h hR, next⟩
    rw [he, ef, Nat.mul_assoc]


end LeanProofs.OCP.KellnerGcd
