import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring


namespace LeanProofs.OCP.KellnerGcd


namespace Kellner

/-- Combine the denominator-cleared power sum, a congruence modulo R*g
and a lifted root modulo 37^(k-1) into a common divisor. -/
theorem assemble {D d R g h m u k S : ℕ} {a t F : ℤ}
    (hg : 0 < g) (hd : d = g*h)
    (hhR : Nat.Coprime h R) (hhg : Nat.Coprime h g)
    (hdu : Nat.Coprime d u) (hpd : Nat.Coprime 37 d)
    (hpR : Nat.Coprime 37 R) (hDg : Nat.Coprime D g) (hDR : Nat.Coprime D R)
    (hm : m = 37*(R*g*u)) (hk : 4 ≤ k)
    (ha : D*a.natAbs = d*R*37^2)
    (hF : F = a + (↑(R*g*u) : ℤ)*t)
    (hlift : (37:ℤ)^(k-1) ∣ F)
    (hS : (d:ℤ)*S = (m:ℤ)*F) :
    m*(37^2*R)*37^(k-3) ∣ Nat.gcd S (S + m^k) := by
  have gd : g ∣ d := by rw [hd]; exact Nat.dvd_mul_right _ _
  have hhd : h ∣ d := by rw [hd]; exact Nat.dvd_mul_left _ _
  have hRa : R*g ∣ a.natAbs := by
    apply (hDR.mul_right hDg).symm.dvd_of_dvd_mul_left
    rw [ha,hd]
    exact ⟨h*37^2, by ring⟩
  have hRF : R*g ∣ F.natAbs := by
    apply Int.ofNat_dvd_left.mp
    rw [hF]
    apply Int.dvd_add (Int.ofNat_dvd_left.mpr hRa)
    exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)) _
  have hpF : 37^(k-1) ∣ F.natAbs := by
    apply Int.ofNat_dvd_left.mp
    rw [Int.natCast_pow]
    exact hlift
  have hpg := Nat.Coprime.of_dvd_right gd hpd
  have hbig : (R*g)*37^(k-1) ∣ F.natAbs :=
    ((hpR.mul_right hpg).symm.pow_right _).mul_dvd_of_dvd_of_dvd hRF hpF
  have cleared : d*S = m*F.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hS
  have hh37 := (Nat.Coprime.of_dvd_right hhd hpd).symm
  have hhu := Nat.Coprime.of_dvd_left hhd hdu
  have hhm : Nat.Coprime h m := by
    rw [hm]
    exact hh37.mul_right ((hhR.mul_right hhg).mul_right hhu)
  have hc : Nat.Coprime h (m*(R*37^(k-1))) :=
    hhm.mul_right (hhR.mul_right (hh37.pow_right _))
  have key : m*(R*37^(k-1)) ∣ S := by
    apply hc.symm.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← Nat.mul_assoc g h, ← hd, cleared]
    rw [show g*(m*(R*37^(k-1))) = m*((R*g)*37^(k-1)) by ring]
    exact Nat.mul_dvd_mul_left m hbig
  have rest : R*37^(k-1) ∣ m^(k-1) := by
    rw [hm,Nat.mul_pow,Nat.mul_comm R (37^(k-1))]
    exact Nat.mul_dvd_mul_left _ (dvd_pow
      (dvd_mul_of_dvd_left (Nat.dvd_mul_right R g) u) (by omega))
  have hh : m*(R*37^(k-1)) ∣ m^k := by
    conv_rhs => rw [show k = (k-1).succ by omega, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_dvd_mul_left _ rest
  rw [show m*(37^2*R)*37^(k-3) = m*(R*37^(k-1)) by
    rw [show k-1 = 2+(k-3) by omega, Nat.pow_add]
    ring]
  exact Nat.dvd_gcd key (Nat.dvd_add key hh)

end Kellner


end LeanProofs.OCP.KellnerGcd
