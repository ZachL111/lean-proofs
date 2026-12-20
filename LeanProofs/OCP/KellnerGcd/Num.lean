import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic


namespace LeanProofs.OCP.KellnerGcd


/-!
Transfer exact divisibility by 37² from a cleared coefficient to the
numerator of its reduced rational value.
-/

theorem numerator_split (B : ℚ) (d : ℕ) (a : ℤ)
    (hd : Nat.Coprime 37 d) (ha : (a : ℚ) = d * B)
    (h₂ : (37 : ℤ)^2 ∣ a) (h₃ : ¬ (37 : ℤ)^3 ∣ a) :
    ∃ R : ℕ, 0 < R ∧ Nat.Coprime 37 R ∧ B.num.natAbs = 37^2*R ∧
      Nat.Coprime B.den R ∧ Nat.Coprime B.den 37 ∧
      B.den*a.natAbs = d*R*37^2 := by
  have eqZ : (B.den : ℤ)*a = (d : ℤ)*B.num := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have nonzero : (B.den : ℚ) ≠ 0 := by exact_mod_cast B.den_ne_zero
    rw [ha, mul_comm (B.den : ℚ), mul_assoc]
    exact congrArg (fun x : ℚ => d*x) ((eq_div_iff nonzero).mp B.num_div_den.symm)
  have eqN : B.den*a.natAbs = d*B.num.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs eqZ
  have abs₂ : 37^2 ∣ a.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr h₂
  have abs₃ : ¬ 37^3 ∣ a.natAbs := by
    intro h
    apply h₃
    exact Int.natAbs_dvd_natAbs.mp (by simpa using h)
  have dv : 37^2 ∣ B.num.natAbs := by
    apply (hd.pow_left 2).dvd_mul_left.mp
    rw [← eqN]
    exact dvd_mul_of_dvd_right abs₂ _
  obtain ⟨R, hR⟩ := dv
  have den37 : Nat.Coprime B.den 37 := by
    apply Nat.Coprime.of_dvd_right _ B.reduced.symm
    rw [hR]
    exact dvd_mul_of_dvd_left (by decide : 37 ∣ 37^2) _
  have denR : Nat.Coprime B.den R := by
    apply Nat.Coprime.of_dvd_right _ B.reduced.symm
    rw [hR]
    exact dvd_mul_left R _
  have not_dvd : ¬ 37 ∣ R := by
    intro h
    apply abs₃
    apply (den37.symm.pow_left 3).dvd_mul_left.mp
    rw [eqN, hR]
    apply dvd_mul_of_dvd_right
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ h
  have pos : 0 < R := Nat.pos_of_ne_zero (fun hz => not_dvd (hz ▸ dvd_zero _))
  have cop : Nat.Coprime 37 R := (by decide : Nat.Prime 37).coprime_iff_not_dvd.mpr not_dvd
  refine ⟨R, pos, cop, hR, denR, den37, ?_⟩
  rw [eqN, hR, mul_comm (37^2 : ℕ), mul_assoc]


end LeanProofs.OCP.KellnerGcd
