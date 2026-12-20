import LeanProofs.OCP.KellnerGcd.CRT
import LeanProofs.OCP.KellnerGcd.Lift
import Mathlib.Algebra.Polynomial.Roots


namespace LeanProofs.OCP.KellnerGcd


open Polynomial

namespace KellnerTransport

/-- A lift at 37 and the auxiliary coprimality conditions hold simultaneously.
The value at zero is the constant coefficient a. -/
theorem witness (d R g n : ℕ) (hd : Nat.Coprime 37 d)
    (hR : Nat.Coprime 37 R) (hg : Nat.Coprime 37 g)
    (a b A B : ℤ)
    (ha : a = 37^2*(26*(d:ℤ)+37*A)) (hb : b = 37^2*(30*(d:ℤ)+37*B))
    (G : ℤ[X]) (hG : G.eval 0 = 0) :
    ∃ u : ℕ, 0 < u ∧ Nat.Coprime d u ∧
      ∃ t : ℤ,
        a + b*((R*g*u:ℕ):ℤ)^2 + 37^3*G.eval ((R*g*u:ℕ):ℤ) = a + ((R*g*u:ℕ):ℤ)*t ∧
        (37:ℤ)^(n+1) ∣ a + b*((R*g*u:ℕ):ℤ)^2 + 37^3*G.eval ((R*g*u:ℕ):ℤ) := by
  have dif : Kellner.IntegralDifferences (fun x => G.eval x) :=
    fun x y => Polynomial.sub_dvd_eval_sub x y G
  obtain ⟨x,hx⟩ := KellnerLift.witness d hd A B _ dif n
  obtain ⟨u,hu,hdu,hy⟩ := KellnerCRT.witness d R g n x hd.symm hR.symm hg.symm
  let y : ℤ := ((R*g*u:ℕ):ℤ)
  have hy0 : y ∣ G.eval y := by
    simpa only [hG, sub_zero] using Polynomial.sub_dvd_eval_sub y 0 G
  obtain ⟨v,hv⟩ := hy0
  refine ⟨u,hu,hdu,b*y + 37^3*v, ?_, ?_⟩
  · change a + b*y^2 + 37^3*G.eval y = a + y*(b*y + 37^3*v)
    rw [hv]
    ring
  · obtain ⟨w,hw⟩ := dif y x
    rw [← ha, ← hb] at hx
    change (37:ℤ)^(n+1) ∣ a + b*y^2 + 37^3*G.eval y
    have he : G.eval y = G.eval x + (y-x)*w := by
      rw [← hw]
      ring
    rw [show a + b*y^2 + 37^3*G.eval y =
      (a + b*x^2 + 37^3*G.eval x) + (y-x)*(b*(y+x) + 37^3*w) by rw [he]; ring]
    exact Int.dvd_add hx (dvd_mul_of_dvd_left hy _)


end KellnerTransport


end LeanProofs.OCP.KellnerGcd
