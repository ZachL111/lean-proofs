import Std


namespace LeanProofs.OCP.KellnerGcd


namespace Kellner

/-- The power sum with upper endpoint excluded. -/
def powerSum (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => powerSum k n + n^k

set_option maxHeartbeats 1000000 in
theorem small_seed :
    powerSum 282 37 % 37^2 = 148 ∧
    powerSum 284 37 % 37^4 = 962407 ∧
    powerSum 1616 37 % 37^4 = 1316978 := by decide +kernel

/-- The non-quadratic part may be any function with integral divided differences. -/
def IntegralDifferences (G : Int → Int) : Prop :=
  ∀ x y, ∃ c : Int, G x - G y = (x-y)*c

def quadratic (p a b : Int) (G : Int → Int) (x : Int) : Int :=
  b + a*x^2 + p*G x

theorem lift (p a b u t : Int) (G : Int → Int) (hG : IntegralDifferences G)
    (hroot : ∃ r : Int, b + a*u^2 = p*r)
    (hinv : ∃ s : Int, 2*a*u*t = 1 + p*s) (n : Nat) :
    ∃ x d q : Int, x = u + p*d ∧ quadratic p a b G x = p^(n+1)*q := by
  obtain ⟨r, hr⟩ := hroot
  obtain ⟨s, hs⟩ := hinv
  induction n with
  | zero =>
    refine ⟨u, 0, r + G u, ?_, ?_⟩
    · grind
    · unfold quadratic
      grind
  | succ n ih =>
    obtain ⟨x,d,q,hx,hq⟩ := ih
    let y := x - p^(n+1)*q*t
    obtain ⟨c,hc⟩ := hG y x
    refine ⟨y, d - p^n*q*t, q*(-s - 2*a*t*d + p^n*q*t^2*a - c*t), ?_, ?_⟩
    · unfold y
      rw [Int.pow_succ]
      grind
    · calc
        quadratic p a b G y = quadratic p a b G x + (y-x)*(a*(y+x)+p*c) := by
          have : G y = G x + (y-x)*c := by omega
          unfold quadratic
          rw [this]
          grind (splits := 0)
        _ = p^(n+1)*q*(1-2*a*u*t+p*(-2*a*t*d + p^n*q*t^2*a - c*t)) := by
          rw [hq]
          unfold y
          rw [hx, Int.pow_succ p n]
          grind (splits := 0)
        _ = _ := by
          rw [hs, Int.pow_succ p (n+1)]
          grind (splits := 0)

theorem lift_at_37 (G : Int → Int) (hG : IntegralDifferences G) (n : Nat) :
    ∃ x d q : Int, x = 3 + 37*d ∧ quadratic 37 30 26 G x = 37^(n+1)*q :=
  lift 37 30 26 3 22 G hG ⟨8, by decide⟩ ⟨107, by decide⟩ n

/-- Integer polynomials, with coefficients in increasing degree. -/
def horner : List Int → Int → Int
  | [], _ => 0
  | a :: rest, x => a + x * horner rest x

theorem integral_poly (A : List Int) : IntegralDifferences (horner A) := by
  induction A with
  | nil =>
    intro x y
    exact ⟨0, by simp [horner]⟩
  | cons a A ih =>
    intro x y
    obtain ⟨c,hc⟩ := ih x y
    refine ⟨horner A y + x*c, ?_⟩
    have : horner A x = horner A y + (x-y)*c := by omega
    simp only [horner, this]
    grind (splits := 0)

theorem lift_polynomial_37 (A : List Int) (n : Nat) :
    ∃ x d q : Int, x = 3 + 37*d ∧
      26 + 30*x^2 + 37*horner A x = 37^(n+1)*q :=
  lift_at_37 _ (integral_poly A) n

/-- The exponent lifting argument in an integral coordinate.
The step law is the hypothesis obtained from the separate Bernoulli sum argument. -/
def StepLaw (p : Nat) (a : Int) (F : Nat → Int) (h : Nat) : Prop :=
  ∀ (i t n : Nat), n < h → ∃ c : Int,
    F (i + p^n*t) = F i + (p:Int)^n*(a*t + p*c)

theorem hit_digits (p : Nat) (hp : p > 0) (a t : Int) (F : Nat → Int)
    (hinv : ∃ s : Int, a*t = 1 + p*s)
    (target : Int) (n : Nat) (hF : StepLaw p a F n) :
    ∃ i : Nat, i < p^n ∧ ∃ q : Int, F i = target + (p:Int)^n*q := by
  obtain ⟨s,hs⟩ := hinv
  induction n with
  | zero => exact ⟨0, by simp, F 0 - target, by simp; omega⟩
  | succ n ih =>
    obtain ⟨i,hi,q,hq⟩ := ih (fun i t j h => hF i t j (by omega))
    let d := ((-t*q) % (p:Int)).toNat
    let z := (-t*q)/(p:Int)
    have hd : (d:Int) = -t*q - p*z := by
      unfold d z
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      have := Int.emod_add_mul_ediv (-t*q) p
      omega
    have hd' : d < p := by
      unfold d
      have := Int.emod_lt_of_pos (-t*q) (show (p:Int) > 0 by omega)
      omega
    obtain ⟨c,hc⟩ := hF i d n (by omega)
    refine ⟨i + p^n*d, ?_, c - s*q - a*z, ?_⟩
    · rw [Nat.pow_succ]
      have := Nat.mul_le_mul_left (p^n) hd'
      rw [Nat.mul_succ] at this
      omega
    · rw [hc,hq,Int.pow_succ,hd]
      have : a*(-t*q - p*z) = -(1+p*s)*q - a*p*z := by rw [← hs]; grind
      rw [this]
      grind (splits := 0)

theorem hit_digits_37 (F : Nat → Int)
    (target : Int) (n : Nat) (hF : StepLaw 37 7 F n) :
    ∃ i : Nat, i < 37^n ∧ ∃ q : Int, F i = target + 37^n*q :=
  hit_digits 37 (by decide) 7 16 F ⟨3, by decide⟩ target n hF

/-- Assembly of the local divisibilities in the exceptional case.
Here N is the absolute numerator, S is the power sum and W = S/m.
The relation d W = p^(2e) X clears the p-integral denominator of F. -/
theorem gcd_bound (p e k m N R u d X S W : Nat) (hk : 3 ≤ k)
    (hN : N = p^(2*e)*R) (hm : m = p^e*R*u) (hS : S = m*W)
    (hcop : p.Coprime R) (hd : p.Coprime d)
    (hR : R ∣ W) (hF : d*W = p^(2*e)*X) (hroot : p^(e*(k-3)) ∣ X) :
    m*N*p^(e*(k-3)) ∣ Nat.gcd S (S + m^k) := by
  have hpows : p^(e*(k-1)) = p^(2*e)*p^(e*(k-3)) := by
    rw [← Nat.pow_add, Nat.mul_comm 2 e, ← Nat.mul_add]
    have : 2 + (k-3) = k-1 := by omega
    rw [this]
  have hP : p^(e*(k-1)) ∣ W := by
    apply (hd.pow_left _).dvd_of_dvd_mul_left
    rw [hF, hpows]
    exact Nat.mul_dvd_mul_left _ hroot
  have hW := (hcop.pow_left _).mul_dvd_of_dvd_of_dvd hP hR
  have hM : p^(e*(k-1))*R ∣ m^(k-1) := by
    rw [hm, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
    have : R ∣ R^(k-1) := by
      simpa using (Nat.pow_dvd_pow R (show 1 ≤ k-1 by omega))
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ this) (Nat.dvd_mul_right _ _)
  have hid : m*N*p^(e*(k-3)) = m*(p^(e*(k-1))*R) := by
    rw [hN,hpows]
    grind
  rw [hid]
  have hs' : m*(p^(e*(k-1))*R) ∣ S := by rw [hS]; exact Nat.mul_dvd_mul_left _ hW
  refine Nat.dvd_gcd hs' (Nat.dvd_add hs' ?_)
  have heq : m^k = m*m^(k-1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ, (by omega : (k-1).succ = k)]
  rw [heq]
  exact Nat.mul_dvd_mul_left _ hM


end Kellner


end LeanProofs.OCP.KellnerGcd
