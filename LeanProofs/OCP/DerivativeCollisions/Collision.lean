import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Ported from open-conjectures-public at commit ba5d7c6,
`problems/derivative-collisions/lean/DerivativeCollision.lean`, unchanged apart from the namespace.

Integer-valued derivatives cannot be injective on positive integers.
No restriction is imposed at zero. -/
namespace LeanProofs.OCP.DerivativeCollisions

def Rule (D : ℕ → ℤ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → D (x*y) = x * D y + y * D x

def Apart (D : ℕ → ℤ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → D x = D y → x = y

def Slope (D : ℕ → ℤ) (v : ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ D n = (n : ℤ)*v

variable {D : ℕ → ℤ}

lemma one (h : Rule D) : D 1 = 0 := by
  have b := h 1 1 (by decide) (by decide)
  norm_num at b
  omega

lemma power (h : Rule D) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n : ℤ)*D (n^k) = (n^k : ℤ)*k*D n := by
  induction k with
  | zero => simp [one h]
  | succ k ih =>
    rw [pow_succ, h _ _ (pow_pos hn _) hn, pow_succ, Nat.cast_pow, Nat.cast_succ]
    linear_combination (n : ℤ)*ih

lemma scaled (h : Rule D) {n : ℕ} (hn : 0 < n) (k : ℕ) {v : ℤ}
    (hv : (k : ℤ) * D n = n * v) : D (n^k) = (n^k : ℤ) * v := by
  apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by positivity)
  rw [power h hn]
  linear_combination (n^k : ℤ) * hv

lemma realised (h : Rule D) {n : ℕ} (hn : 0 < n) : Slope D (D n) := by
  exact ⟨n^n, pow_pos hn _, by rw [Nat.cast_pow]; exact scaled h hn _ rfl⟩

lemma plus (h : Rule D) {u v : ℤ} (hu : Slope D u) (hv : Slope D v) :
    Slope D (u+v) := by
  obtain ⟨n, hn, un⟩ := hu
  obtain ⟨m, hm, vm⟩ := hv
  exact ⟨n*m, mul_pos hn hm, by rw [h _ _ hn hm, un, vm, Nat.cast_mul]; ring⟩

lemma times (h : Rule D) {u : ℤ} (hu : Slope D u) (k : ℕ) :
    Slope D (u*k) := by
  obtain ⟨n, hn, un⟩ := hu
  refine ⟨n^k, pow_pos hn _, ?_⟩
  rw [Nat.cast_pow]
  apply scaled h hn
  rw [un]
  ring

lemma pos (h : Rule D) (ha : Apart D) (ht : 0 < D 2) {x : ℕ} (hx : 1 < x) :
    0 < D x := by
  by_contra! hn
  let a := (D 2).toNat
  let b := (-D x).toNat
  have ha' : (a : ℤ) = D 2 := by omega
  have hb' : (b : ℤ) = -D x := by omega
  have hag : 0 < a := by omega
  have hx' : 0 < x := by omega
  let u := x^(x*a)
  let v := 2^(2*b)
  have hu : 1 < u := one_lt_pow₀ hx (by positivity)
  have hv : 0 < v := by unfold v; positivity
  have pu : D u = (u : ℤ) * (D x * D 2) := by
    unfold u
    rw [Nat.cast_pow]
    apply scaled h hx'
    rw [Nat.cast_mul, ha']
    ring
  have pv : D v = (v : ℤ) * (D 2 * (-D x)) := by
    unfold v
    rw [Nat.cast_pow]
    apply scaled h (by decide : 0 < (2:ℕ))
    rw [Nat.cast_mul, hb']
    ring
  have he : D (u*v) = D 1 := by
    rw [one h, h _ _ (by omega) hv, pu, pv]
    ring
  have hc := ha _ _ (mul_pos (by omega) hv) (by decide) he
  nlinarith


/-- Bound one representative in every attained residue class. -/
lemma reps (a : ℤ) (r : ℕ) : ∃ C : ℕ, ∀ t : ℤ, 0 ≤ t % a → t % a < r →
    Slope D t → ∃ u : ℤ, Slope D u ∧ u % a = t % a ∧ u ≤ C := by
  induction r with
  | zero => exact ⟨0, fun _ h1 h2 _ => by omega⟩
  | succ r ih =>
    obtain ⟨C, hc⟩ := ih
    by_cases h : ∃ u, Slope D u ∧ u % a = (r : ℤ)
    · obtain ⟨u, hu, hr⟩ := h
      refine ⟨C+u.toNat, ?_⟩
      intro t h1 h2 ht
      by_cases e : t % a = (r : ℤ)
      · exact ⟨u, hu, hr.trans e.symm, by omega⟩
      obtain ⟨v, hv, he, _⟩ := hc t h1 (by omega) ht
      exact ⟨v, hv, he, by omega⟩
    · refine ⟨C, ?_⟩
      intro t h1 h2 ht
      have e : t % a ≠ (r : ℤ) := fun he => h ⟨t, ht, he⟩
      exact hc t h1 (by omega) ht

lemma monotone (h : Rule D) (ha : Apart D) (ht : 0 < D 2) :
    ∃ C : ℕ, ∀ x y : ℕ, 0 < x → x ≤ y →
        D x + (x : ℤ)*C ≤ D y + (y : ℤ)*C := by
  let a := D 2
  have hp : 0 < a := ht
  have hs : Slope D a := realised h (by decide : 0 < (2:ℕ))
  obtain ⟨C, hc⟩ := reps (D:=D) a a.toNat
  have step (x : ℕ) (hx : 0 < x) : D x - D (x+1) ≤ (C : ℤ) := by
    by_contra! large
    let r := D x - D (x+1)
    let t := D x + D (x+1)*(a-1)
    have hq : 0 < x+1 := by omega
    have ht' : Slope D t := by
      have H := plus h (realised h hx) (times h (realised h hq) (a-1).toNat)
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ a-1)] at H
      exact H
    obtain ⟨u, hu, heq, ub⟩ := hc t (Int.emod_nonneg _ (by omega))
      (by have := Int.emod_lt_of_pos t hp; omega) ht'
    have he : r % a = u % a := by
      rw [heq, show t = r + D (x+1)*a by unfold t r; ring, Int.add_mul_emod_self_right]
    have hd : (r-u)%a = 0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
    have hru : 0 ≤ r-u := by unfold r; omega
    have hk := times h hs ((r-u)/a).toNat
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hru hp.le), Int.mul_ediv_cancel'
      (Int.dvd_of_emod_eq_zero hd)] at hk
    have hw := plus h hu hk
    rw [show u+(r-u) = r by ring] at hw
    obtain ⟨m, hm, hm'⟩ := hw
    have hd' : D (m*x) = D (m*(x+1)) := by
      rw [h _ _ hm hx, h _ _ hm hq, hm', Nat.cast_add, Nat.cast_one]
      unfold r
      ring
    have hz := ha _ _ (mul_pos hm hx) (mul_pos hm hq) hd'
    rw [Nat.mul_succ] at hz
    omega
  refine ⟨C, ?_⟩
  intro x y hx hxy
  induction hxy with
  | refl => exact le_rfl
  | @step y hy ih =>
    have hstep := step y (Nat.lt_of_lt_of_le hx hy)
    rw [Nat.cast_succ]; change D y - D y.succ ≤ _ at hstep
    linarith only [hstep, ih]

lemma binom {A B : ℕ} (hab : A < B) (r : ℕ) :
    (r+1)*A^r ≤ B^(r+1) := by
  induction r with
  | zero => simp; omega
  | succ r ih =>
    have aux : A^(r+1) ≤ B^(r+1) := Nat.pow_le_pow_left hab.le _
    calc
      _ = (r+1)*A^r*A + A^(r+1) := by ring
      _ ≤ B^(r+1)*A + B^(r+1) := Nat.add_le_add (Nat.mul_le_mul_right _ ih) aux
      _ = B^(r+1)*(A+1) := by ring
      _ ≤ B^(r+1)*B := Nat.mul_le_mul_left _ hab
      _ = _ := by rw [pow_succ B (r+1)]


lemma growth {A B : ℕ} (ha : 0 < A) (hab : A < B) (C : ℕ) :
    ∃ k n : ℕ, k+C+1 < n ∧ n*A^(k+1) ≤ B^k ∧ B^k < (n+1)*A^(k+1) := by
  let r := (C+6)*A^3
  let k := 2*(r+1)
  have h1 : (k+C+2)*A^3 ≤ (r+1)^2 := by
    have ha1 : k+C+2 ≤ (r+1)*(C+6) := by unfold k; nlinarith
    calc
      _ ≤ (r+1)*(C+6)*A^3 := Nat.mul_le_mul_right _ ha1
      _ = (r+1)*r := by rw [mul_assoc]
      _ ≤ _ := by nlinarith
  have h2 : (k+C+2)*A^(k+1) ≤ B^k := by
    calc
      _ = (k+C+2)*A^3*(A^r)^2 := by
        rw [← pow_mul, mul_assoc, ← pow_add]
        congr 2
        unfold k
        omega
      _ ≤ (r+1)^2*(A^r)^2 := Nat.mul_le_mul_right _ h1
      _ = ((r+1)*A^r)^2 := (mul_pow _ _ _).symm
      _ ≤ (B^(r+1))^2 := Nat.pow_le_pow_left (binom hab r) _
      _ = _ := by rw [← pow_mul, mul_comm (r+1)]
  refine ⟨k, B^k/A^(k+1), (Nat.le_div_iff_mul_le (by positivity)).mpr h2,
      Nat.div_mul_le_self _ _, ?_⟩
  rw [mul_comm]
  exact Nat.lt_mul_div_succ _ (by positivity)

lemma impossible (h : Rule D) (hsep : Apart D) (ht : 0 < D 2)
    {A B : ℕ} {e : ℤ} (he : 0 < e) (ha : 0 < A) (hab : A < B)
    (hA : D A = (A : ℤ)*e) (hB : D B = (B : ℤ)*e) : False := by
  obtain ⟨C, hc⟩ := monotone h hsep ht
  obtain ⟨k, n, hn, hlo, hhi⟩ := growth ha hab C
  have hb : 0 < B := ha.trans hab
  have hp := pos h hsep ht (by omega : 1 < n)
  have hm := hc _ _ (mul_pos (by omega) (pow_pos ha _)) hlo
  have hu : D (A^(k+1)) = (A^(k+1) : ℤ) * ((k+1:ℕ)*e) := by
    apply scaled h ha
    rw [hA]; ring
  have hv : D (B^k) = (B^k : ℤ) * (k*e) := by
    apply scaled h hb
    rw [hB]; ring
  rw [h _ _ (by omega) (pow_pos ha _), hu, hv, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hm
  have hw : (B:ℤ)^k < ((n:ℤ)+1)*A^(k+1) := by exact_mod_cast hhi
  have hl := mul_le_mul_of_nonneg_right hw.le (by positivity : 0 ≤ (k:ℤ)*e+C)
  have hne : (n : ℤ)*e > k*e + C := by
    have hd : 0 < (n : ℤ)-k := by omega
    have hz := mul_le_mul_of_nonneg_left (by omega : 1 ≤ e) hd.le
    linarith only [hz, show (k : ℤ)+C+1 < n by exact_mod_cast hn]
  have hz := mul_pos (show (0 : ℤ) < (A:ℤ)^(k+1) by positivity)
      (show 0 < n*e - (k*e+C) + D n by linarith)
  linarith only [hz, hl, hm]

lemma contradiction (h : Rule D) (ha : Apart D) (ht : 0 < D 2) : False := by
  have hs := pos h ha ht (by decide : 1 < (3:ℕ))
  let i := 2*(D 3).toNat
  let j := 3*(D 2).toNat
  have hi : (i : ℤ) = 2*D 3 := by unfold i; simp [hs.le]
  have hj : (j : ℤ) = 3*D 2 := by unfold j; simp [ht.le]
  let e := D 2 * D 3
  have he : 0 < e := mul_pos ht hs
  have hA : D (2^i) = ((2^i : ℕ):ℤ)*e := by
    rw [Nat.cast_pow]
    apply scaled h (by decide : 0 < (2:ℕ))
    rw [hi]
    norm_num
    unfold e
    ring
  have hB : D (3^j) = ((3^j : ℕ):ℤ)*e := by
    rw [Nat.cast_pow]
    apply scaled h (by decide : 0 < (3:ℕ))
    rw [hj]
    norm_num
    unfold e
    ring
  rcases lt_trichotomy (2^i) (3^j) with hl|eq|hr
  · exact impossible h ha ht he (by positivity) hl hA hB
  · have hd : 2 ∣ (3:ℕ)^j := by
      rw [← eq]
      exact dvd_pow_self _ (by omega)
    have hz := Nat.prime_two.dvd_of_dvd_pow hd
    exact (by decide : ¬ (2:ℕ) ∣ 3) hz
  · exact impossible h ha ht he (by positivity) hr hB hA

/-- Ufnarovski and Åhlander, Conjecture 16, restricted to positive inputs.
This immediately precludes the bijection in their Conjecture 15. -/
theorem collision (D : ℕ → ℤ) (h : Rule D) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ D x = D y := by
  by_contra bad
  have ha : Apart D := fun x y hx hy he => Classical.byContradiction fun hne => bad ⟨x, y, hx, hy, hne, he⟩
  rcases lt_trichotomy (D 2) 0 with hn|hz|hp
  · have h' : Rule (fun n => -D n) := by
      intro x y hx hy
      change - D (x*y) = _
      rw [h x y hx hy]
      ring
    have ha' : Apart (fun n => -D n) := fun x y hx hy he =>
      ha x y hx hy (neg_inj.mp he)
    exact contradiction h' ha' (neg_pos.mpr hn)
  · exact (by decide : (2:ℕ) ≠ 1)
      (ha _ _ (by decide) (by decide) (hz.trans (one h).symm))
  · exact contradiction h ha hp

end LeanProofs.OCP.DerivativeCollisions
