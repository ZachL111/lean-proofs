import LeanProofs.OCP.CatalanTriangleParity.Base
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
Copied from open-conjectures-public problems/catalan-triangle-parity/lean/CatParity/Chain.lean at commit
ba5d7c6 (namespace and imports changed only).

# The chain identity for the sums `∑ k^(2R+1) C(2n, n-k)^p`

`Asum t z` carries `t` extra factors `C(2n, n-k)`. Vandermonde's identity, applied
for each `k`, gives `Asum (t+1) z = ∑ u, C(z,u) C(2n,n-u) Asum t u`.
-/

namespace LeanProofs.OCP.CatalanTriangleParity
open Finset

/-- Vandermonde step with `n = k + d + e` and `z = k + d`. -/
lemma vand_core (k d e : ℕ) :
    ∑ i ∈ range (d + 1), (k + d).choose (k + i) * (2 * (k + d + e)).choose (d + e - i)
        * (k + i).choose k * (k + i + (k + d + e)).choose (d + e)
      = (k + d).choose k * (k + d + (k + d + e)).choose (d + e)
        * (2 * (k + d + e)).choose (d + e) := by
  have hterm : ∀ i ∈ range (d + 1),
      (k + d).choose (k + i) * (2 * (k + d + e)).choose (d + e - i)
          * (k + i).choose k * (k + i + (k + d + e)).choose (d + e)
        = (k + d).choose k * (2 * (k + d + e)).choose (d + e)
          * (d.choose i * (2 * k + d + e).choose (d + e - i)) := by
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have c1 : (k + d).choose (k + i) * (k + i).choose k = (k + d).choose k * d.choose i := by
      rw [Nat.choose_mul (by omega)]
      congr 2 <;> omega
    have s1 : (2 * (k + d + e)).choose (d + e - i)
        = (2 * (k + d + e)).choose (k + i + (k + d + e)) :=
      Nat.choose_symm_of_eq_add (by omega)
    have c2 : (2 * (k + d + e)).choose (k + i + (k + d + e))
          * (k + i + (k + d + e)).choose (d + e)
        = (2 * (k + d + e)).choose (d + e) * (2 * k + d + e).choose (d + e - i) := by
      rw [Nat.choose_mul (by omega)]
      congr 1
      rw [show 2 * (k + d + e) - (d + e) = 2 * k + d + e by omega,
        show k + i + (k + d + e) - (d + e) = 2 * k + i by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    rw [s1]
    calc (k + d).choose (k + i) * (2 * (k + d + e)).choose (k + i + (k + d + e))
          * (k + i).choose k * (k + i + (k + d + e)).choose (d + e)
        = ((k + d).choose (k + i) * (k + i).choose k)
          * ((2 * (k + d + e)).choose (k + i + (k + d + e))
            * (k + i + (k + d + e)).choose (d + e)) := by ring
      _ = _ := by rw [c1, c2]; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  have V := Nat.add_choose_eq d (2 * k + d + e) (d + e)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    show d + e + 1 = (d + 1) + e by omega, sum_range_add] at V
  have hz : ∑ x ∈ range e, d.choose (d + 1 + x) * (2 * k + d + e).choose (d + e - (d + 1 + x))
      = 0 := sum_eq_zero (fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul])
  simp only at V
  rw [hz, add_zero] at V
  rw [← V, show d + (2 * k + d + e) = k + d + (k + d + e) by omega]
  ring

/-- Vandermonde step in general form. -/
lemma vand (n z k : ℕ) (hz : z ≤ n) :
    ∑ u ∈ range (z + 1), z.choose u * (2 * n).choose (n - u) * u.choose k
        * (u + n).choose (n - k)
      = z.choose k * (z + n).choose (n - k) * (2 * n).choose (n - k) := by
  by_cases hkz : z < k
  · rw [Nat.choose_eq_zero_of_lt hkz]
    simp only [zero_mul]
    exact sum_eq_zero (fun u hu => by
      rw [Nat.choose_eq_zero_of_lt (show u < k by
        have := mem_range.mp hu; omega)]
      simp)
  · push Not at hkz
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkz
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hz
    rw [show k + d + 1 = k + (d + 1) by omega, sum_range_add]
    have h0 : ∑ x ∈ range k, (k + d).choose x * (2 * (k + d + e)).choose (k + d + e - x)
        * x.choose k * (x + (k + d + e)).choose (k + d + e - k) = 0 :=
      sum_eq_zero (fun x hx => by
        rw [Nat.choose_eq_zero_of_lt (show x < k from mem_range.mp hx)]; simp)
    rw [h0, zero_add]
    have := vand_core k d e
    rw [show k + d + e - k = d + e by omega]
    rw [← this]
    refine sum_congr rfl (fun i hi => ?_)
    rw [show k + d + e - (k + i) = d + e - i by omega]

variable (R n : ℕ)

/-- The sums carried along the chain. -/
def Asum (t z : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (k : ℤ) ^ (2 * R + 1) * ((k.factorial * (n - k).factorial : ℕ) : ℤ)
    * ((z.choose k * (z + n).choose (n - k) : ℕ) : ℤ) * (((2 * n).choose (n - k) : ℕ) : ℤ) ^ t

/-- The integer chain sums `G_t(z)`. -/
def Gch : ℕ → ℕ → ℤ
  | 0, z => ∑ u ∈ range (z + 1), ((z.choose u * n.choose u : ℕ) : ℤ) * ((u : ℤ) * ecoef R u)
  | t + 1, z => ∑ u ∈ range (z + 1),
      ((z.choose u * (2 * n).choose (n - u) : ℕ) : ℤ) * Gch t u

lemma Asum_succ (t z : ℕ) (hz : z ≤ n) :
    Asum R n (t + 1) z = ∑ u ∈ range (z + 1),
      ((z.choose u * (2 * n).choose (n - u) : ℕ) : ℤ) * Asum R n t u := by
  unfold Asum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  have V := vand n z k hz
  have V' : ∑ u ∈ range (z + 1), ((z.choose u * (2 * n).choose (n - u) : ℕ) : ℤ)
      * ((u.choose k * (u + n).choose (n - k) : ℕ) : ℤ)
      = ((z.choose k * (z + n).choose (n - k) : ℕ) : ℤ) * (((2 * n).choose (n - k) : ℕ) : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) V
    push_cast at this ⊢
    rw [← this]
    exact sum_congr rfl (fun u _ => by ring)
  have hc : ∀ u ∈ range (z + 1), ((z.choose u * (2 * n).choose (n - u) : ℕ) : ℤ)
      * ((k : ℤ) ^ (2 * R + 1) * ((k.factorial * (n - k).factorial : ℕ) : ℤ)
        * ((u.choose k * (u + n).choose (n - k) : ℕ) : ℤ) * (((2 * n).choose (n - k) : ℕ) : ℤ) ^ t)
      = ((k : ℤ) ^ (2 * R + 1) * ((k.factorial * (n - k).factorial : ℕ) : ℤ)
          * (((2 * n).choose (n - k) : ℕ) : ℤ) ^ t)
        * (((z.choose u * (2 * n).choose (n - u) : ℕ) : ℤ)
          * ((u.choose k * (u + n).choose (n - k) : ℕ) : ℤ)) := fun u _ => by ring
  rw [sum_congr rfl hc, ← mul_sum, V', pow_succ]
  ring

lemma A0_term (k u : ℕ) (hku : k ≤ u) (hun : u ≤ n) :
    (2 * u).factorial * (k.factorial * (n - k).factorial) * (u.choose k * (u + n).choose (n - k))
      = u.factorial * (u + n).factorial * (2 * u).choose (u - k) := by
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < (u - k).factorial * (u + k).factorial by positivity)
  have h1 := Nat.choose_mul_factorial_mul_factorial hku
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ u + n by omega)
  rw [show u + n - (n - k) = u + k by omega] at h2
  have h3 := Nat.choose_mul_factorial_mul_factorial (show u - k ≤ 2 * u by omega)
  rw [show 2 * u - (u - k) = u + k by omega] at h3
  calc (2 * u).factorial * (k.factorial * (n - k).factorial) * (u.choose k * (u + n).choose (n - k))
        * ((u - k).factorial * (u + k).factorial)
      = (2 * u).factorial * (u.choose k * k.factorial * (u - k).factorial)
        * ((u + n).choose (n - k) * (n - k).factorial * (u + k).factorial) := by ring
    _ = u.factorial * (u + n).factorial
        * ((2 * u).choose (u - k) * (u - k).factorial * (u + k).factorial) := by
      rw [h1, h2, h3]; ring
    _ = _ := by ring

lemma Asum_zero (u : ℕ) (hun : u ≤ n) :
    ((2 * u).factorial : ℤ) * Asum R n 0 u
      = (u.factorial : ℤ) * ((u + n).factorial : ℤ) * hsum R u := by
  unfold Asum hsum
  rw [show n + 1 = (u + 1) + (n - u) by omega, sum_range_add]
  have hz : ∑ x ∈ range (n - u), ((u + 1 + x : ℕ) : ℤ) ^ (2 * R + 1)
      * (((u + 1 + x).factorial * (n - (u + 1 + x)).factorial : ℕ) : ℤ)
      * ((u.choose (u + 1 + x) * (u + n).choose (n - (u + 1 + x)) : ℕ) : ℤ)
      * (((2 * n).choose (n - (u + 1 + x)) : ℕ) : ℤ) ^ 0 = 0 :=
    sum_eq_zero (fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
  rw [hz, add_zero, mul_sum, mul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  have hku : k ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have T := congrArg (fun x : ℕ => (x : ℤ)) (A0_term n k u hku hun)
  push_cast at T ⊢
  linear_combination (k : ℤ) ^ (2 * R + 1) * T

lemma Asum_zero_zero : Asum R n 0 0 = 0 := by
  have h := Asum_zero R n 0 (Nat.zero_le _)
  rw [hsum_zero] at h
  simpa using h

lemma Asum_zero' (u : ℕ) (hun : u ≤ n) :
    2 * (u.factorial : ℤ) * Asum R n 0 u = (u : ℤ) * ((u + n).factorial : ℤ) * ecoef R u := by
  cases u with
  | zero => simp [Asum_zero_zero]
  | succ v =>
    have h1 := Asum_zero R n (v + 1) hun
    have h2 := hsum_eq R v
    have hne : ((2 * v + 1).factorial : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    have e1 : (2 * (v + 1)).factorial = (2 * v + 2) * (2 * v + 1).factorial := by
      rw [show 2 * (v + 1) = (2 * v + 1) + 1 by ring, Nat.factorial_succ]
    have e2 : (v + 1).factorial = (v + 1) * v.factorial := Nat.factorial_succ v
    rw [e1, e2] at h1
    rw [e2]
    push_cast at h1 h2 ⊢
    linear_combination (v.factorial : ℤ) * h1 + ((v : ℤ) + 1) * ((v + 1 + n).factorial : ℤ) * h2

lemma coef_id (u : ℕ) (hun : u ≤ n) :
    n.factorial * (2 * n).choose (n - u) * (u + n).factorial
      = (2 * n).factorial * n.choose u * u.factorial := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (n - u).factorial by positivity)
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n - u ≤ 2 * n by omega)
  rw [show 2 * n - (n - u) = u + n by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hun
  calc n.factorial * (2 * n).choose (n - u) * (u + n).factorial * (n - u).factorial
      = n.factorial * ((2 * n).choose (n - u) * (n - u).factorial * (u + n).factorial) := by
        ring
    _ = (2 * n).factorial * (n.choose u * u.factorial * (n - u).factorial) := by
        rw [h1, h2]; ring
    _ = _ := by ring

lemma G_base (z : ℕ) (hz : z ≤ n) :
    2 * (n.factorial : ℤ) * Asum R n 1 z = ((2 * n).factorial : ℤ) * Gch R n 0 z := by
  rw [Asum_succ R n 0 z hz]
  simp only [Gch]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun u hu => ?_)
  have huz : u ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hu)
  have hun : u ≤ n := le_trans huz hz
  have h1 := Asum_zero' R n u hun
  have h2 := congrArg (fun x : ℕ => (x : ℤ)) (coef_id n u hun)
  push_cast at h2 ⊢
  have hne : (u.factorial : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination ((z.choose u : ℤ) * (n.factorial : ℤ) * ((2 * n).choose (n - u) : ℤ)) * h1
    + ((z.choose u : ℤ) * ((u : ℤ) * ecoef R u)) * h2

lemma G_main (t z : ℕ) (hz : z ≤ n) :
    2 * (n.factorial : ℤ) * Asum R n (t + 1) z = ((2 * n).factorial : ℤ) * Gch R n t z := by
  induction t generalizing z with
  | zero => exact G_base R n z hz
  | succ t ih =>
    rw [Asum_succ R n (t + 1) z hz]
    simp only [Gch]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl (fun u hu => ?_)
    have huz : u ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hu)
    have := ih u (le_trans huz hz)
    linear_combination ((z.choose u * (2 * n).choose (n - u) : ℕ) : ℤ) * this

/-- `T_p = ∑_{k=0}^{n} k^(2R+1) C(2n, n-k)^p`. -/
def Tsum (p : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (k : ℤ) ^ (2 * R + 1) * (((2 * n).choose (n - k) : ℕ) : ℤ) ^ p

lemma Asum_top (t : ℕ) : Asum R n t n = (n.factorial : ℤ) * Tsum R n (t + 1) := by
  unfold Asum Tsum
  rw [mul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_mul_factorial_mul_factorial hk')
  rw [show n + n = 2 * n by ring]
  push_cast at h1 ⊢
  rw [pow_succ]
  linear_combination (k : ℤ) ^ (2 * R + 1) * (((2 * n).choose (n - k) : ℕ) : ℤ) ^ t
    * (((2 * n).choose (n - k) : ℕ) : ℤ) * h1

/-- The chain identity: `2 T_{t+2} = C(2n, n) G_t(n)`. -/
theorem Tsum_eq (t : ℕ) :
    2 * Tsum R n (t + 2) = (((2 * n).choose n : ℕ) : ℤ) * Gch R n t n := by
  have h1 := G_main R n t n le_rfl
  rw [Asum_top] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h2
  rw [← h2] at h1
  have hne : ((n.factorial : ℤ)) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  push_cast at h1
  linear_combination h1

end LeanProofs.OCP.CatalanTriangleParity
