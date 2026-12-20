import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith


namespace LeanProofs.OCP.ErdosMoserReciprocals


/-! The reciprocal-square obstruction for the equality case in
the denominator-prime problem. The product and congruence hypotheses are explicit. -/
namespace Reciprocal
open Finset

private def f (u n : ℕ) : ℚ := -(u:ℚ)^2 * 2 / (2*(n:ℚ) - 1)

private theorem upper (u : ℕ) (s : Finset ℕ) (hu : 12 ≤ u)
    (hs : ∀ q ∈ s, Nat.Prime q) (hd : ∀ q ∈ s, q ∣ u) :
    (∑ q ∈ s, (u/q)^2) + 4*u < u^2 := by
  have sub : s ⊆ Ico 2 (u+1) := fun q hq => mem_Ico.mpr
    ⟨(hs q hq).two_le, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (hd q hq))⟩
  have hq (q : ℕ) (h : 2 ≤ q) :
      ((u:ℚ)/q)^2 ≤ f u (q+1) - f u q := by
    have q2 : 2 ≤ (q:ℚ) := by exact_mod_cast h
    have qpos : (0:ℚ) < q := by linarith
    have qpos' : (0:ℚ) < 2*q - 1 := by linarith
    have qpos'' : (0:ℚ) < 2*(q+1) - 1 := by linarith
    have prod : (0:ℚ) < (2*q - 1) * (2*(q+1) - 1) :=
      mul_pos qpos' qpos''
    have eq : f u (q+1) - f u q =
        4 * (u:ℚ)^2 / ((2*q - 1) * (2*(q+1) - 1)) := by
      unfold f
      push_cast
      rw [div_sub_div _ _ (ne_of_gt qpos'') (ne_of_gt qpos'), mul_comm (2*((q:ℚ)+1)-1)]
      ring
    rw [eq, div_pow, div_le_div_iff₀ (pow_pos qpos 2) prod]
    linarith only [sq_nonneg (u:ℚ)]
  have main : ((∑ q ∈ s, (u/q)^2 : ℕ):ℚ) ≤ f u (u+1) - f u 2 := by
    rw [Nat.cast_sum, ← sum_Ico_sub (f u) (show 2 ≤ u+1 by omega)]
    refine le_trans (sum_le_sum (g:=fun q => f u (q+1) - f u q) ?_)
      (sum_le_sum_of_subset_of_nonneg sub ?_)
    · intro q hh
      have qp := (hs q hh).pos
      rw [Nat.cast_pow, Nat.cast_div (hd q hh) (by positivity : (q:ℚ) ≠ 0)]
      exact hq q (hs q hh).two_le
    · intro q hh _
      exact le_trans (sq_nonneg _) (hq q (mem_Ico.mp hh).1)
  have u12 : 12 ≤ (u:ℚ) := by exact_mod_cast hu
  have neg : f u (u+1) < 0 := by
    unfold f
    push_cast
    have : (0:ℚ) < 2 * (u+1) - 1 := by linarith
    have up : (0:ℚ) < u := by linarith
    exact div_neg_of_neg_of_pos (by nlinarith) this
  have c : f u 2 = -(u:ℚ)^2 * 2/3 := by unfold f; norm_num
  have hg := mul_nonneg (show 0 ≤ (u:ℚ) - 12 by linarith) (show (0:ℚ) ≤ u by linarith)
  have goal : ((∑ q ∈ s, (u/q)^2 : ℕ):ℚ) + 4 * u < (u:ℚ)^2 := by linarith
  exact_mod_cast goal

private theorem square {q y : ℕ} (_hq : Nat.Prime q)
    (he : q = 2 → Odd y) (h : q ≠ 2 → q^2 ∣ y+1+2*q) :
    y^2 + 4*(q*y) ≡ 1 [MOD q^2] := by
  by_cases two : q = 2
  · obtain ⟨a,rfl⟩ := he two
    subst q
    have eq : (2*a+1)^2+4*(2*(2*a+1)) = 1 + 2^2*(a^2+5*a+2) := by ring
    rw [eq]
    simp
  have hh := Nat.modEq_zero_iff_dvd.mpr (h two)
  have h0 := (hh.pow 2).add (Nat.ModEq.rfl (a := 1))
  have h1 := hh.mul_left 2
  have h2 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (q^2) 4)
  have t := h0.trans (show 0^2 + 1 ≡ 1 + 4*q^2 + 2*(y+1+2*q) [MOD q^2] from by
    simpa using ((h2.add_left 1).add h1).symm)
  have aux : (y+1+2*q)^2+1 = y^2+4*(q*y)+4*q^2+2*(y+1+2*q) := by ring
  rw [aux] at t
  exact Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ t)

/-- A squarefree product of primes at least 12 cannot satisfy the
second-digit conditions that the square-root endpoint would require. -/
theorem obstruction {u : ℕ} {s : Finset ℕ} (hu : 12 ≤ u)
    (hs : ∀ q ∈ s, Nat.Prime q) (hprod : (∏ q ∈ s, q) = u)
    (hc : ∀ q ∈ s, q ≠ 2 → q^2 ∣ u/q+1+2*q) : False := by
  have hd (q : ℕ) (hq : q ∈ s) : q ∣ u := by
    rw [← hprod]
    exact dvd_prod_of_mem (fun q => q) hq
  let A := (∑ q ∈ s, (u/q)^2) + 4*u
  have loc (q : ℕ) (hq : q ∈ s) : A ≡ 1 [MOD q^2] := by
    have he (e : q = 2) : Odd (u/q) := by
      have eq := (prod_erase_mul s (fun i => i) hq).trans hprod
      have dv : u/q = ∏ i ∈ s.erase q, i := by
        rw [← eq, Nat.mul_div_cancel _ (hs q hq).pos]
      rw [dv]
      have cop : Nat.Coprime q (∏ i ∈ s.erase q, i) := by
        apply Nat.Coprime.prod_right
        intro i hi
        have hh := mem_erase.mp hi
        exact (Nat.coprime_primes (hs q hq) (hs i hh.2)).mpr (Ne.symm hh.1)
      subst q
      exact Nat.odd_iff.mpr (by
        have hh := (Nat.prime_two.coprime_iff_not_dvd.mp cop)
        omega)
    have dz : q^2 ∣ ∑ i ∈ s.erase q, (u/i)^2 := by
      apply dvd_sum
      intro i hi
      have hh := mem_erase.mp hi
      have cop := (Nat.coprime_primes (hs q hq) (hs i hh.2)).mpr (Ne.symm hh.1)
      exact pow_dvd_pow_of_dvd (cop.dvd_of_dvd_mul_left
        (show q ∣ i*(u/i) by rw [Nat.mul_div_cancel' (hd i hh.2)]; exact hd q hq)) 2
    have sq := square (hs q hq) he (hc q hq)
    rw [Nat.mul_div_cancel' (hd q hq)] at sq
    unfold A
    rw [← sum_erase_add s (fun i => (u/i)^2) hq, Nat.add_assoc]
    simpa using (Nat.modEq_zero_iff_dvd.mpr dz).add sq
  have crt : (∏ q ∈ s, ((q^2:ℕ):ℤ)) ∣ (1:ℕ) - (A:ℤ) := by
    refine prod_dvd_of_coprime ?_ (fun q hq => (loc q hq).dvd)
    intro i hi j hj hij
    exact (Nat.coprime_pow_primes 2 2 (hs i hi) (hs j hj) hij).isCoprime
  rw [← Nat.cast_prod, prod_pow, hprod] at crt
  have fin : A = 1 := (Nat.modEq_iff_dvd.mpr crt).eq_of_lt_of_lt
    (upper u s hu hs hd) (by nlinarith)
  unfold A at fin
  omega

end Reciprocal


end LeanProofs.OCP.ErdosMoserReciprocals
