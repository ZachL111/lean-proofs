import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity


namespace LeanProofs.OCP.KellnerGcd

open Polynomial Finset

/-! Scaling Faulhaber's polynomial at multiples of 37.
The common multiplier omits 37. In degrees at least four the argument
supplies all powers of 37 needed to clear denominators. -/
namespace KellnerScale
def L (k : ℕ) := ∏ p ∈ range (k+2) with p.Prime ∧ p ≠ 37, p

lemma unit (k : ℕ) : Nat.Coprime 37 (L k) := by
  apply Nat.Coprime.prod_right
  intro q h
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
  exact (Nat.coprime_primes (by decide) h₁).mpr (Ne.symm h₂)

lemma integer {k i c : ℕ} (hi : i ≤ k) (hc : 36 ∣ i → 37 ∣ c) :
    ∃ z : ℤ, (z : ℚ) = (L k : ℚ) * c * bernoulli i := by
  have prime : ∀ q : ℕ, q ≤ k+1 → q.Prime → q - 1 ∣ i → q ∣ L k * c := by
    intro q hq hpr hd
    by_cases h : q = 37
    · subst q; exact dvd_mul_of_dvd_right (hc hd) _
    · apply dvd_mul_of_dvd_left
      exact dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,h⟩)
  rcases Nat.even_or_odd i with ev|od
  · obtain ⟨j,hj⟩ := ev
    rw [← two_mul] at hj
    subst i
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen j
    let T := (range (2*j+2)).filter (fun q => q.Prime ∧ q-1 ∣ 2*j)
    have hm : ∀ q ∈ T, ((L k * c / q : ℕ) : ℚ) =
        ((L k : ℚ) * c) * (1 / q) := by
      intro q hq
      obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hq
      have hq' := mem_range.mp h₁
      rw [Nat.cast_div (prime q (by omega) h₂ h₃) (by exact_mod_cast h₂.ne_zero), Nat.cast_mul]
      ring
    refine ⟨(L k * c : ℕ) * z - ∑ q ∈ T, ((L k * c / q : ℕ) : ℤ), ?_⟩
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [sum_congr (s₂ := T) rfl hm, ← mul_sum, hz]
    change _ * (bernoulli _ + ∑ q ∈ T, (1 : ℚ) / q) - _ = _
    ring
  · by_cases e : i = 1
    · subst i
      have h := prime 2 (by omega) (by decide) (by decide)
      refine ⟨-((L k * c / 2 : ℕ) : ℤ), ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, Nat.cast_div h (by norm_num), bernoulli_one]
      push_cast
      ring
    · exact ⟨0, by rw [bernoulli_eq_zero_of_odd od (by have := od.pos; omega)]; simp⟩

def S (k m : ℕ) := ∑ i ∈ range m, i^k

lemma faul (k x : ℕ) :
    (((k+1)*L k : ℕ) : ℚ) * S k (37*x) =
    ((37*x : ℕ) : ℚ) * ∑ i ∈ range (k+1),
      ((L k : ℚ) * bernoulli i * (k+1).choose i * 37^(k-i)) * (x:ℚ)^(k-i) := by
  unfold S
  push_cast
  rw [sum_range_pow]
  push_cast
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show k+1-i = k-i+1 by have := mem_range.mp hi; omega, pow_succ, mul_pow]
  field_simp


theorem scaled (t : ℕ) (hp : 0 < t) (ht : Even t) (h36 : ¬36 ∣ t+4) (h36' : ¬36 ∣ t+2)
    (hu : Nat.Coprime 37 (t+4+1)) :
    ∃ (d : ℕ) (a b : ℤ) (G : ℤ[X]), Nat.Coprime 37 d ∧
      (a : ℚ) = d * bernoulli (t+4) ∧ G.eval 0 = 0 ∧
      ∀ x : ℕ, (d : ℤ) * S (t+4) (37*x) =
        (37*x : ℤ) * (a + b*(x : ℤ)^2 + 37^3 * G.eval (x : ℤ)) := by
  let k := t+4
  let D := L k
  let d := (k+1)*D
  obtain ⟨a₀,ha⟩ := integer (k:=k) (i:=k) (c:=1) le_rfl (fun h => (h36 h).elim)
  obtain ⟨b₀,hb⟩ := integer (k:=k) (i:=t+2) (c:=1) (by unfold k; omega)
    (fun h => (h36' h).elim)
  have hlow : ∀ i : ℕ, ∃ z : ℤ, i ≤ t → (z : ℚ) = (D:ℚ) * 37 * bernoulli i := by
    intro i
    by_cases hi : i ≤ t
    · obtain ⟨z,hz⟩ := integer (k:=k) (i:=i) (c:=37) (by unfold k; omega) (fun _ => dvd_refl _)
      exact ⟨z, fun _ => by simpa only [D,Nat.cast_ofNat] using hz⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose z hz using hlow
  let a : ℤ := a₀*(k+1 : ℕ)
  let b : ℤ := b₀*((k+1).choose (t+2))*37^2
  let G : ℤ[X] := ∑ i ∈ range (t+1),
    C (z i * ((k+1).choose i : ℤ) * 37^(t-i)) * X^(k-i)
  have e₁ : bernoulli (t+1) = 0 := bernoulli_eq_zero_of_odd (by
    obtain ⟨j,hj⟩ := ht; exact ⟨j, by omega⟩) (by omega)
  have e₃ : bernoulli (t+3) = 0 := bernoulli_eq_zero_of_odd (by
    obtain ⟨j,hj⟩ := ht; exact ⟨j+1, by omega⟩) (by omega)
  refine ⟨d,a,b,G,hu.mul_right (unit k), ?_, ?_, ?_⟩
  · unfold a d
    push_cast
    rw [ha]
    change _ = ((k:ℚ)+1)*L k*bernoulli k
    ring
  · unfold G
    rw [eval_finsetSum]
    apply sum_eq_zero
    intro i hi
    have hne : k-i ≠ 0 := by have := mem_range.mp hi; unfold k; omega
    simp [zero_pow hne]
  · intro x
    have H : (∑ i ∈ range (t+1),
        ((L k : ℚ) * bernoulli i * (k+1).choose i * 37^(k-i)) * (x:ℚ)^(k-i)) =
        37^3 * ((G.eval (x:ℤ) : ℤ) : ℚ) := by
      unfold G
      rw [eval_finsetSum, Int.cast_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      have ii : i ≤ t := by have := mem_range.mp hi; omega
      rw [eval_mul, eval_C, eval_pow, eval_X]
      push_cast
      rw [hz i ii, show k-i=t-i+4 by unfold k; omega, pow_add]
      unfold D
      ring
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_ofNat]
    change (d:ℚ) * (S k (37*x) : ℚ) = _
    rw [show d = (k+1)*L k from rfl, faul k x]
    rw [show range (k+1) = range (t+1+1+1+1+1) from rfl,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, H]
    rw [e₁,e₃,show t+1+1+1+1 = k from rfl,Nat.choose_succ_self_right,
      Nat.sub_self,show k-(t+1+1) = 2 by unfold k; omega]
    unfold a b
    push_cast
    rw [ha,hb]
    ring

end KellnerScale


end LeanProofs.OCP.KellnerGcd
