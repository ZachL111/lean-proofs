import LeanProofs.OCP.OddPerfectGroups.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Proof of Lemma 3 (spacing of solutions of `Φ(x) = D u²`), following the paper with the square roots
cleared: with `a = 2x+1`, `b = 2z+1`, `4D(bu - av)(bu + av) = 3(b² - a²)`, `bu - av` is even and positive, and
`D (bu + av)² > a² b²`; together these give `9 b² > 64 D a² ≥ 448 a²`, so `b > 7a`. -/

namespace LeanProofs.OCP.OddPerfectGroups

private lemma odd_of_phi_eq {x D u : ℤ} (h : x ^ 2 + x + 1 = D * u ^ 2) : Odd u := by
  have he : Even (x * (x + 1)) := Int.even_mul_succ_self x
  have ho : Odd (D * u ^ 2) := by
    rw [← h]; obtain ⟨k, hk⟩ := he; exact ⟨k, by nlinarith [hk]⟩
  exact (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp ho).2

/-- The inequality chain of the paper, over `ℤ`, from `bu - av ≥ 2`. -/
private lemma chain {a b u v D : ℤ} (hD : 7 ≤ D) (ha : 0 < a) (hab : a < b) (hu : 0 < u) (hv : 0 < v)
    (h1 : 4 * D * u ^ 2 = a ^ 2 + 3) (h2 : 4 * D * v ^ 2 = b ^ 2 + 3) (hge2 : 2 ≤ b * u - a * v) :
    7 * a < b := by
  have hb : 0 < b := by omega
  have key : 4 * D * ((b * u - a * v) * (b * u + a * v)) = 3 * (b ^ 2 - a ^ 2) := by
    linear_combination b ^ 2 * h1 - a ^ 2 * h2
  have hS : 0 < b * u + a * v := by positivity
  have hA : 8 * D * (b * u + a * v) ≤ 3 * (b ^ 2 - a ^ 2) := by
    rw [← key]
    have h0 : 0 ≤ 4 * D * (b * u + a * v) := by positivity
    have := mul_le_mul_of_nonneg_left hge2 h0
    linarith
  have hprod : (4 * D * u * v) ^ 2 = (a ^ 2 + 3) * (b ^ 2 + 3) := by
    rw [← h1, ← h2]; ring
  have huv : a * b < 4 * D * u * v := by
    have hsq : (a * b) ^ 2 < (4 * D * u * v) ^ 2 := by
      rw [hprod]; nlinarith [sq_nonneg a, sq_nonneg b]
    have h4 : 0 ≤ 4 * D * u * v := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 h4 hsq
  have hab0 : 0 < a * b := mul_pos ha hb
  have hamgm : 4 * (a * b) * (u * v) ≤ (b * u + a * v) ^ 2 := by
    nlinarith [sq_nonneg (b * u - a * v)]
  have hB : a ^ 2 * b ^ 2 < D * (b * u + a * v) ^ 2 := by
    have h3 : a * b * (a * b) < a * b * (4 * D * u * v) := mul_lt_mul_of_pos_left huv hab0
    have hD0 : 0 ≤ D := by omega
    have h5 := mul_le_mul_of_nonneg_left hamgm hD0
    nlinarith
  have hA2 : (8 * D * (b * u + a * v)) ^ 2 ≤ (3 * (b ^ 2 - a ^ 2)) ^ 2 := by
    have : 0 ≤ 8 * D * (b * u + a * v) := by positivity
    exact pow_le_pow_left₀ this hA 2
  have ha2 : 0 < a ^ 2 := by positivity
  have hab2 : a ^ 2 < b ^ 2 := by nlinarith
  have hlt : (3 * (b ^ 2 - a ^ 2)) ^ 2 < (3 * b ^ 2) ^ 2 := by
    have : 0 ≤ 3 * (b ^ 2 - a ^ 2) := by nlinarith
    exact pow_lt_pow_left₀ (by nlinarith) this two_ne_zero
  have hDpos : (0 : ℤ) < 64 * D := by omega
  have hC1 : 64 * D * (a ^ 2 * b ^ 2) < 64 * D * (D * (b * u + a * v) ^ 2) :=
    mul_lt_mul_of_pos_left hB hDpos
  have hC2 : 64 * D * (D * (b * u + a * v) ^ 2) = (8 * D * (b * u + a * v)) ^ 2 := by ring
  have hC : 64 * D * (a ^ 2 * b ^ 2) < 9 * (b ^ 2 * b ^ 2) := by
    have : (3 * b ^ 2) ^ 2 = 9 * (b ^ 2 * b ^ 2) := by ring
    linarith
  have hb2 : 0 < b ^ 2 := by positivity
  have h448 : 448 * (a ^ 2 * b ^ 2) ≤ 64 * D * (a ^ 2 * b ^ 2) := by
    have : 0 ≤ a ^ 2 * b ^ 2 := by positivity
    have h' : (448 : ℤ) ≤ 64 * D := by omega
    exact mul_le_mul_of_nonneg_right h' this
  have hfin : 448 * a ^ 2 < 9 * b ^ 2 := by
    have h6 : (448 * a ^ 2) * b ^ 2 < (9 * b ^ 2) * b ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_right h6 hb2.le
  by_contra hc
  push Not at hc
  have : b ^ 2 ≤ (7 * a) ^ 2 := pow_le_pow_left₀ hb.le hc 2
  nlinarith

theorem lemma_3 : Lemma_3 := by
  intro D x z u v hD _ hx hxz hu hv
  simp only [Phi] at hu hv
  have hu' : (x : ℤ) ^ 2 + x + 1 = D * u ^ 2 := by exact_mod_cast hu
  have hv' : (z : ℤ) ^ 2 + z + 1 = D * v ^ 2 := by exact_mod_cast hv
  have hD' : (7 : ℤ) ≤ D := by exact_mod_cast hD
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have hxz' : (x : ℤ) < z := by exact_mod_cast hxz
  have h1 : 4 * (D : ℤ) * u ^ 2 = (2 * x + 1) ^ 2 + 3 := by linear_combination (-4) * hu'
  have h2 : 4 * (D : ℤ) * v ^ 2 = (2 * z + 1) ^ 2 + 3 := by linear_combination (-4) * hv'
  have hu0 : (0 : ℤ) < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0; nlinarith
    · exact_mod_cast h0
  have hv0 : (0 : ℤ) < v := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0; nlinarith
    · exact_mod_cast h0
  have key : 4 * (D : ℤ) * (((2 * z + 1) * u - (2 * x + 1) * v) * ((2 * z + 1) * u + (2 * x + 1) * v)) =
      3 * ((2 * z + 1) ^ 2 - (2 * x + 1) ^ 2) := by
    linear_combination (2 * (z : ℤ) + 1) ^ 2 * h1 - (2 * (x : ℤ) + 1) ^ 2 * h2
  have hS : (0 : ℤ) < (2 * z + 1) * u + (2 * x + 1) * v := by positivity
  have hpos : (0 : ℤ) < (2 * z + 1) * u - (2 * x + 1) * v := by
    by_contra hc
    push Not at hc
    have h0 : (0 : ℤ) ≤ 4 * D := by positivity
    have : 4 * (D : ℤ) * (((2 * z + 1) * u - (2 * x + 1) * v) * ((2 * z + 1) * u + (2 * x + 1) * v)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h0 (mul_nonpos_of_nonpos_of_nonneg hc hS.le)
    nlinarith
  have heven : Even ((2 * (z : ℤ) + 1) * u - (2 * x + 1) * v) :=
    Odd.sub_odd (Odd.mul (⟨z, by ring⟩ : Odd (2 * (z : ℤ) + 1)) (odd_of_phi_eq hu'))
      (Odd.mul (⟨x, by ring⟩ : Odd (2 * (x : ℤ) + 1)) (odd_of_phi_eq hv'))
  have hge2 : (2 : ℤ) ≤ (2 * z + 1) * u - (2 * x + 1) * v := by
    obtain ⟨k, hk⟩ := heven
    rw [hk] at hpos ⊢; omega
  have h7 := chain hD' (by omega) (by omega) hu0 hv0 h1 h2 hge2
  have : (7 : ℤ) * x < z := by omega
  exact_mod_cast this

end LeanProofs.OCP.OddPerfectGroups
