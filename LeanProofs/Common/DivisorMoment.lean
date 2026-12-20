import LeanProofs.Common.DivisorMomentSum
import LeanProofs.Common.DivisorMomentGroup
import LeanProofs.Common.DivisorMomentRoots
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Divisor moments of `m u² d + 1` and `u + d` on boxes

Shared by erdos-straus-profile and erdos-straus-packets (Lemma 4 of each). For fixed `m` and `j ≥ 1` there are
`C` and `A` with `∑_{U' ≤ u < 2U', D' ≤ d < 2D'} τ(f(u, d))^j ≤ C U' D' (log 2N)^A` for `f = m u² d + 1` and
`f = u + d`, uniformly for natural numbers `1 ≤ U', D' ≤ N`, `N ≥ 2`. Route of the papers: a small divisor
controls `τ(f)` (`exists_small_divisor`), the box pairs with `a ∣ f` number at most `10 τ(a) U' D' / a`
(the longer coordinate lies in at most `2τ(a)` classes mod `a`), and `∑_{a ≤ W} τ(a)^K/a` is polylogarithmic.
-/

namespace LeanProofs.DivisorMoment

open Finset

/-- The box `[U', 2U') × [D', 2D')`. -/
def box (U' D' : ℕ) : Finset (ℕ × ℕ) := Ico U' (U' + U') ×ˢ Ico D' (D' + D')

/-- Generic bound: if every value is nonzero and at most `W^k`, and for each `1 ≤ a ≤ W` at most
`10 τ(a) U' D' / a` pairs have `a ∣ f`, then the `j`-th divisor moment is at most
`10 · 2^{2kj} U' D' (1 + log W)^{2^{2kj+1}}`. -/
theorem moment_of_count (f : ℕ → ℕ → ℕ) (U' D' W k j : ℕ) (hW : 1 ≤ W) (hk : 1 ≤ k)
    (hf0 : ∀ p ∈ box U' D', f p.1 p.2 ≠ 0) (hfW : ∀ p ∈ box U' D', f p.1 p.2 ≤ W ^ k)
    (hcount : ∀ a ∈ Icc 1 W,
      (a : ℝ) * (((box U' D').filter fun p => a ∣ f p.1 p.2).card : ℝ) ≤ 10 * a.divisors.card * U' * D') :
    ∑ p ∈ box U' D', ((f p.1 p.2).divisors.card : ℝ) ^ j ≤
      10 * 2 ^ (2 * k * j) * (U' * D') * (1 + Real.log W) ^ (2 ^ (2 * k * j + 1)) := by
  set g : ℕ → ℝ := fun a => (2 * (a.divisors.card : ℝ)) ^ (2 * k * j)
  have hg0 : ∀ a, 0 ≤ g a := fun a => by positivity
  -- pointwise: τ(f)^j ≤ ∑_{a ≤ W, a ∣ f} g a
  have hpt : ∀ p ∈ box U' D', ((f p.1 p.2).divisors.card : ℝ) ^ j ≤
      ∑ a ∈ (Icc 1 W).filter (· ∣ f p.1 p.2), g a := by
    intro p hp
    obtain ⟨a, ha, haW, hτ⟩ := exists_small_divisor W hW k hk (f p.1 p.2) (hf0 p hp) (hfW p hp)
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hf0 p hp ha
    have hmem : a ∈ (Icc 1 W).filter (· ∣ f p.1 p.2) := mem_filter.2 ⟨mem_Icc.2 ⟨by omega, haW⟩, ha⟩
    calc ((f p.1 p.2).divisors.card : ℝ) ^ j ≤ (((2 * a.divisors.card) ^ (2 * k) : ℕ) : ℝ) ^ j := by
          apply pow_le_pow_left₀ (by positivity); exact_mod_cast hτ
      _ = g a := by simp only [g]; push_cast; rw [← pow_mul]
      _ ≤ _ := single_le_sum (fun a _ => hg0 a) hmem
  -- swap the sums
  have hswap : ∑ p ∈ box U' D', ∑ a ∈ (Icc 1 W).filter (· ∣ f p.1 p.2), g a =
      ∑ a ∈ Icc 1 W, g a * (((box U' D').filter fun p => a ∣ f p.1 p.2).card : ℝ) := by
    rw [sum_comm' (t' := Icc 1 W) (s' := fun a => (box U' D').filter fun p => a ∣ f p.1 p.2)]
    · apply sum_congr rfl; intro a _; rw [sum_const, nsmul_eq_mul, mul_comm]
    · intro p a; simp only [mem_filter]; tauto
  set E := 2 * k * j
  have hsum := sum_tau_pow_div_le W (E + 1)
  calc ∑ p ∈ box U' D', ((f p.1 p.2).divisors.card : ℝ) ^ j
      ≤ ∑ p ∈ box U' D', ∑ a ∈ (Icc 1 W).filter (· ∣ f p.1 p.2), g a := sum_le_sum hpt
    _ = ∑ a ∈ Icc 1 W, g a * (((box U' D').filter fun p => a ∣ f p.1 p.2).card : ℝ) := hswap
    _ ≤ ∑ a ∈ Icc 1 W, g a * (10 * a.divisors.card * U' * D' / a) := by
        apply sum_le_sum; intro a ha
        have ha0 : (0 : ℝ) < a := by have := (mem_Icc.1 ha).1; exact_mod_cast this
        apply mul_le_mul_of_nonneg_left _ (hg0 a)
        rw [le_div_iff₀ ha0, mul_comm]; exact hcount a ha
    _ = 10 * 2 ^ E * (U' * D') * ∑ a ∈ Icc 1 W, ((a.divisors.card : ℝ) ^ (E + 1)) / a := by
        rw [mul_sum]; apply sum_congr rfl; intro a _
        simp only [g]; rw [mul_pow, pow_succ]; ring
    _ ≤ 10 * 2 ^ E * (U' * D') * (1 + Real.log W) ^ (2 ^ (E + 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- `x ≡ x % a`, so `a ∣ c x² + 1 ↔ a ∣ c (x % a)² + 1`. -/
lemma dvd_quad_mod (a c x : ℕ) : a ∣ c * x ^ 2 + 1 ↔ a ∣ c * (x % a) ^ 2 + 1 := by
  have e : c * x ^ 2 + 1 ≡ c * (x % a) ^ 2 + 1 [MOD a] :=
    (((Nat.mod_modEq x a).symm.pow 2).mul_left c).add_right 1
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩

lemma dvd_sum_mod (a c x : ℕ) : a ∣ x + c ↔ a ∣ x % a + c := by
  have e : x + c ≡ x % a + c [MOD a] := (Nat.mod_modEq x a).symm.add_right c
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩

/-- One coordinate fixed: at most `R (len/a + 2)` values of the other, and `a (len/a + 2) ≤ 5 len` when
`a ≤ max(len, 2)`, `len ≥ 1`. -/
lemma len_bound (a len : ℕ) (hlen : 1 ≤ len) (ha : a ≤ max len 2) : a * (len / a + 2) ≤ 5 * len := by
  have h1 : a * (len / a) ≤ len := Nat.mul_div_le len a
  have h2 : a ≤ 2 * len := by omega
  nlinarith

lemma card_filter_box_left (P : ℕ × ℕ → Prop) [DecidablePred P] (s t : Finset ℕ) :
    ((s ×ˢ t).filter P).card = ∑ x ∈ s, (t.filter fun y => P (x, y)).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl; intro x _; rw [card_eq_sum_ones, sum_filter]

lemma card_filter_box_right (P : ℕ × ℕ → Prop) [DecidablePred P] (s t : Finset ℕ) :
    ((s ×ˢ t).filter P).card = ∑ y ∈ t, (s.filter fun x => P (x, y)).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product_right]
  apply sum_congr rfl; intro y _; rw [card_eq_sum_ones, sum_filter]

/-- Fibre count for a linear congruence `a ∣ c x + 1` in an interval of length `len`. -/
lemma fibre_lin (a c lo len : ℕ) (ha : 0 < a) :
    ((Ico lo (lo + len)).filter fun x => a ∣ c * x + 1).card ≤ len / a + 2 := by
  have h := card_Ico_mod_le lo len a ha ((range a).filter fun d => a ∣ c * d + 1) (fun x => a ∣ c * x + 1)
    (fun x hx => by
      simp only [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ ha, ?_⟩
      have e : c * x + 1 ≡ c * (x % a) + 1 [MOD a] := ((Nat.mod_modEq x a).symm.mul_left _).add_right 1
      exact Nat.modEq_zero_iff_dvd.1 (e.symm.trans (Nat.modEq_zero_iff_dvd.2 hx)))
  have h1 := card_linRoots_le a c
  calc _ ≤ _ := h
    _ ≤ 1 * (len / a + 2) := Nat.mul_le_mul_right _ h1
    _ = len / a + 2 := one_mul _

/-- Fibre count for `a ∣ x + c`. -/
lemma fibre_sum (a c lo len : ℕ) (ha : 0 < a) :
    ((Ico lo (lo + len)).filter fun x => a ∣ x + c).card ≤ len / a + 2 := by
  have h := card_Ico_mod_le lo len a ha ((range a).filter fun d => a ∣ d + c) (fun x => a ∣ x + c)
    (fun x hx => by
      simp only [mem_filter, mem_range]
      exact ⟨Nat.mod_lt _ ha, (dvd_sum_mod a c x).1 hx⟩)
  have h1 := card_sumRoots_le a c
  calc _ ≤ _ := h
    _ ≤ 1 * (len / a + 2) := Nat.mul_le_mul_right _ h1
    _ = len / a + 2 := one_mul _

/-- Fibre count for `a ∣ c x² + 1`. -/
lemma fibre_quad (a c lo len : ℕ) (ha : 0 < a) :
    ((Ico lo (lo + len)).filter fun x => a ∣ c * x ^ 2 + 1).card ≤ 2 * a.divisors.card * (len / a + 2) := by
  have h := card_Ico_mod_le lo len a ha (quadRoots a c) (fun x => a ∣ c * x ^ 2 + 1)
    (fun x hx => by
      simp only [quadRoots, mem_filter, mem_range]
      exact ⟨Nat.mod_lt _ ha, (dvd_quad_mod a c x).1 hx⟩)
  exact h.trans (Nat.mul_le_mul_right _ (card_quadRoots_le ha c))

/-- The count for `f = m u² d + 1`. -/
lemma count_quad (m U' D' a : ℕ) (hU : 1 ≤ U') (hD : 1 ≤ D') (ha : 1 ≤ a) (haW : a ≤ max (max U' D') 2) :
    (a : ℝ) * (((box U' D').filter fun p => a ∣ m * p.1 ^ 2 * p.2 + 1).card : ℝ) ≤
      10 * a.divisors.card * U' * D' := by
  have hτ : 1 ≤ a.divisors.card := card_divisors_pos (by omega)
  suffices h : a * ((box U' D').filter fun p => a ∣ m * p.1 ^ 2 * p.2 + 1).card ≤
      10 * a.divisors.card * U' * D' by exact_mod_cast h
  rcases le_total U' D' with hUD | hUD
  · -- `d` is the longer coordinate: a linear congruence in `d`
    have hcard : ((box U' D').filter fun p => a ∣ m * p.1 ^ 2 * p.2 + 1).card ≤ U' * (D' / a + 2) := by
      rw [box, card_filter_box_left]
      calc ∑ u ∈ Ico U' (U' + U'), ((Ico D' (D' + D')).filter fun d => a ∣ m * u ^ 2 * d + 1).card
          ≤ ∑ _u ∈ Ico U' (U' + U'), (D' / a + 2) := sum_le_sum fun u _ => fibre_lin a (m * u ^ 2) D' D' (by omega)
        _ = U' * (D' / a + 2) := by simp
    have hlen := len_bound a D' hD (by omega)
    calc a * ((box U' D').filter fun p => a ∣ m * p.1 ^ 2 * p.2 + 1).card ≤ a * (U' * (D' / a + 2)) :=
          Nat.mul_le_mul_left _ hcard
      _ = U' * (a * (D' / a + 2)) := by ring
      _ ≤ U' * (5 * D') := Nat.mul_le_mul_left _ hlen
      _ ≤ 10 * a.divisors.card * U' * D' := by
          nlinarith [Nat.mul_le_mul_right (U' * D') hτ, Nat.zero_le (U' * D')]
  · -- `u` is the longer coordinate: a quadratic congruence in `u`
    have hcard : ((box U' D').filter fun p => a ∣ m * p.1 ^ 2 * p.2 + 1).card ≤
        D' * (2 * a.divisors.card * (U' / a + 2)) := by
      rw [box, card_filter_box_right]
      calc ∑ d ∈ Ico D' (D' + D'), ((Ico U' (U' + U')).filter fun u => a ∣ m * u ^ 2 * d + 1).card
          ≤ ∑ _d ∈ Ico D' (D' + D'), (2 * a.divisors.card * (U' / a + 2)) := by
            apply sum_le_sum; intro d _
            have := fibre_quad a (m * d) U' U' (by omega)
            simpa [show ∀ u, m * u ^ 2 * d = m * d * u ^ 2 from fun u => by ring] using this
        _ = D' * (2 * a.divisors.card * (U' / a + 2)) := by simp
    have hlen := len_bound a U' hU (by omega)
    calc a * ((box U' D').filter fun p => a ∣ m * p.1 ^ 2 * p.2 + 1).card
        ≤ a * (D' * (2 * a.divisors.card * (U' / a + 2))) := Nat.mul_le_mul_left _ hcard
      _ = 2 * a.divisors.card * D' * (a * (U' / a + 2)) := by ring
      _ ≤ 2 * a.divisors.card * D' * (5 * U') := Nat.mul_le_mul_left _ hlen
      _ = 10 * a.divisors.card * U' * D' := by ring

/-- The count for `f = u + d`. -/
lemma count_sum (U' D' a : ℕ) (hU : 1 ≤ U') (hD : 1 ≤ D') (ha : 1 ≤ a) (haW : a ≤ max (max U' D') 2) :
    (a : ℝ) * (((box U' D').filter fun p => a ∣ p.1 + p.2).card : ℝ) ≤ 10 * a.divisors.card * U' * D' := by
  have hτ : 1 ≤ a.divisors.card := card_divisors_pos (by omega)
  suffices h : a * ((box U' D').filter fun p => a ∣ p.1 + p.2).card ≤ 10 * a.divisors.card * U' * D' by
    exact_mod_cast h
  rcases le_total U' D' with hUD | hUD
  · have hcard : ((box U' D').filter fun p => a ∣ p.1 + p.2).card ≤ U' * (D' / a + 2) := by
      rw [box, card_filter_box_left]
      calc ∑ u ∈ Ico U' (U' + U'), ((Ico D' (D' + D')).filter fun d => a ∣ u + d).card
          ≤ ∑ _u ∈ Ico U' (U' + U'), (D' / a + 2) := by
            apply sum_le_sum; intro u _
            have := fibre_sum a u D' D' (by omega)
            simpa [add_comm] using this
        _ = U' * (D' / a + 2) := by simp
    have hlen := len_bound a D' hD (by omega)
    calc a * ((box U' D').filter fun p => a ∣ p.1 + p.2).card ≤ a * (U' * (D' / a + 2)) :=
          Nat.mul_le_mul_left _ hcard
      _ = U' * (a * (D' / a + 2)) := by ring
      _ ≤ U' * (5 * D') := Nat.mul_le_mul_left _ hlen
      _ ≤ 10 * a.divisors.card * U' * D' := by
          nlinarith [Nat.mul_le_mul_right (U' * D') hτ, Nat.zero_le (U' * D')]
  · have hcard : ((box U' D').filter fun p => a ∣ p.1 + p.2).card ≤ D' * (U' / a + 2) := by
      rw [box, card_filter_box_right]
      calc ∑ d ∈ Ico D' (D' + D'), ((Ico U' (U' + U')).filter fun u => a ∣ u + d).card
          ≤ ∑ _d ∈ Ico D' (D' + D'), (U' / a + 2) := sum_le_sum fun d _ => fibre_sum a d U' U' (by omega)
        _ = D' * (U' / a + 2) := by simp
    have hlen := len_bound a U' hU (by omega)
    calc a * ((box U' D').filter fun p => a ∣ p.1 + p.2).card ≤ a * (D' * (U' / a + 2)) :=
          Nat.mul_le_mul_left _ hcard
      _ = D' * (a * (U' / a + 2)) := by ring
      _ ≤ D' * (5 * U') := Nat.mul_le_mul_left _ hlen
      _ ≤ 10 * a.divisors.card * U' * D' := by
          nlinarith [Nat.mul_le_mul_right (U' * D') hτ, Nat.zero_le (U' * D')]

/-- `log`-factor bookkeeping: `1 + log W ≤ 2 log (2N)` for `1 ≤ W ≤ N`. -/
lemma one_add_log_le {W N : ℕ} (hW : 1 ≤ W) (hWN : W ≤ N) : 1 + Real.log W ≤ 2 * Real.log (2 * N) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hW.trans hWN
  have h1 : Real.log W ≤ Real.log N := Real.log_le_log (by exact_mod_cast hW) (by exact_mod_cast hWN)
  have h2 : Real.log (2 * N) = Real.log 2 + Real.log N := Real.log_mul (by norm_num) (by positivity)
  have h3 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h4 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  linarith

/-- The divisor moments on natural boxes. For fixed `m` and `j` there are `C ≥ 0` and `A` with
`∑_{box} τ(m u² d + 1)^j ≤ C U' D' (log 2N)^A` and `∑_{box} τ(u + d)^j ≤ C U' D' (log 2N)^A` for all
`1 ≤ U', D' ≤ N`, `N ≥ 2`. -/
theorem moment_box (m j : ℕ) : ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ N U' D' : ℕ, 2 ≤ N → 1 ≤ U' → 1 ≤ D' →
    U' ≤ N → D' ≤ N →
    (∑ p ∈ box U' D', ((m * p.1 ^ 2 * p.2 + 1).divisors.card : ℝ) ^ j ≤ C * (U' * D') * Real.log (2 * N) ^ A) ∧
    (∑ p ∈ box U' D', ((p.1 + p.2).divisors.card : ℝ) ^ j ≤ C * (U' * D') * Real.log (2 * N) ^ A) := by
  set k := 8 * m + 4
  set E := 2 * k * j
  refine ⟨10 * 2 ^ E * 2 ^ (2 ^ (E + 1)), 2 ^ (E + 1), by positivity, ?_⟩
  intro N U' D' hN hU hD hUN hDN
  set W := max (max U' D') 2
  have hW1 : 1 ≤ W := le_trans (by norm_num) (le_max_right _ _)
  have hW2 : 2 ≤ W := le_max_right _ _
  have hWN : W ≤ N := max_le (max_le hUN hDN) hN
  have hk : 1 ≤ k := by omega
  have hlog := one_add_log_le hW1 hWN
  have hlog0 : 0 ≤ 1 + Real.log W := by have := Real.log_nonneg (show (1 : ℝ) ≤ W by exact_mod_cast hW1); linarith
  have hpow : (1 + Real.log W) ^ (2 ^ (E + 1)) ≤ 2 ^ (2 ^ (E + 1)) * Real.log (2 * N) ^ (2 ^ (E + 1)) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hlog0 hlog _
  have hmemb : ∀ p ∈ box U' D', p.1 < 2 * W ∧ p.2 < 2 * W := by
    intro p hp
    simp only [box, mem_product, mem_Ico] at hp
    exact ⟨by omega, by omega⟩
  have hWk : ∀ x, x ≤ 8 * m * W ^ 3 + 1 → x ≤ W ^ k := by
    intro x hx
    have h1 : 8 * m + 2 ≤ 2 ^ (8 * m + 1) := by
      have := Nat.lt_two_pow_self (n := 8 * m + 1); omega
    have h2 : 2 ^ (8 * m + 1) ≤ W ^ (8 * m + 1) := Nat.pow_le_pow_left hW2 _
    have h3 : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc x ≤ 8 * m * W ^ 3 + 1 := hx
      _ ≤ W ^ 3 * (8 * m + 2) := by nlinarith
      _ ≤ W ^ 3 * W ^ (8 * m + 1) := Nat.mul_le_mul_left _ (h1.trans h2)
      _ = W ^ k := by rw [← pow_add]; show W ^ (3 + (8 * m + 1)) = W ^ (8 * m + 4); ring_nf
  have hfinal : ∀ S : ℝ, S ≤ 10 * 2 ^ E * (U' * D') * (1 + Real.log W) ^ (2 ^ (E + 1)) →
      S ≤ 10 * 2 ^ E * 2 ^ (2 ^ (E + 1)) * (U' * D') * Real.log (2 * N) ^ (2 ^ (E + 1)) := by
    intro S hS
    calc S ≤ 10 * 2 ^ E * (U' * D') * (1 + Real.log W) ^ (2 ^ (E + 1)) := hS
      _ ≤ 10 * 2 ^ E * (U' * D') * (2 ^ (2 ^ (E + 1)) * Real.log (2 * N) ^ (2 ^ (E + 1))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  constructor
  · apply hfinal
    apply moment_of_count (fun u d => m * u ^ 2 * d + 1) U' D' W k j hW1 hk
    · intro p _; simp
    · intro p hp
      apply hWk
      obtain ⟨h1, h2⟩ := hmemb p hp
      have : p.1 ^ 2 * p.2 ≤ (2 * W) ^ 2 * (2 * W) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1.le 2) h2.le
      calc m * p.1 ^ 2 * p.2 + 1 = m * (p.1 ^ 2 * p.2) + 1 := by ring
        _ ≤ m * ((2 * W) ^ 2 * (2 * W)) + 1 := by gcongr
        _ = 8 * m * W ^ 3 + 1 := by ring
    · intro a ha
      exact count_quad m U' D' a hU hD (mem_Icc.1 ha).1 (mem_Icc.1 ha).2
  · apply hfinal
    apply moment_of_count (fun u d => u + d) U' D' W k j hW1 hk
    · intro p hp
      simp only [box, mem_product, mem_Ico] at hp
      simp; omega
    · intro p hp
      obtain ⟨h1, h2⟩ := hmemb p hp
      have h3 : W ^ 3 ≤ W ^ k := Nat.pow_le_pow_right (by omega) (by show 3 ≤ 8 * m + 4; omega)
      have h4 : 4 * W ≤ W ^ 3 := by
        have h5 : 4 ≤ W * W := Nat.mul_le_mul hW2 hW2
        calc 4 * W ≤ (W * W) * W := Nat.mul_le_mul_right _ h5
          _ = W ^ 3 := by ring
      omega
    · intro a ha
      exact count_sum U' D' a hU hD (mem_Icc.1 ha).1 (mem_Icc.1 ha).2

end LeanProofs.DivisorMoment
