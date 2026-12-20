import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# A small divisor controls the divisor function

Shared by erdos-straus-profile and erdos-straus-packets (Lemma 4 of each), replacing the paper's greedy grouping
of prime factors: if `1 ≤ n ≤ W^k` (`W, k ≥ 1`), some divisor `a ≤ W` of `n` has `τ(n) ≤ (2τ(a))^{2k}`.
-/

namespace LeanProofs.DivisorMoment

open Finset

/-- `τ(ab) ≤ τ(a) τ(b)`. -/
lemma card_divisors_mul_le (a b : ℕ) : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact card_mul_le

lemma card_divisors_pos {n : ℕ} (hn : n ≠ 0) : 0 < n.divisors.card :=
  card_pos.2 ⟨1, Nat.one_mem_divisors.2 hn⟩

/-- The largest divisor of `n` that is at most `W`. -/
def maxDivLe (n W : ℕ) : ℕ := (n.divisors.filter (· ≤ W)).sup id

lemma maxDivLe_spec {n W : ℕ} (hn : n ≠ 0) (hW : 1 ≤ W) :
    maxDivLe n W ∣ n ∧ maxDivLe n W ≤ W ∧ ∀ d, d ∣ n → d ≤ W → d ≤ maxDivLe n W := by
  have hne : (n.divisors.filter (· ≤ W)).Nonempty := ⟨1, mem_filter.2 ⟨Nat.one_mem_divisors.2 hn, hW⟩⟩
  obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_sup _ hne id
  have hval : maxDivLe n W = m := by unfold maxDivLe; rw [hmeq]; rfl
  rw [hval]
  obtain ⟨hd, hle⟩ := mem_filter.1 hm
  refine ⟨Nat.dvd_of_mem_divisors hd, hle, fun d hdn hdW => ?_⟩
  rw [← hval]
  exact le_sup (f := id) (mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdn, hn⟩, hdW⟩)

private lemma le_pow_of (x m : ℕ) (hm : 1 ≤ m) : x ≤ (2 * x) ^ m := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  calc x ≤ 2 * x := by omega
    _ = (2 * x) ^ 1 := (pow_one _).symm
    _ ≤ (2 * x) ^ m := Nat.pow_le_pow_right (by omega) hm

/-- Some divisor `a ≤ W` of `n` has `τ(n) ≤ (2τ(a))^{2k}`, when `1 ≤ n ≤ W^k`. -/
theorem exists_small_divisor (W : ℕ) (hW : 1 ≤ W) :
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, n ≠ 0 → n ≤ W ^ k →
      ∃ a, a ∣ n ∧ a ≤ W ∧ n.divisors.card ≤ (2 * a.divisors.card) ^ (2 * k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro n _ hnW
    exact ⟨n, dvd_rfl, by simpa using hnW, le_pow_of _ _ (by norm_num)⟩
  | succ k hk ih =>
    intro n hn hnW
    by_cases hsmall : n ≤ W
    · exact ⟨n, dvd_rfl, hsmall, le_pow_of _ _ (by omega)⟩
    push Not at hsmall
    -- the quotient by a factor larger than `W` is at most `W^k`
    have hquot : ∀ c f : ℕ, c * f = n → W < f → c ≤ W ^ k := by
      intro c f hcf hf
      have h1 : c * (W + 1) ≤ W ^ (k + 1) := by
        calc c * (W + 1) ≤ c * f := Nat.mul_le_mul_left _ hf
          _ = n := hcf
          _ ≤ W ^ (k + 1) := hnW
      have h2 : c * W ≤ W ^ k * W := by rw [← pow_succ]; nlinarith
      exact Nat.le_of_mul_le_mul_right h2 (by omega)
    by_cases hbig : ∃ q, q.Prime ∧ q ∣ n ∧ W < q
    · obtain ⟨q, hq, hqn, hqW⟩ := hbig
      obtain ⟨c, hc⟩ := hqn
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hn hc
      obtain ⟨a, ha, haW, hτ⟩ := ih c hc0 (hquot c q (by rw [hc, mul_comm]) hqW)
      refine ⟨a, dvd_trans ha ⟨q, by rw [hc, mul_comm]⟩, haW, ?_⟩
      have hqτ : q.divisors.card = 2 := by rw [Nat.Prime.divisors hq, Finset.card_pair hq.one_lt.ne]
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hc0 ha
      have hτa := card_divisors_pos ha0
      calc n.divisors.card ≤ q.divisors.card * c.divisors.card := by rw [hc]; exact card_divisors_mul_le _ _
        _ ≤ 2 * (2 * a.divisors.card) ^ (2 * k) := by rw [hqτ]; exact Nat.mul_le_mul_left _ hτ
        _ ≤ (2 * a.divisors.card) ^ 2 * (2 * a.divisors.card) ^ (2 * k) := by
            apply Nat.mul_le_mul_right; nlinarith
        _ = (2 * a.divisors.card) ^ (2 * (k + 1)) := by rw [← pow_add]; ring_nf
    · push Not at hbig
      obtain ⟨ha1, ha2, ha3⟩ := maxDivLe_spec hn hW
      set a := maxDivLe n W
      obtain ⟨b, hb⟩ := ha1
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hn hb
      have hb1 : b ≠ 1 := by rintro rfl; rw [mul_one] at hb; omega
      have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hb; exact hn hb
      set q := b.minFac
      have hqp : q.Prime := Nat.minFac_prime hb1
      have hqb : q ∣ b := Nat.minFac_dvd b
      have hqW : q ≤ W := hbig q hqp (dvd_trans hqb ⟨a, by rw [hb, mul_comm]⟩)
      -- `a q > W`
      have haq : W < a * q := by
        by_contra hc; push Not at hc
        have := ha3 (a * q) (by rw [hb]; exact Nat.mul_dvd_mul_left a hqb) hc
        have := hqp.two_le
        nlinarith [Nat.pos_of_ne_zero ha0]
      obtain ⟨hb1', hb2', hb3'⟩ := maxDivLe_spec hb0 hW
      set a' := maxDivLe b W
      have hqa' : q ≤ a' := hb3' q hqb hqW
      obtain ⟨c, hc⟩ := hb1'
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hb0 hc
      have ha'0 : a' ≠ 0 := by intro h0; rw [h0, zero_mul] at hc; exact hb0 hc
      have hcn : c * (a * a') = n := by rw [hb, hc]; ring
      have hW' : W < a * a' := lt_of_lt_of_le haq (Nat.mul_le_mul_left _ hqa')
      obtain ⟨a'', ha'', ha''W, hτ⟩ := ih c hc0 (hquot c (a * a') hcn hW')
      have ha''0 : a'' ≠ 0 := by rintro rfl; simp at ha''; exact hc0 ha''
      have hτn : n.divisors.card ≤ a.divisors.card * a'.divisors.card * c.divisors.card := by
        rw [← hcn, mul_comm c]
        calc ((a * a') * c).divisors.card ≤ (a * a').divisors.card * c.divisors.card :=
              card_divisors_mul_le _ _
          _ ≤ a.divisors.card * a'.divisors.card * c.divisors.card :=
              Nat.mul_le_mul_right _ (card_divisors_mul_le _ _)
      have hdvd_a : a ∣ n := ⟨b, hb⟩
      have hdvd_a' : a' ∣ n := ⟨a * c, by rw [hb, hc]; ring⟩
      have hdvd_a'' : a'' ∣ n := dvd_trans ha'' ⟨a * a', hcn.symm⟩
      -- pick the divisor with the largest `τ`
      have key : ∀ x, x ∣ n → x ≤ W → a.divisors.card ≤ x.divisors.card →
          a'.divisors.card ≤ x.divisors.card → a''.divisors.card ≤ x.divisors.card →
          ∃ a, a ∣ n ∧ a ≤ W ∧ n.divisors.card ≤ (2 * a.divisors.card) ^ (2 * (k + 1)) := by
        intro x hx hxW h1 h2 h3
        refine ⟨x, hx, hxW, ?_⟩
        set M := x.divisors.card
        calc n.divisors.card ≤ a.divisors.card * a'.divisors.card * c.divisors.card := hτn
          _ ≤ M * M * (2 * M) ^ (2 * k) := by
              apply Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
              exact le_trans hτ (Nat.pow_le_pow_left (by omega) _)
          _ ≤ (2 * M) ^ 2 * (2 * M) ^ (2 * k) := by apply Nat.mul_le_mul_right; nlinarith
          _ = (2 * M) ^ (2 * (k + 1)) := by rw [← pow_add]; ring_nf
      rcases le_total a.divisors.card a'.divisors.card with h | h <;>
        rcases le_total a'.divisors.card a''.divisors.card with h' | h' <;>
        rcases le_total a.divisors.card a''.divisors.card with h'' | h''
      all_goals first
        | exact key a'' hdvd_a'' ha''W (by omega) (by omega) le_rfl
        | exact key a' hdvd_a' hb2' (by omega) le_rfl (by omega)
        | exact key a hdvd_a ha2 le_rfl (by omega) (by omega)

end LeanProofs.DivisorMoment
