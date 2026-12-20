import LeanProofs.E142.PeriodicLifts.Statements
import LeanProofs.Common.LiftsCore

/-!
# Periodic sequences (toolkit for periodic-lifts, Lemma 4)

* differences of a `p`-periodic sequence are `p`-periodic and have mean zero over a period;
* `antiDiff p v`: for mean-zero `p`-periodic `v`, a mean-zero `p`-periodic `u` with `Δu = v`;
* `int_mul_of_int_diff`: for mean-zero `p`-periodic `v` with integral `Δv`, `p v_i` is integral.
-/

namespace LeanProofs.E142.PeriodicLifts

open LeanProofs Finset

/-- `v` is `p`-periodic. -/
def Periodic (p : ℕ) (v : ℕ → ℝ) : Prop := ∀ i, v (i + p) = v i

theorem Periodic.add_mul {p : ℕ} {v : ℕ → ℝ} (h : Periodic p v) (i t : ℕ) : v (i + p * t) = v i := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, ← add_assoc, h, ih]

theorem Periodic.mod {p : ℕ} {v : ℕ → ℝ} (h : Periodic p v) (i : ℕ) : v i = v (i % p) := by
  conv_lhs => rw [← Nat.mod_add_div i p]
  exact h.add_mul _ _

theorem Periodic.fwdDiff_iter {p : ℕ} {v : ℕ → ℝ} (h : Periodic p v) (n : ℕ) :
    Periodic p ((fwdDiff 1)^[n] v) := by
  intro i
  rw [fwdDiff_iter_apply_eq_sum, fwdDiff_iter_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show i + p + j = i + j + p by ring, h]

theorem Periodic.sum_shift {p : ℕ} {v : ℕ → ℝ} (h : Periodic p v) (i : ℕ) :
    ∑ l ∈ range p, v (i + l) = ∑ l ∈ range p, v l := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    have e1 := Finset.sum_range_succ (fun l => v (i + l)) p
    have e2 := Finset.sum_range_succ' (fun l => v (i + l)) p
    have e3 : ∑ l ∈ range p, v (i + 1 + l) = ∑ l ∈ range p, v (i + (l + 1)) :=
      Finset.sum_congr rfl fun l _ => by rw [add_assoc, add_comm 1 l]
    rw [e3]
    have : v (i + p) = v (i + 0) := by rw [h, add_zero]
    linarith

theorem Periodic.sum_fwdDiff {p : ℕ} {w : ℕ → ℝ} (h : Periodic p w) :
    ∑ l ∈ range p, fwdDiff 1 w l = 0 := by
  simp only [fwdDiff]
  rw [Finset.sum_range_sub (fun l => w l) p, show w p = w (0 + p) by rw [zero_add], h, sub_self]

/-- The mean-zero antidifference of a mean-zero `p`-periodic sequence. -/
noncomputable def antiDiff (p : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun i => (∑ l ∈ range i, v l) - (1 / (p : ℝ)) * ∑ m ∈ range p, ∑ l ∈ range m, v l

theorem antiDiff_fwdDiff (p : ℕ) (v : ℕ → ℝ) : fwdDiff 1 (antiDiff p v) = v := by
  funext i
  simp only [fwdDiff, antiDiff, Finset.sum_range_succ]
  ring

theorem antiDiff_periodic {p : ℕ} {v : ℕ → ℝ} (h : Periodic p v) (h0 : ∑ l ∈ range p, v l = 0) :
    Periodic p (antiDiff p v) := by
  intro i
  simp only [antiDiff]
  rw [Finset.sum_range_add, h.sum_shift, h0, add_zero]

theorem antiDiff_mean {p : ℕ} (hp : 1 ≤ p) (v : ℕ → ℝ) : ∑ i ∈ range p, antiDiff p v i = 0 := by
  simp only [antiDiff]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  field_simp
  ring

/-- Iterated antidifference: a mean-zero `p`-periodic `u` with `Δ^s u = v` (`s ≥ 1`). -/
theorem exists_iter_antiDiff {p : ℕ} (hp : 1 ≤ p) {v : ℕ → ℝ} (h : Periodic p v)
    (h0 : ∑ l ∈ range p, v l = 0) (s : ℕ) :
    Periodic p ((antiDiff p)^[s] v) ∧ ∑ l ∈ range p, (antiDiff p)^[s] v l = 0 ∧
      (fwdDiff 1)^[s] ((antiDiff p)^[s] v) = v := by
  induction s with
  | zero => exact ⟨h, h0, rfl⟩
  | succ s ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact antiDiff_periodic h1 h2
    · rw [Function.iterate_succ_apply']; exact antiDiff_mean hp _
    · rw [Function.iterate_succ_apply' (antiDiff p), Function.iterate_succ_apply (fwdDiff 1),
        antiDiff_fwdDiff, h3]

/-- `v_i - v_0` is a sum of differences. -/
theorem sub_zero_eq_sum (v : ℕ → ℝ) (i : ℕ) : v i - v 0 = ∑ l ∈ range i, fwdDiff 1 v l := by
  simp only [fwdDiff]; rw [Finset.sum_range_sub (fun l => v l) i]

/-- For a mean-zero `p`-periodic `v` with integral differences, `p v_i` is an integer. -/
theorem int_mul_of_int_diff {p : ℕ} {v : ℕ → ℝ} (h : Periodic p v) (h0 : ∑ l ∈ range p, v l = 0)
    (hd : ∀ i, ∃ z : ℤ, fwdDiff 1 v i = z) (i : ℕ) : ∃ z : ℤ, (p : ℝ) * v i = z := by
  have hint : ∀ m, ∃ z : ℤ, v m - v 0 = z := by
    intro m
    rw [sub_zero_eq_sum]
    choose f hf using hd
    exact ⟨∑ l ∈ range m, f l, by push_cast; exact Finset.sum_congr rfl fun l _ => hf l⟩
  choose g hg using hint
  refine ⟨p * g i - ∑ j ∈ range p, g j, ?_⟩
  have : (p : ℝ) * v i = ∑ j ∈ range p, ((v i - v 0) - (v j - v 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_sub_distrib, h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [this]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [hg]

end LeanProofs.E142.PeriodicLifts
