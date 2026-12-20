import LeanProofs.Common.OddWeird.Transfer

/-!
# Lemma 3 of `erdos470-i/arithmetic` (persistence of the inequalities (2))

`gapP_prime_mul`: for a prime `t` with `t L(A) ≥ A`, `G(tA) ≤ t G(A)` (the paper: the sums `t 𝒫(A)` have gap
`t G(A)` and span `t L(A) ≥ A`; every remaining proper divisor of `tA` is at most `A`).

`step_persist`: if `Step B m p` and `PersistHyp m p` hold, they hold at every odd multiple of `m`.
-/

namespace LeanProofs.OddWeird

open Finset

theorem gapP_prime_mul {t A : ℕ} (ht : t.Prime) (hA : 0 < A) (hle : A ≤ t * properSum A) :
    gapP (t * A) ≤ t * gapP A := by
  rw [gapP_le_iff]
  have h1 := gapAll_image_mul ht.pos (gapAll_ppSums A)
  have h2 := gapAll_union_small (disjoint_properDivisors_prime_mul (t := t) (A := A))
    (fun x hx => by
      rw [sum_image_mul ht.pos]
      exact (le_of_mem_filter_not_dvd ht hA hx).trans hle) h1
  unfold ppSums properSum
  rw [properDivisors_prime_mul ht hA]
  exact h2

theorem ordCompl_prime_of_ne {p t : ℕ} (hp : p.Prime) (ht : t.Prime) (htp : t ≠ p) : ordCompl[p] t = t := by
  have : t.factorization p = 0 := by
    rw [ht.factorization]; simp [Finsupp.single_apply, htp]
  rw [this, pow_zero, Nat.div_one]

/-- One step of Lemma 3: multiplication by a prime `t` (with `t ≥ 3`, and `t ≥ 5` when `p = 3`, unless
`t = p`). -/
theorem step_mul_prime {B m p t : ℕ} (hB : 1 ≤ B) (hm : 0 < m) (hp : p.Prime) (ht : t.Prime)
    (htp : t ≠ p → (if p = 3 then 5 else 3) ≤ t) (hstep : Step B m p) (hper : PersistHyp m p) :
    Step B (m * t) p ∧ PersistHyp (m * t) p := by
  have hT := mul_marginT_le hB hm ht.pos
  rw [mul_comm t m] at hT
  obtain ⟨h1, h2⟩ := hstep
  by_cases hte : t = p
  · subst hte
    have hfac : (m * t).factorization t = m.factorization t + 1 := by
      rw [Nat.factorization_mul hm.ne' ht.ne_zero, Finsupp.add_apply, ht.factorization_self]
    have hcompl : ordCompl[t] (m * t) = ordCompl[t] m := by
      rw [Nat.ordCompl_mul, show ordCompl[t] t = 1 by simpa using Nat.ordCompl_self_pow (k := 1) ht, mul_one]
    unfold Step PersistHyp at *
    rw [hcompl, hfac]
    refine ⟨⟨?_, h2⟩, hper⟩
    rw [pow_succ]
    push_cast at h1 ⊢
    have ht0 : (0 : ℤ) ≤ t := by positivity
    nlinarith
  · have hfac : (m * t).factorization p = m.factorization p := by
      rw [Nat.factorization_mul hm.ne' ht.ne_zero, Finsupp.add_apply, ht.factorization]
      simp [Finsupp.single_apply, hte]
    have hcompl : ordCompl[p] (m * t) = t * ordCompl[p] m := by
      rw [Nat.ordCompl_mul, ordCompl_prime_of_ne hp ht hte, mul_comm]
    have hct := htp hte
    set A := ordCompl[p] m with hAdef
    have hA0 : 0 < A := Nat.ordCompl_pos p hm.ne'
    have hcp : (if p = 3 then 5 else 3) ≤ 5 := by split_ifs <;> omega
    have hLA : A ≤ t * properSum A := by
      unfold PersistHyp at hper
      calc A ≤ (if p = 3 then 5 else 3) * properSum A := hper
        _ ≤ t * properSum A := Nat.mul_le_mul_right _ hct
    have hG := gapP_prime_mul ht hA0 hLA
    have hL := mul_properSum_le hA0 ht.pos
    unfold Step PersistHyp at *
    rw [hcompl, hfac]
    try rw [← hAdef] at hper
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : p ^ (m.factorization p + 1) * gapP (t * A) ≤ t * (p ^ (m.factorization p + 1) * gapP A) := by
        calc p ^ (m.factorization p + 1) * gapP (t * A)
            ≤ p ^ (m.factorization p + 1) * (t * gapP A) := Nat.mul_le_mul_left _ hG
          _ = t * (p ^ (m.factorization p + 1) * gapP A) := by ring
      have h' : ((p ^ (m.factorization p + 1) * gapP (t * A) : ℕ) : ℤ) ≤
          (t : ℤ) * ((p ^ (m.factorization p + 1) * gapP A : ℕ) : ℤ) := by exact_mod_cast this
      have ht0 : (0 : ℤ) ≤ t := by positivity
      calc ((p ^ (m.factorization p + 1) * gapP (t * A) : ℕ) : ℤ)
          ≤ (t : ℤ) * ((p ^ (m.factorization p + 1) * gapP A : ℕ) : ℤ) := h'
        _ ≤ t * marginT B m := mul_le_mul_of_nonneg_left h1 ht0
        _ ≤ marginT B (m * t) := hT
    · calc t * A ≤ t * (2 * p * properSum A) := Nat.mul_le_mul_left _ h2
        _ = 2 * p * (t * properSum A) := by ring
        _ ≤ 2 * p * properSum (t * A) := Nat.mul_le_mul_left _ hL
    · calc t * A ≤ t * ((if p = 3 then 5 else 3) * properSum A) := Nat.mul_le_mul_left _ hper
        _ = (if p = 3 then 5 else 3) * (t * properSum A) := by ring
        _ ≤ (if p = 3 then 5 else 3) * properSum (t * A) := Nat.mul_le_mul_left _ hL

/-- **Lemma 3 of `erdos470-i/arithmetic`**, strengthened form used for induction: `Step` and `PersistHyp`
pass from `m` to `m x` for every odd `x`. -/
theorem step_persist_mul {B p : ℕ} (hB : 1 ≤ B) (hp : p.Prime) :
    ∀ x m, 0 < m → Step B m p → PersistHyp m p → Odd x → Step B (m * x) p ∧ PersistHyp (m * x) p := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro m hm hstep hper hx
    by_cases hx1 : x = 1
    · subst hx1; simpa using ⟨hstep, hper⟩
    have hx0 : x ≠ 0 := by rintro rfl; exact absurd hx (by decide)
    have ht : x.minFac.Prime := Nat.minFac_prime hx1
    have htx : x.minFac ∣ x := Nat.minFac_dvd x
    have htodd : Odd x.minFac := Odd.of_dvd_nat hx htx
    have ht3 : 3 ≤ x.minFac := by
      have := ht.two_le
      rcases htodd with ⟨k, hk⟩; omega
    have htp : x.minFac ≠ p → (if p = 3 then 5 else 3) ≤ x.minFac := by
      intro hne
      split_ifs with hp3
      · subst hp3; rcases htodd with ⟨k, hk⟩; omega
      · exact ht3
    obtain ⟨h1, h2⟩ := step_mul_prime hB hm hp ht htp hstep hper
    obtain ⟨y, hy⟩ := htx
    have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hy; exact hx0 hy)
    have hylt : y < x := by
      have := ht.one_lt
      rw [hy]; nlinarith
    have hyodd : Odd y := Odd.of_dvd_nat hx (Dvd.intro_left _ hy.symm)
    have := ih y hylt (m * x.minFac) (Nat.mul_pos hm ht.pos) h1 h2 hyodd
    rw [hy, ← mul_assoc]; exact this

/-- **Lemma 3 of `erdos470-i/arithmetic`**: the inequalities (2) for `p` persist to every odd multiple of `m`
under the hypothesis `L(A)/A ≥ 1/3` (`p ≠ 3`) or `L(A)/A ≥ 1/5` (`p = 3`). -/
theorem step_persist {B m p : ℕ} (hB : 1 ≤ B) (hp : p.Prime) (hstep : Step B m p) (hper : PersistHyp m p)
    {m' : ℕ} (hodd : Odd m') (hdvd : m ∣ m') : Step B m' p ∧ PersistHyp m' p := by
  obtain ⟨x, rfl⟩ := hdvd
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hodd)
  exact step_persist_mul hB hp x m hm hstep hper (Odd.of_dvd_nat hodd (Dvd.intro_left m rfl))

end LeanProofs.OddWeird
