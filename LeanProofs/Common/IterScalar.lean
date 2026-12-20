import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Runs of a transition relation and geometric potentials

Shared by the scalar models of the iterations in `repeated-smoothing` (Lemma 4, Proposition 6) and
`replica-permutation` (Lemma 2.4, Theorem 2.6). A run of length `n` is a chain of `n` transitions. The one
tool is `Run.geometric`: an invariant together with a quantity that shrinks by a fixed factor at every
transition and is bounded below at the source of every transition bounds the length of every run.
-/

namespace LeanProofs.IterScalar

/-- `Run R n s s'`: `s'` is reached from `s` by exactly `n` transitions of `R`. -/
inductive Run {α : Type} (R : α → α → Prop) : ℕ → α → α → Prop
  | refl (s : α) : Run R 0 s s
  | tail {n : ℕ} {s s' s'' : α} : Run R n s s' → R s' s'' → Run R (n + 1) s s''

variable {α : Type} {R : α → α → Prop}

/-- An invariant is kept along a run. -/
theorem Run.invariant {I : α → Prop} (hstep : ∀ s s', I s → R s s' → I s') {n : ℕ} {s₀ s : α}
    (hrun : Run R n s₀ s) (h₀ : I s₀) : I s := by
  induction hrun with
  | refl => exact h₀
  | tail _ hR ih => exact hstep _ _ (ih h₀) hR

/-- Geometric decrease along a run: if every transition from a state satisfying `I` keeps `I`, multiplies
`Ψ` by at most `q ≥ 0`, and has `Ψmin ≤ Ψ` at its source, then after `n` transitions `Ψ ≤ q^n Ψ₀`, and
if `n ≥ 1` then `Ψmin ≤ q^(n-1) Ψ₀`. -/
theorem Run.geometric {I : α → Prop} {Ψ : α → ℝ} {q Ψmin : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ s s', I s → R s s' → I s' ∧ Ψ s' ≤ q * Ψ s ∧ Ψmin ≤ Ψ s) {n : ℕ} {s₀ s : α}
    (hrun : Run R n s₀ s) (h₀ : I s₀) :
    I s ∧ Ψ s ≤ q ^ n * Ψ s₀ ∧ (1 ≤ n → Ψmin ≤ q ^ (n - 1) * Ψ s₀) := by
  induction hrun with
  | refl => exact ⟨h₀, by simp, by intro h; omega⟩
  | @tail n s s' s'' _ hR ih =>
    obtain ⟨hI, hΨ, _⟩ := ih h₀
    obtain ⟨hI', hΨ', hmin⟩ := hstep _ _ hI hR
    refine ⟨hI', ?_, ?_⟩
    · calc Ψ s'' ≤ q * Ψ s' := hΨ'
        _ ≤ q * (q ^ n * Ψ s) := mul_le_mul_of_nonneg_left hΨ hq
        _ = q ^ (n + 1) * Ψ s := by ring
    · intro _
      simpa using hmin.trans hΨ

/-- A counter that grows by at most one per transition grows by at most `n` along a run. -/
theorem Run.nat_le {I : α → Prop} {f : α → ℕ}
    (hstep : ∀ s s', I s → R s s' → I s' ∧ f s' ≤ f s + 1) {n : ℕ} {s₀ s : α}
    (hrun : Run R n s₀ s) (h₀ : I s₀) : I s ∧ f s ≤ f s₀ + n := by
  induction hrun with
  | refl => exact ⟨h₀, by simp⟩
  | tail _ hR ih =>
    obtain ⟨hI, hf⟩ := ih h₀
    obtain ⟨hI', hf'⟩ := hstep _ _ hI hR
    exact ⟨hI', by omega⟩

/-- A counter that grows by at most `c` per transition grows by at most `n c` along a run. -/
theorem Run.nat_le_mul {I : α → Prop} {f : α → ℕ} {c : ℕ}
    (hstep : ∀ s s', I s → R s s' → I s' ∧ f s' ≤ f s + c) {n : ℕ} {s₀ s : α}
    (hrun : Run R n s₀ s) (h₀ : I s₀) : I s ∧ f s ≤ f s₀ + n * c := by
  induction hrun with
  | refl => exact ⟨h₀, by simp⟩
  | tail _ hR ih =>
    obtain ⟨hI, hf⟩ := ih h₀
    obtain ⟨hI', hf'⟩ := hstep _ _ hI hR
    refine ⟨hI', ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A potential that is nonnegative on the invariant and drops by at least `δ` at every transition bounds the
length of every run: `n δ ≤ φ(s₀)`. -/
theorem Run.linear {I : α → Prop} {φ : α → ℝ} {δ : ℝ}
    (hstep : ∀ s s', I s → R s s' → I s' ∧ φ s' + δ ≤ φ s) (hnn : ∀ s, I s → 0 ≤ φ s) {n : ℕ} {s₀ s : α}
    (hrun : Run R n s₀ s) (h₀ : I s₀) : I s ∧ (n : ℝ) * δ + φ s ≤ φ s₀ := by
  induction hrun with
  | refl => exact ⟨h₀, by simp⟩
  | tail _ hR ih =>
    obtain ⟨hI, hφ⟩ := ih h₀
    obtain ⟨hI', hφ'⟩ := hstep _ _ hI hR
    refine ⟨hI', ?_⟩
    push_cast
    linarith

/-- A run of length zero does not move. -/
theorem Run.zero_eq {s₀ s : α} (hrun : Run R 0 s₀ s) : s = s₀ := by
  cases hrun; rfl

/-- From `Ψmin ≤ q^(n-1) Ψ₀` with `0 < q < 1` and `0 < Ψmin`: the number of transitions is at most
`1 + log(Ψ₀/Ψmin)/(-log q)`. -/
theorem steps_le_of_geometric {q Ψmin Ψ₀ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hmin : 0 < Ψmin) {n : ℕ}
    (hn : 1 ≤ n) (h : Ψmin ≤ q ^ (n - 1) * Ψ₀) :
    (n : ℝ) ≤ 1 + Real.log (Ψ₀ / Ψmin) / (-Real.log q) := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hΨ₀ : 0 < Ψ₀ := by
    by_contra hneg; push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0.le (n - 1)) hneg
    linarith
  have h1 : Real.log Ψmin ≤ Real.log (q ^ (n - 1) * Ψ₀) := Real.log_le_log hmin h
  rw [Real.log_mul (pow_pos hq0 _).ne' hΨ₀.ne', Real.log_pow] at h1
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]; simp
  rw [hcast] at h1
  have h2 : (n : ℝ) - 1 ≤ Real.log (Ψ₀ / Ψmin) / (-Real.log q) := by
    rw [Real.log_div hΨ₀.ne' hmin.ne', le_div_iff₀ (by linarith)]
    linarith
  linarith

end LeanProofs.IterScalar
