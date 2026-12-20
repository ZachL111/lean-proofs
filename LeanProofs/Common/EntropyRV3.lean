import LeanProofs.Common.EntropyRV2
import Mathlib.Algebra.BigOperators.Fin

/-!
# Entropy of random variables: support congruence, symmetries, chain rule

Continuation of `EntropyRV.lean` and `EntropyRV2.lean`.

* `ent_le_of_det_supp`, `ent_congr_supp`: the determination lemmas, needing determination only between points of
  positive probability.
* `pr_comp_equiv`, `ent_comp_equiv`, `expect_comp_equiv`: a bijection `e` of `Ω` with `P ∘ e = P` preserves the
  law, the entropy and the expectation of every random variable.
* `cent_chain`: the chain rule `H(X | C) = ∑_a H(X_a | C, X_{<a})` for `X : Ω → (Fin n → β)`.
* `cent_le_add_ent_fun`: `H(X | Y) ≤ H(X | Y, f X) + H(f X)`; `cent_le_cent_fun`: `H(X | Y) ≤ H(X | f Y)`;
  `ent_le_cross`: `H(X) ≤ E[-log q(X)]` for every law `q` (Gibbs).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Entropy

section RV3

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
variable {β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

lemma pr_congr_supp (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ)
    (h : ∀ ω₁ ω₂, 0 < P ω₁ → 0 < P ω₂ → X ω₁ = X ω₂ → Y ω₁ = Y ω₂) {ω : Ω} (hω : 0 < P ω) :
    pr P X (X ω) ≤ pr P Y (Y ω) := by
  unfold pr
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun ω' _ => ?_
  rcases (hP.1 ω').lt_or_eq with h' | h'
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h ω' ω h' hω h1) h2
    · exact hP.1 ω'
    · exact le_rfl
  · rw [← h']; simp

/-- A variable determined by `X` on the support has at most the entropy of `X`. -/
theorem ent_le_of_det_supp (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ)
    (h : ∀ ω₁ ω₂, 0 < P ω₁ → 0 < P ω₂ → X ω₁ = X ω₂ → Y ω₁ = Y ω₂) : ent P Y ≤ ent P X := by
  refine sum_le_sum fun ω _ => ?_
  rcases (hP.1 ω).lt_or_eq with hω | hω
  · refine mul_le_mul_of_nonneg_left ?_ (hP.1 ω)
    rw [neg_le_neg_iff]
    exact Real.log_le_log (pr_pos hP X hω) (pr_congr_supp hP X Y h hω)
  · rw [← hω]; simp

/-- Variables that determine each other on the support have the same entropy. -/
theorem ent_congr_supp (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ)
    (h : ∀ ω₁ ω₂, 0 < P ω₁ → 0 < P ω₂ → (X ω₁ = X ω₂ ↔ Y ω₁ = Y ω₂)) : ent P X = ent P Y :=
  le_antisymm (ent_le_of_det_supp hP Y X fun a b ha hb hab => (h a b ha hb).2 hab)
    (ent_le_of_det_supp hP X Y fun a b ha hb hab => (h a b ha hb).1 hab)

/-- A measure-preserving bijection preserves laws. -/
lemma pr_comp_equiv (e : Ω ≃ Ω) (he : ∀ ω, P (e ω) = P ω) (X : Ω → β) (b : β) :
    pr P (fun ω => X (e ω)) b = pr P X b := by
  unfold pr
  rw [sum_filter, sum_filter]
  rw [← Equiv.sum_comp e (fun ω => if X ω = b then P ω else 0)]
  exact sum_congr rfl fun ω _ => by rw [he]

/-- A measure-preserving bijection preserves entropies. -/
lemma ent_comp_equiv (e : Ω ≃ Ω) (he : ∀ ω, P (e ω) = P ω) (X : Ω → β) :
    ent P (fun ω => X (e ω)) = ent P X := by
  unfold ent
  simp_rw [pr_comp_equiv e he X]
  rw [← Equiv.sum_comp e (fun ω => P ω * -Real.log (pr P X (X ω)))]
  exact sum_congr rfl fun ω _ => by rw [he]

/-- A measure-preserving bijection preserves expectations. -/
lemma expect_comp_equiv (e : Ω ≃ Ω) (he : ∀ ω, P (e ω) = P ω) (f : Ω → ℝ) :
    expect P (fun ω => f (e ω)) = expect P f := by
  unfold expect
  rw [← Equiv.sum_comp e (fun ω => P ω * f ω)]
  exact sum_congr rfl fun ω _ => by rw [he]

/-- The first `k` coordinates of a tuple-valued variable. -/
def preRV {n : ℕ} (X : Ω → Fin n → β) (k : ℕ) (ω : Ω) : {b : Fin n // b.val < k} → β := fun b => X ω b.1

lemma ent_pre_succ (hP : IsLaw P) {n : ℕ} (X : Ω → Fin n → β) (C : Ω → γ) (a : Fin n) :
    ent P (fun ω => (preRV X (a.val + 1) ω, C ω)) =
      ent P (fun ω => (X ω a, (C ω, preRV X a.val ω))) := by
  refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨congrFun h1 ⟨a, Nat.lt_succ_self _⟩, h2, funext fun b => ?_⟩
    exact congrFun h1 ⟨b.1, Nat.lt_succ_of_lt b.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨funext fun b => ?_, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 b.2 with hb | hb
    · exact congrFun h3 ⟨b.1, hb⟩
    · have : b.1 = a := Fin.ext hb
      simp only [preRV, this, h1]

/-- The chain rule `H(X | C) = ∑_a H(X_a | C, X_{<a})`. -/
theorem cent_chain (hP : IsLaw P) {n : ℕ} (X : Ω → Fin n → β) (C : Ω → γ) :
    cent P X C = ∑ a : Fin n, cent P (fun ω => X ω a) (fun ω => (C ω, preRV X a.val ω)) := by
  set f : ℕ → ℝ := fun k => ent P (fun ω => (preRV X k ω, C ω)) with hf
  have hterm : ∀ a : Fin n, cent P (fun ω => X ω a) (fun ω => (C ω, preRV X a.val ω)) =
      f (a.val + 1) - f a.val := by
    intro a
    unfold cent
    rw [hf]; simp only
    rw [ent_pre_succ hP X C a]
    have : ent P (fun ω => (C ω, preRV X a.val ω)) = ent P (fun ω => (preRV X a.val ω, C ω)) :=
      ent_congr hP _ _ fun ω₁ ω₂ => by simp only [Prod.mk.injEq]; exact and_comm
    rw [this]
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) n, sum_range_sub]
  have hn : f n = ent P (fun ω => (X ω, C ω)) := by
    refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext fun b => congrFun h1 ⟨b, b.2⟩, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨funext fun b => by simp only [preRV, h1], h2⟩
  have h0 : f 0 = ent P C := by
    refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2; exact ⟨funext fun b => absurd b.2 (Nat.not_lt_zero _), h2⟩
  rw [hn, h0]; rfl

/-- `H(X | Y) ≤ H(X | Y, f X) + H(f X)`. -/
theorem cent_le_add_ent_fun (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) (f : β → δ) :
    cent P X Y ≤ cent P X (fun ω => (Y ω, f (X ω))) + ent P (fun ω => f (X ω)) := by
  unfold cent
  have e1 : ent P (fun ω => (X ω, Y ω)) = ent P (fun ω => (X ω, (Y ω, f (X ω)))) :=
    ent_congr hP _ _ fun ω₁ ω₂ => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by rw [h1]⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  have e2 := ent_pair_le hP Y (fun ω => f (X ω))
  linarith

/-- Conditioning on a function of `Y` gives at least `H(X | Y)`. -/
theorem cent_le_cent_fun (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) (f : γ → δ) :
    cent P X Y ≤ cent P X (fun ω => f (Y ω)) := by
  have h := cent_le_cent hP X (fun ω => f (Y ω)) Y
  have e1 : cent P X (fun ω => (f (Y ω), Y ω)) = cent P X Y := by
    unfold cent
    have a1 : ent P (fun ω => (X ω, (f (Y ω), Y ω))) = ent P (fun ω => (X ω, Y ω)) :=
      ent_congr hP _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [h3], h3⟩
    have a2 : ent P (fun ω => (f (Y ω), Y ω)) = ent P Y :=
      ent_congr hP _ _ fun ω₁ ω₂ => by
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨-, h3⟩; exact h3
        · intro h3; exact ⟨by rw [h3], h3⟩
    rw [a1, a2]
  linarith

/-- Gibbs: `H(X) ≤ E[-log q(X)]` for every law `q` that is positive on the values taken. -/
theorem ent_le_cross [Fintype β] (hP : IsLaw P) (X : Ω → β) (q : β → ℝ) (hq : IsLaw q)
    (hpos : ∀ ω, 0 < P ω → 0 < q (X ω)) :
    ent P X ≤ ∑ ω, P ω * -Real.log (q (X ω)) :=
  ent_le_of_gibbs' hP X q hq.1 hpos univ (fun ω => mem_univ _) (le_of_eq hq.2)

end RV3

end LeanProofs.Entropy
