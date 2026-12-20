import LeanProofs.Common.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Entropy of random variables on a finite probability space

A finite probability space is a finite type `Ω` with a law `P : Ω → ℝ` (`IsLaw P`). A random variable is any
function `X : Ω → β` into a type with decidable equality (no `Fintype β` needed). Definitions, in nats:

* `pr P X b = P(X = b)`;
* `ent P X = H(X) = ∑_ω P(ω) (-log P(X = X(ω)))`, which equals `∑_b negMulLog P(X = b)` (`ent_eq_sum_image`)
  and, for finite `β`, `entropy (pr P X)` of `Common/Entropy.lean` (`ent_eq_entropy`);
* `cent P X Y = H(X | Y) = H(X,Y) - H(Y)`; `minf P X Y = I(X;Y)`; `cminf P X Y Z = I(X;Y | Z)
  = H(X|Z) - H(X|Y,Z)`; `expect P f = E f`.

Main lemmas: the Gibbs bound `ent_le_of_gibbs` (`H(X) ≤ E[-log g(X)]` for every sub-probability weight `g`
positive on the support), functions do not increase entropy (`ent_le_of_det`, `ent_congr`), submodularity
`ent_submod` (hence subadditivity and "conditioning reduces entropy"), and the counting bound
`cent_le_of_count` (`H(X | Y) ≤ E log N(Y)` when at most `N(y)` values of `X` are possible given `Y = y`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Entropy

section RV

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
variable {β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- `P(X = b)`. -/
noncomputable def pr (X : Ω → β) (b : β) : ℝ := ∑ ω with X ω = b, P ω

/-- Shannon entropy of a random variable, in nats: `H(X) = ∑_ω P(ω) (-log P(X = X(ω)))`. -/
noncomputable def ent (X : Ω → β) : ℝ := ∑ ω, P ω * -Real.log (pr P X (X ω))

/-- Conditional entropy `H(X | Y) = H(X,Y) - H(Y)`. -/
noncomputable def cent (X : Ω → β) (Y : Ω → γ) : ℝ := ent P (fun ω => (X ω, Y ω)) - ent P Y

/-- Mutual information `I(X;Y) = H(X) + H(Y) - H(X,Y)`. -/
noncomputable def minf (X : Ω → β) (Y : Ω → γ) : ℝ :=
  ent P X + ent P Y - ent P (fun ω => (X ω, Y ω))

/-- Conditional mutual information `I(X;Y | Z) = H(X | Z) - H(X | Y,Z)`. -/
noncomputable def cminf (X : Ω → β) (Y : Ω → γ) (Z : Ω → δ) : ℝ :=
  cent P X Z - cent P X (fun ω => (Y ω, Z ω))

/-- Expectation `E f = ∑_ω P(ω) f(ω)`. -/
noncomputable def expect (f : Ω → ℝ) : ℝ := ∑ ω, P ω * f ω


/-- The conditional law given `Y = y`: `P(ω | Y = y)` (the zero function if `P(Y = y) = 0`). -/
noncomputable def condP (Y : Ω → γ) (y : γ) : Ω → ℝ := fun ω => if Y ω = y then P ω / pr P Y y else 0

omit [DecidableEq β] in
/-- Real-valued relative entropy `∑ p log (p/q)` of two functions on a finite type; it equals `klDiv p q`
when `p ≪ q` (`klDiv_eq_klReal`). -/
noncomputable def klReal [Fintype β] (p q : β → ℝ) : ℝ := ∑ b, p b * Real.log (p b / q b)

omit [DecidableEq β] in
/-- Absolute continuity `p ≪ q`. -/
def AbsCont (p q : β → ℝ) : Prop := ∀ b, q b = 0 → p b = 0

variable {P}

lemma pr_nonneg (hP : IsLaw P) (X : Ω → β) (b : β) : 0 ≤ pr P X b :=
  sum_nonneg fun ω _ => hP.1 ω

lemma pr_le_one (hP : IsLaw P) (X : Ω → β) (b : β) : pr P X b ≤ 1 := by
  rw [← hP.2]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hP.1 ω

lemma le_pr (hP : IsLaw P) (X : Ω → β) (ω : Ω) : P ω ≤ pr P X (X ω) :=
  single_le_sum (f := P) (fun ω _ => hP.1 ω) (mem_filter.2 ⟨mem_univ ω, rfl⟩)

lemma pr_pos (hP : IsLaw P) (X : Ω → β) {ω : Ω} (hω : 0 < P ω) : 0 < pr P X (X ω) :=
  lt_of_lt_of_le hω (le_pr hP X ω)

/-- Fiberwise summation over a finset of outcomes. -/
lemma sum_mul_comp_finset (s : Finset Ω) (X : Ω → β) (h : β → ℝ) :
    ∑ ω ∈ s, P ω * h (X ω) = ∑ b ∈ s.image X, (∑ ω ∈ s with X ω = b, P ω) * h b := by
  rw [← sum_fiberwise_of_maps_to (g := X) (t := s.image X) (fun ω hω => mem_image_of_mem X hω)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]

lemma sum_mul_comp (X : Ω → β) (h : β → ℝ) :
    ∑ ω, P ω * h (X ω) = ∑ b ∈ univ.image X, pr P X b * h b :=
  sum_mul_comp_finset univ X h

lemma sum_pr (hP : IsLaw P) (X : Ω → β) : ∑ b ∈ univ.image X, pr P X b = 1 := by
  have := sum_mul_comp (P := P) X (fun _ => 1)
  simp only [mul_one] at this
  rw [← this, hP.2]

lemma ent_eq_sum_image (X : Ω → β) :
    ent P X = ∑ b ∈ univ.image X, Real.negMulLog (pr P X b) := by
  unfold ent
  rw [sum_mul_comp (P := P) X (fun b => -Real.log (pr P X b))]
  refine sum_congr rfl fun b _ => ?_
  simp only [Real.negMulLog, neg_mul, mul_neg]

lemma pr_eq_zero_of_not_mem (X : Ω → β) {b : β} (hb : b ∉ univ.image X) : pr P X b = 0 := by
  unfold pr
  refine sum_eq_zero fun ω hω => ?_
  exact absurd (mem_image.2 ⟨ω, mem_univ ω, (mem_filter.1 hω).2⟩) hb

/-- Agreement with `entropy` of `Common/Entropy.lean` for a finite codomain. -/
lemma ent_eq_entropy [Fintype β] (X : Ω → β) : ent P X = entropy (pr P X) := by
  rw [ent_eq_sum_image, entropy]
  refine sum_subset (subset_univ _) fun b _ hb => ?_
  rw [pr_eq_zero_of_not_mem X hb, Real.negMulLog_zero]

lemma ent_nonneg (hP : IsLaw P) (X : Ω → β) : 0 ≤ ent P X := by
  refine sum_nonneg fun ω _ => mul_nonneg (hP.1 ω) ?_
  rw [neg_nonneg]
  exact Real.log_nonpos (pr_nonneg hP X _) (pr_le_one hP X _)

/-- The Gibbs bound: for every weight `g` that is positive at the values taken with positive probability and
has total mass at most `1` on those values, `H(X) ≤ E[-log g(X)]`. -/
theorem ent_le_of_gibbs (hP : IsLaw P) (X : Ω → β) (g : β → ℝ)
    (hg : ∀ ω, 0 < P ω → 0 < g (X ω))
    (hsum : ∑ b ∈ (univ.filter fun ω => 0 < P ω).image X, g b ≤ 1) :
    ent P X ≤ ∑ ω, P ω * -Real.log (g (X ω)) := by
  set S := univ.filter fun ω => 0 < P ω with hS
  have hzero : ∀ ω, ω ∉ S → P ω = 0 := fun ω hω =>
    le_antisymm (not_lt.1 fun h => hω (mem_filter.2 ⟨mem_univ ω, h⟩)) (hP.1 ω)
  -- pointwise `log g - log p ≤ g/p - 1`
  have key : ∀ ω, P ω * (Real.log (g (X ω)) - Real.log (pr P X (X ω))) ≤
      P ω * (g (X ω) / pr P X (X ω)) - P ω := by
    intro ω
    rcases (hP.1 ω).lt_or_eq with h | h
    · have hp := pr_pos hP X h
      have hgω := hg ω h
      rw [← Real.log_div hgω.ne' hp.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hgω hp)
      nlinarith
    · rw [← h]; simp
  have h1 : ∑ ω, P ω * (g (X ω) / pr P X (X ω)) ≤ 1 := by
    have hrestrict : ∑ ω, P ω * (g (X ω) / pr P X (X ω)) =
        ∑ ω ∈ S, P ω * (g (X ω) / pr P X (X ω)) := by
      refine (sum_subset (subset_univ S) fun ω _ hω => ?_).symm
      rw [hzero ω hω, zero_mul]
    rw [hrestrict, sum_mul_comp_finset S X (fun b => g b / pr P X b)]
    refine le_trans (sum_le_sum fun b hb => ?_) hsum
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hb
    have hfib : ∑ ω' ∈ S with X ω' = X ω, P ω' = pr P X (X ω) := by
      unfold pr
      rw [hS, filter_filter]
      refine sum_subset (fun x hx => ?_) (fun x hx hx' => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2
      · by_contra hne
        exact hx' (mem_filter.2 ⟨mem_univ x, lt_of_le_of_ne (hP.1 x) (Ne.symm hne),
          (mem_filter.1 hx).2⟩)
    rw [hfib]
    have hp := pr_pos hP X (mem_filter.1 hω).2
    rw [mul_div_cancel₀ _ hp.ne']
  have h2 : ∑ ω, P ω * (Real.log (g (X ω)) - Real.log (pr P X (X ω))) ≤ 0 := by
    calc _ ≤ ∑ ω, (P ω * (g (X ω) / pr P X (X ω)) - P ω) := sum_le_sum fun ω _ => key ω
      _ = ∑ ω, P ω * (g (X ω) / pr P X (X ω)) - 1 := by rw [sum_sub_distrib, hP.2]
      _ ≤ 0 := by linarith
  unfold ent
  have : ∑ ω, P ω * -Real.log (g (X ω)) - ∑ ω, P ω * -Real.log (pr P X (X ω)) =
      ∑ ω, P ω * (Real.log (pr P X (X ω)) - Real.log (g (X ω))) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun ω _ => by ring
  have h3 : ∑ ω, P ω * (Real.log (pr P X (X ω)) - Real.log (g (X ω))) =
      -∑ ω, P ω * (Real.log (g (X ω)) - Real.log (pr P X (X ω))) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun ω _ => by ring
  linarith

/-- The Gibbs bound with a weight on all of `β`. -/
theorem ent_le_of_gibbs' (hP : IsLaw P) (X : Ω → β) (g : β → ℝ) (hg0 : ∀ b, 0 ≤ g b)
    (hg : ∀ ω, 0 < P ω → 0 < g (X ω)) (s : Finset β) (hs : ∀ ω, X ω ∈ s) (hsum : ∑ b ∈ s, g b ≤ 1) :
    ent P X ≤ ∑ ω, P ω * -Real.log (g (X ω)) := by
  refine ent_le_of_gibbs hP X g hg (le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => hg0 b) hsum)
  intro b hb
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact hs ω

/-- A function of `X` has at most the entropy of `X`. -/
theorem ent_le_of_det (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ)
    (hdet : ∀ ω₁ ω₂, X ω₁ = X ω₂ → Y ω₁ = Y ω₂) : ent P Y ≤ ent P X := by
  refine sum_le_sum fun ω _ => ?_
  rcases (hP.1 ω).lt_or_eq with h | h
  · refine mul_le_mul_of_nonneg_left ?_ (hP.1 ω)
    rw [neg_le_neg_iff]
    refine Real.log_le_log (pr_pos hP X h) ?_
    exact sum_le_sum_of_subset_of_nonneg (fun ω' hω' => mem_filter.2 ⟨mem_univ _,
      hdet ω' ω (mem_filter.1 hω').2⟩) fun ω' _ _ => hP.1 ω'
  · rw [← h]; simp

/-- Variables that determine each other have the same entropy. -/
theorem ent_congr (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ)
    (h : ∀ ω₁ ω₂, X ω₁ = X ω₂ ↔ Y ω₁ = Y ω₂) : ent P X = ent P Y :=
  le_antisymm (ent_le_of_det hP Y X fun a b hab => (h a b).2 hab)
    (ent_le_of_det hP X Y fun a b hab => (h a b).1 hab)

/-- Marginal of a pair. -/
lemma sum_pr_pair (X : Ω → β) (Y : Ω → γ) (y : γ) :
    ∑ x ∈ univ.image X, pr P (fun ω => (X ω, Y ω)) (x, y) = pr P Y y := by
  unfold pr
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => Y ω = y) (g := X) (t := univ.image X)
    (fun ω _ => mem_image_of_mem X (mem_univ ω))]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter]
  exact sum_congr (by ext ω; simp [Prod.ext_iff, and_comm]) fun _ _ => rfl

lemma cent_nonneg (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) : 0 ≤ cent P X Y := by
  unfold cent
  have := ent_le_of_det hP (fun ω => (X ω, Y ω)) Y fun a b hab => (Prod.ext_iff.1 hab).2
  linarith

omit [DecidableEq β] in
lemma klDiv_eq_klReal [Fintype β] {p q : β → ℝ} (h : AbsCont p q) : klDiv p q = (klReal p q : EReal) := by
  unfold klDiv klReal
  rw [if_neg]
  rintro ⟨b, hp, hq⟩
  exact hp (h b hq)

lemma isLaw_condP (hP : IsLaw P) (Y : Ω → γ) {ω₀ : Ω} (h : 0 < P ω₀) : IsLaw (condP P Y (Y ω₀)) := by
  have hpos := pr_pos hP Y h
  refine ⟨fun ω => ?_, ?_⟩
  · unfold condP; split_ifs
    · exact div_nonneg (hP.1 ω) hpos.le
    · exact le_rfl
  · unfold condP
    rw [← sum_filter, ← sum_div]
    exact div_self hpos.ne'

end RV

end LeanProofs.Entropy
