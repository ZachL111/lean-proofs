import LeanProofs.E142.ReplicaPermutation.Lemma68c
import LeanProofs.Common.EntropyRV3

/-!
# The replica-permutation coupling: marginals, an entropy identity, and row symmetry

Facts about the coupling `(W, σ, W', σ')` of `ReplicaCoupling.lean` (paper l.7379-7481) used in the proof of
Lemma 6.8(a). Write `A = (W, σ)`, `B = (W', σ')`, `W̃ = σ(W)`.

* `pr_coupling_fst`, `pr_coupling_snd`, `ent_coupling_fst`, `ent_coupling_snd`: `A` and `B` both have the law of
  `(W, σ)` (`baseLaw`).
* `ent_baseLaw_id`: `H(W, σ) = H(W) + l log n!`.
* `ent_coupling_id`: `H(A, B) = H(A) + H(B) - H(W̃)` (read off the coupling formula: `A` and `B` are conditionally
  independent given `W̃`).
* `ent_coupling_id_eq_tau`: `H(A, B) = H(τ, B)` (on the support, `σ = τ σ'` and `W = τ^{-1}(W')`).
* `rowEquiv`: for `α ∈ S_n`, the bijection `(W, σ, W', σ') ↦ (W, σ, W' ∘ α, α^{-1} σ')`, which preserves the
  coupling (`coupling_rowEquiv`) and replaces `W'^{(b)}` by `W'^{(α b)}` and `τ(b)` by `τ(α b)`: the
  row-permutation symmetry of l.7428-7437.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {n : ℕ} {q : Word V → ℝ}

/-- Decidable equality on `(W, σ)`-pairs, named so that instance search finds it for the coupling space. -/
instance decAP : DecidableEq (Arr V n × Perms l n) := inferInstance

lemma pr_id_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Ω → ℝ) (ω : Ω) :
    pr P (fun x => x) ω = P ω := by
  unfold pr; rw [sum_filter]; simp

lemma sum_coupling_fst (hq : IsLaw q) (y : Arr V n × Perms l n) :
    ∑ y', coupling n q (y, y') = baseLaw n q y := by
  have hb := isLaw_baseLaw n hq
  have : ∑ y' : Arr V n × Perms l n, (if shufOf n y = shufOf n y' then
      baseLaw n q y * baseLaw n q y' / pr (baseLaw n q) (shufOf n) (shufOf n y) else 0) =
      baseLaw n q y * (pr (baseLaw n q) (shufOf n) (shufOf n y) /
        pr (baseLaw n q) (shufOf n) (shufOf n y)) := by
    rw [mul_div_assoc', ← sum_filter]
    unfold pr
    rw [mul_sum, sum_div]
    refine sum_congr ?_ fun _ _ => rfl
    ext y'; simp [eq_comm]
  unfold coupling
  simp only at this ⊢
  rw [this]
  rcases (hb.1 y).lt_or_eq with h | h
  · rw [div_self (pr_pos hb (shufOf n) h).ne', mul_one]
  · rw [← h, zero_mul]

lemma coupling_swap (y y' : Arr V n × Perms l n) : coupling n q (y', y) = coupling n q (y, y') := by
  unfold coupling
  by_cases h : shufOf n y = shufOf n y'
  · rw [if_pos h.symm, if_pos h, h, mul_comm]
  · rw [if_neg (Ne.symm h), if_neg h]

lemma sum_coupling_snd (hq : IsLaw q) (y' : Arr V n × Perms l n) :
    ∑ y, coupling n q (y, y') = baseLaw n q y' := by
  calc ∑ y, coupling n q (y, y') = ∑ y, coupling n q (y', y) := sum_congr rfl fun y _ => coupling_swap y' y
    _ = baseLaw n q y' := sum_coupling_fst hq y'

variable {β : Type*} [DecidableEq β]

lemma pr_coupling_fst (hq : IsLaw q) (f : Arr V n × Perms l n → β) (b : β) :
    pr (coupling n q) (fun ω => f ω.1) b = pr (baseLaw n q) f b := by
  unfold pr
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : f y = b
  · simp only [h, if_true]; exact sum_coupling_fst hq y
  · simp [h]

lemma pr_coupling_snd (hq : IsLaw q) (f : Arr V n × Perms l n → β) (b : β) :
    pr (coupling n q) (fun ω => f ω.2) b = pr (baseLaw n q) f b := by
  unfold pr
  rw [sum_filter, sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : f y = b
  · simp only [h, if_true]; exact sum_coupling_snd hq y
  · simp [h]

lemma ent_coupling_fst (hq : IsLaw q) (f : Arr V n × Perms l n → β) :
    ent (coupling n q) (fun ω => f ω.1) = ent (baseLaw n q) f := by
  unfold ent
  simp_rw [pr_coupling_fst hq f]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  show ∑ y', coupling n q (y, y') * -Real.log (pr (baseLaw n q) f (f y)) = _
  rw [← sum_mul, sum_coupling_fst hq y]

lemma ent_coupling_snd (hq : IsLaw q) (f : Arr V n × Perms l n → β) :
    ent (coupling n q) (fun ω => f ω.2) = ent (baseLaw n q) f := by
  unfold ent
  simp_rw [pr_coupling_snd hq f]
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ => ?_
  show ∑ x, coupling n q (x, y) * -Real.log (pr (baseLaw n q) f (f y)) = _
  rw [← sum_mul, sum_coupling_snd hq y]

lemma card_perms : (Fintype.card (Perms l n) : ℝ) = (n.factorial : ℝ) ^ l := by
  rw [Fintype.card_pi]
  simp [Fintype.card_perm]

lemma pr_baseLaw_fst (w : Arr V n) : pr (baseLaw n q) (fun y => y.1) w = iidLaw q w := by
  unfold pr baseLaw
  rw [sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single w]
  · simp only [if_true]
    rw [sum_const, card_univ, nsmul_eq_mul, card_perms]
    have : (0 : ℝ) < (n.factorial : ℝ) ^ l := by positivity
    field_simp
  · intro w' _ hw'; simp [hw']
  · intro h; exact absurd (mem_univ w) h

/-- `H(W, σ) = H(W) + l log n!` under the law of `(W, σ)`. -/
lemma ent_baseLaw_id (hq : IsLaw q) :
    ent (baseLaw n q) (fun y => y) = ent (baseLaw n q) (fun y => y.1) + l * Real.log (n.factorial) := by
  have hb := isLaw_baseLaw n hq
  have hf : (0 : ℝ) < (n.factorial : ℝ) ^ l := by positivity
  unfold ent
  simp_rw [pr_id_eq, pr_baseLaw_fst]
  rw [← mul_one (l * Real.log (n.factorial)), ← hb.2, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases (hb.1 y).lt_or_eq with h | h
  · have hi : 0 < iidLaw q y.1 := by
      have := h; unfold baseLaw at this; exact (div_pos_iff_of_pos_right hf).1 this
    have e : baseLaw n q y = iidLaw q y.1 / (n.factorial : ℝ) ^ l := rfl
    rw [e, Real.log_div hi.ne' hf.ne', Real.log_pow]
    ring
  · rw [← h]; ring

/-- `H(A, B) = H(A) + H(B) - H(W̃)`. -/
lemma ent_coupling_id (hq : IsLaw q) :
    ent (coupling n q) (fun ω => ω) = ent (coupling n q) (fun ω => ω.1) + ent (coupling n q) (fun ω => ω.2) -
      ent (coupling n q) (fun ω => shufOf n ω.1) := by
  have hc := isLaw_coupling n hq
  have hb := isLaw_baseLaw n hq
  unfold ent
  simp_rw [pr_id_eq]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  have e1 : pr (coupling n q) (fun ω => ω.1) ω.1 = baseLaw n q ω.1 := by
    rw [pr_coupling_fst hq (fun y => y)]; exact pr_id_eq _ _
  have e2 : pr (coupling n q) (fun ω => ω.2) ω.2 = baseLaw n q ω.2 := by
    rw [pr_coupling_snd hq (fun y => y)]; exact pr_id_eq _ _
  have e3 : pr (coupling n q) (fun ω => shufOf n ω.1) (shufOf n ω.1) =
      pr (baseLaw n q) (shufOf n) (shufOf n ω.1) := pr_coupling_fst hq (shufOf n) _
  rw [e1, e2, e3]
  rcases (hc.1 ω).lt_or_eq with h | h
  · have hdef := h
    unfold coupling at hdef
    split_ifs at hdef with hs
    · have hp : 0 < pr (baseLaw n q) (shufOf n) (shufOf n ω.1) := by
        rcases (pr_nonneg hb (shufOf n) (shufOf n ω.1)).lt_or_eq with h' | h'
        · exact h'
        · rw [← h', div_zero] at hdef; exact absurd hdef (lt_irrefl 0)
      have hm : 0 < baseLaw n q ω.1 * baseLaw n q ω.2 := (div_pos_iff_of_pos_right hp).1 hdef
      have h1 : 0 < baseLaw n q ω.1 := by
        rcases (hb.1 ω.1).lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_mul] at hm; exact absurd hm (lt_irrefl 0)
      have h2 : 0 < baseLaw n q ω.2 := by
        rcases (hb.1 ω.2).lt_or_eq with h' | h'
        · exact h'
        · rw [← h', mul_zero] at hm; exact absurd hm (lt_irrefl 0)
      have ec : coupling n q ω = baseLaw n q ω.1 * baseLaw n q ω.2 /
          pr (baseLaw n q) (shufOf n) (shufOf n ω.1) := by
        unfold coupling; rw [if_pos hs]
      rw [ec, Real.log_div hm.ne' hp.ne', Real.log_mul h1.ne' h2.ne']
      ring
    · exact absurd hdef (lt_irrefl 0)
  · rw [← h]; ring

/-- On the support, `(W, σ)` is determined by `(τ, W', σ')`; hence `H(A, B) = H(τ, B)`. -/
lemma ent_coupling_id_eq_tau (hq : IsLaw q) :
    ent (coupling n q) (fun ω => ω) = ent (coupling n q) (fun ω => (tau ω, ω.2)) := by
  have hc := isLaw_coupling n hq
  refine ent_congr_supp hc _ _ fun ω₁ ω₂ h₁ h₂ => ?_
  constructor
  · intro h; rw [h]
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ht, h2⟩ := h
    have hs : ∀ ω : CΩ (V := V) n, 0 < coupling n q ω → shufOf n ω.1 = shufOf n ω.2 := by
      intro ω hω
      by_contra hne
      unfold coupling at hω; rw [if_neg hne] at hω; exact lt_irrefl 0 hω
    have hσ : ω₁.1.2 = ω₂.1.2 := by
      funext i
      have := congrFun ht i
      unfold tau at this
      rw [h2] at this
      exact mul_right_cancel this
    have hW : ω₁.1.1 = ω₂.1.1 := by
      funext b i
      have e1 := congrFun (congrFun (hs ω₁ h₁) ((ω₁.1.2 i).symm b)) i
      have e2 := congrFun (congrFun (hs ω₂ h₂) ((ω₂.1.2 i).symm b)) i
      simp only [shufOf, shuffle, Equiv.apply_symm_apply] at e1 e2
      rw [e1, e2, h2, hσ]
    exact Prod.ext (Prod.ext hW hσ) h2

/-- The row-permutation map `(W, σ, W', σ') ↦ (W, σ, W' ∘ α, α^{-1} σ')`. -/
def rowMap (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) : CΩ (V := V) n :=
  (ω.1, (fun b => ω.2.1 (α b), fun i => α⁻¹ * ω.2.2 i))

/-- `rowMap α` as a bijection. -/
def rowEquiv (α : Equiv.Perm (Fin n)) : CΩ (V := V) n ≃ CΩ (V := V) n where
  toFun := rowMap α
  invFun := rowMap α⁻¹
  left_inv ω := by
    unfold rowMap
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext b; simp
    · funext i; simp
  right_inv ω := by
    unfold rowMap
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext b; simp
    · funext i; simp

lemma shufOf_rowMap (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) :
    shufOf n (rowMap α ω).2 = shufOf n ω.2 := by
  funext a i
  simp [shufOf, shuffle, rowMap, Equiv.Perm.mul_apply]

lemma baseLaw_rowMap (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) :
    baseLaw n q (rowMap α ω).2 = baseLaw n q ω.2 := by
  unfold baseLaw iidLaw rowMap
  simp only
  rw [Equiv.prod_comp α (fun b => q (ω.2.1 b))]

lemma coupling_rowEquiv (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) :
    coupling n q (rowEquiv α ω) = coupling n q ω := by
  show coupling n q (rowMap α ω) = coupling n q ω
  unfold coupling
  have e1 : (rowMap α ω).1 = ω.1 := rfl
  rw [e1, shufOf_rowMap, baseLaw_rowMap]

lemma Wp_rowMap (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) (b : Fin n) :
    Wp (rowMap α ω) b = Wp ω (α b) := rfl

lemma tau_rowMap (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) (i : Fin l) (b : Fin n) :
    tau (rowMap α ω) i b = tau ω i (α b) := by
  simp [tau, rowMap, mul_inv_rev, Equiv.Perm.mul_apply]

end LeanProofs.E142.ReplicaPermutation.Replica
