import LeanProofs.Common.EntropyRV2
import LeanProofs.Common.EntropySanity

/-!
# Entropy of random variables: product spaces, independence, and sums of independent variables

Continuation of `EntropyRV.lean` and `EntropyRV2.lean` (which are not edited). Contents:

* product laws `chainProdLaw P₁ P₂` on `Ω₁ × Ω₂`, and the probabilities and entropies of variables that depend on one
  coordinate each (`chain_pr_prodLaw_pair`, `chain_ent_prodLaw_pair`, `chain_ent_prodLaw_fst`, `chain_ent_prodLaw_snd`);
* the entropy of a pair of independent variables is the sum (`chain_ent_pair_of_indep`);
* reindexing the probability space by an equivalence does not change entropies (`chain_ent_comp_equiv`);
* the law of a sum of independent group-valued variables is the convolution (`chain_pr_prodLaw_add`);
* data processing for mutual information (`chain_minf_le_of_det_left`, `chain_minf_le_of_det_right`) and its symmetry;
* **submodularity for sums of independent variables** (`chain_entropy_lawConv_submod`): for laws `a, b, r` on a finite
  abelian group, `H(a * b * r) + H(r) ≤ H(a * r) + H(b * r)`, i.e. `H(X + Y + Z) + H(Z) ≤ H(X + Z) + H(Y + Z)` for
  independent `X, Y, Z` (Madiman's inequality).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.Entropy

section Chain

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω]
variable {β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

lemma chain_pr_eq_sum_ite (P : Ω → ℝ) (X : Ω → β) (b : β) : pr P X b = ∑ ω, if X ω = b then P ω else 0 := by
  unfold pr; rw [sum_filter]

/-- `P(id = a) = P(a)`. -/
lemma chain_pr_id [DecidableEq Ω] (P : Ω → ℝ) (a : Ω) : pr P (fun ω => ω) a = P a := by
  rw [chain_pr_eq_sum_ite]; simp

/-- Entropy of the identity variable is the entropy of the law. -/
lemma chain_ent_id [DecidableEq Ω] (P : Ω → ℝ) : ent P (fun ω => ω) = entropy P := by
  rw [ent_eq_entropy]; congr 1; funext a; exact chain_pr_id P a

/-- Independent variables: the entropy of the pair is the sum of the entropies. -/
theorem chain_ent_pair_of_indep {P : Ω → ℝ} (hP : IsLaw P) (U : Ω → β) (V : Ω → γ)
    (h : ∀ u v, pr P (fun ω => (U ω, V ω)) (u, v) = pr P U u * pr P V v) :
    ent P (fun ω => (U ω, V ω)) = ent P U + ent P V := by
  unfold ent
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hP.1 ω).lt_or_eq with hω | hω
  · rw [h, Real.log_mul (pr_pos hP U hω).ne' (pr_pos hP V hω).ne']; ring
  · rw [← hω]; ring

/-- Reindexing the probability space by an equivalence. -/
lemma chain_pr_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (P : Ω → ℝ) (U : Ω → β) (b : β) :
    pr (P ∘ e) (U ∘ e) b = pr P U b := by
  rw [chain_pr_eq_sum_ite, chain_pr_eq_sum_ite]
  exact Equiv.sum_comp e (fun ω => if U ω = b then P ω else 0)

lemma chain_ent_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (P : Ω → ℝ) (U : Ω → β) :
    ent (P ∘ e) (U ∘ e) = ent P U := by
  unfold ent
  simp only [chain_pr_comp_equiv, Function.comp]
  exact Equiv.sum_comp e (fun ω => P ω * -Real.log (pr P U (U ω)))

/-! ### Product laws -/

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]

/-- The product law `P₁ ⊗ P₂` on `Ω₁ × Ω₂`. -/
def chainProdLaw (P₁ : Ω₁ → ℝ) (P₂ : Ω₂ → ℝ) : Ω₁ × Ω₂ → ℝ := fun ω => P₁ ω.1 * P₂ ω.2

lemma chain_isLaw_prodLaw {P₁ : Ω₁ → ℝ} {P₂ : Ω₂ → ℝ} (h₁ : IsLaw P₁) (h₂ : IsLaw P₂) :
    IsLaw (chainProdLaw P₁ P₂) := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  simp only [chainProdLaw]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, h₂.2, mul_one, h₁.2]

lemma chain_pr_prodLaw_pair (P₁ : Ω₁ → ℝ) (P₂ : Ω₂ → ℝ) (f : Ω₁ → β) (g : Ω₂ → γ) (u : β) (v : γ) :
    pr (chainProdLaw P₁ P₂) (fun ω => (f ω.1, g ω.2)) (u, v) = pr P₁ f u * pr P₂ g v := by
  simp only [chain_pr_eq_sum_ite, chainProdLaw, Fintype.sum_prod_type, sum_mul_sum, Prod.mk.injEq]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : f x = u <;> by_cases hy : g y = v <;> simp [hx, hy]

lemma chain_pr_prodLaw_fst (P₁ : Ω₁ → ℝ) {P₂ : Ω₂ → ℝ} (h₂ : ∑ y, P₂ y = 1) (f : Ω₁ → β) (u : β) :
    pr (chainProdLaw P₁ P₂) (fun ω => f ω.1) u = pr P₁ f u := by
  simp only [chain_pr_eq_sum_ite, chainProdLaw, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = u
  · simp [hx, ← mul_sum, h₂]
  · simp [hx]

lemma chain_pr_prodLaw_snd {P₁ : Ω₁ → ℝ} (h₁ : ∑ x, P₁ x = 1) (P₂ : Ω₂ → ℝ) (g : Ω₂ → γ) (v : γ) :
    pr (chainProdLaw P₁ P₂) (fun ω => g ω.2) v = pr P₂ g v := by
  simp only [chain_pr_eq_sum_ite, chainProdLaw, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : g y = v
  · simp [hy, ← sum_mul, h₁]
  · simp [hy]

lemma chain_ent_prodLaw_fst (P₁ : Ω₁ → ℝ) {P₂ : Ω₂ → ℝ} (h₂ : ∑ y, P₂ y = 1) (f : Ω₁ → β) :
    ent (chainProdLaw P₁ P₂) (fun ω => f ω.1) = ent P₁ f := by
  unfold ent
  simp only [chain_pr_prodLaw_fst P₁ h₂, chainProdLaw, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, ← mul_sum, h₂, mul_one]

lemma chain_ent_prodLaw_snd {P₁ : Ω₁ → ℝ} (h₁ : ∑ x, P₁ x = 1) (P₂ : Ω₂ → ℝ) (g : Ω₂ → γ) :
    ent (chainProdLaw P₁ P₂) (fun ω => g ω.2) = ent P₂ g := by
  unfold ent
  simp only [chain_pr_prodLaw_snd h₁ P₂, chainProdLaw, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, ← sum_mul, h₁, one_mul]

/-- On a product space, variables of different coordinates are independent. -/
theorem chain_ent_prodLaw_pair {P₁ : Ω₁ → ℝ} {P₂ : Ω₂ → ℝ} (h₁ : IsLaw P₁) (h₂ : IsLaw P₂) (f : Ω₁ → β)
    (g : Ω₂ → γ) :
    ent (chainProdLaw P₁ P₂) (fun ω => (f ω.1, g ω.2)) = ent P₁ f + ent P₂ g := by
  rw [chain_ent_pair_of_indep (chain_isLaw_prodLaw h₁ h₂) (fun ω => f ω.1) (fun ω => g ω.2) fun u v => by
    rw [chain_pr_prodLaw_pair, chain_pr_prodLaw_fst P₁ h₂.2, chain_pr_prodLaw_snd h₁.2 P₂],
    chain_ent_prodLaw_fst P₁ h₂.2, chain_ent_prodLaw_snd h₁.2 P₂]

/-! ### Mutual information: symmetry and data processing -/

/-- `I(A;B) = I(B;A)`. -/
lemma chain_minf_comm {P : Ω → ℝ} (hP : IsLaw P) (A : Ω → β) (B : Ω → γ) : minf P A B = minf P B A := by
  unfold minf
  rw [ent_congr hP (fun ω => (A ω, B ω)) (fun ω => (B ω, A ω)) fun _ _ => by
    simp only [Prod.ext_iff]; exact and_comm]
  ring

/-- `I(A;B) = H(B) - H(B | A)`. -/
lemma chain_minf_eq_ent_sub_cent {P : Ω → ℝ} (hP : IsLaw P) (A : Ω → β) (B : Ω → γ) :
    minf P A B = ent P B - cent P B A := by
  unfold minf cent
  rw [ent_congr hP (fun ω => (A ω, B ω)) (fun ω => (B ω, A ω)) fun _ _ => by
    simp only [Prod.ext_iff]; exact and_comm]
  ring

/-- **Data processing**, left argument: if `A` determines `A'`, then `I(A';B) ≤ I(A;B)`. -/
theorem chain_minf_le_of_det_left {P : Ω → ℝ} (hP : IsLaw P) (A : Ω → β) (A' : Ω → δ) (B : Ω → γ)
    (hdet : ∀ ω₁ ω₂, A ω₁ = A ω₂ → A' ω₁ = A' ω₂) : minf P A' B ≤ minf P A B := by
  rw [chain_minf_eq_ent_sub_cent hP, chain_minf_eq_ent_sub_cent hP]
  have h1 : cent P B A = cent P B (fun ω => (A' ω, A ω)) := by
    unfold cent
    rw [ent_congr hP (fun ω => (B ω, A ω)) (fun ω => (B ω, A' ω, A ω)) fun ω₁ ω₂ => by
        simp only [Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, hdet _ _ h2, h2⟩
        · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩,
      ent_congr hP A (fun ω => (A' ω, A ω)) fun ω₁ ω₂ => by
        simp only [Prod.ext_iff]
        constructor
        · intro h; exact ⟨hdet _ _ h, h⟩
        · rintro ⟨-, h⟩; exact h]
  have h2 := cent_le_cent hP B A' A
  linarith

/-- **Data processing**, right argument: if `B` determines `B'`, then `I(A;B') ≤ I(A;B)`. -/
theorem chain_minf_le_of_det_right {P : Ω → ℝ} (hP : IsLaw P) (A : Ω → β) (B : Ω → γ) (B' : Ω → δ)
    (hdet : ∀ ω₁ ω₂, B ω₁ = B ω₂ → B' ω₁ = B' ω₂) : minf P A B' ≤ minf P A B := by
  rw [chain_minf_comm hP A B', chain_minf_comm hP A B]
  exact chain_minf_le_of_det_left hP B B' A hdet

/-- The law of `f(W₁) + g(W₂)` for independent `W₁ ∼ P₁`, `W₂ ∼ P₂`. -/
lemma chain_pr_prodLaw_add_gen {G : Type*} [AddCommGroup G] [DecidableEq G] (P₁ : Ω₁ → ℝ) (P₂ : Ω₂ → ℝ)
    (f : Ω₁ → G) (g : Ω₂ → G) (s : G) :
    pr (chainProdLaw P₁ P₂) (fun ω => f ω.1 + g ω.2) s = ∑ x, P₁ x * pr P₂ g (s - f x) := by
  simp only [chain_pr_eq_sum_ite, chainProdLaw, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have : (f x + g y = s) ↔ (g y = s - f x) := by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  by_cases hy : g y = s - f x
  · simp [hy, this.2 hy]
  · simp [hy, mt this.1 hy]

/-! ### Sums of independent group-valued variables -/

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The law of `X + g(W)` for independent `X ∼ P₁` on `G` and `W ∼ P₂`. -/
lemma chain_pr_prodLaw_add (P₁ : G → ℝ) (P₂ : Ω₂ → ℝ) (g : Ω₂ → G) (s : G) :
    pr (chainProdLaw P₁ P₂) (fun ω => ω.1 + g ω.2) s = ∑ x, P₁ x * pr P₂ g (s - x) := by
  simp only [chain_pr_eq_sum_ite, chainProdLaw, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have : (x + g y = s) ↔ (g y = s - x) := by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  by_cases hy : g y = s - x
  · simp [hy, this.2 hy]
  · simp [hy, mt this.1 hy]

/-- The law of `X + Z` for independent `X ∼ a`, `Z ∼ r` is `a * r`. -/
lemma chain_pr_prodLaw_add_id (a r : G → ℝ) : pr (chainProdLaw a r) (fun ω => ω.1 + ω.2) = lawConv a r := by
  funext s
  rw [chain_pr_prodLaw_add a r (fun z => z) s]
  unfold lawConv
  simp only [chain_pr_id]

lemma chain_ent_prodLaw_add_id (a r : G → ℝ) : ent (chainProdLaw a r) (fun ω => ω.1 + ω.2) = entropy (lawConv a r) := by
  rw [ent_eq_entropy, chain_pr_prodLaw_add_id]

/-- **Submodularity for sums of independent variables** (Madiman): for laws `a, b, r` on a finite abelian group,
`H(a * (b * r)) + H(r) ≤ H(a * r) + H(b * r)`; that is, `H(X + Y + Z) + H(Z) ≤ H(X + Z) + H(Y + Z)` for
independent `X ∼ a`, `Y ∼ b`, `Z ∼ r`. -/
theorem chain_entropy_lawConv_submod {a b r : G → ℝ} (ha : IsLaw a) (hb : IsLaw b) (hr : IsLaw r) :
    entropy (lawConv a (lawConv b r)) + entropy r ≤ entropy (lawConv a r) + entropy (lawConv b r) := by
  set P : G × (G × G) → ℝ := chainProdLaw a (chainProdLaw b r) with hPdef
  have hbr : IsLaw (chainProdLaw b r) := chain_isLaw_prodLaw hb hr
  have hP : IsLaw P := chain_isLaw_prodLaw ha hbr
  -- `Y = ω.2.1`, `S = X + Y + Z`, `X = ω.1`
  have hsub := ent_submod hP (fun ω => ω.2.1) (fun ω => ω.1 + (ω.2.1 + ω.2.2)) (fun ω => ω.1)
  -- `H(Y, S, X) = H(X) + H(Y) + H(Z)`
  have e1 : ent P (fun ω => (ω.2.1, ω.1 + (ω.2.1 + ω.2.2), ω.1)) =
      ent a (fun x => x) + (ent b (fun x => x) + ent r (fun x => x)) := by
    have hc : ent P (fun ω => (ω.2.1, ω.1 + (ω.2.1 + ω.2.2), ω.1)) =
        ent P (fun ω => ((fun x => x) ω.1, (fun y => y) ω.2)) := by
      refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
      simp only [Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h3, h1, ?_⟩
        rw [h1, h3] at h2
        exact add_left_cancel (add_left_cancel h2)
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, by rw [h1, h2, h3], h1⟩
    rw [hc, hPdef]
    refine (chain_ent_prodLaw_pair ha hbr (fun x => x) (fun y => y)).trans ?_
    congr 1
    exact chain_ent_prodLaw_pair hb hr (fun y => y) (fun z => z)
  -- `H(Y, S) = H(Y) + H(X + Z)`
  have e2 : ent P (fun ω => (ω.2.1, ω.1 + (ω.2.1 + ω.2.2))) =
      ent b (fun x => x) + entropy (lawConv a r) := by
    have hc : ent P (fun ω => (ω.2.1, ω.1 + (ω.2.1 + ω.2.2))) =
        ent P (fun ω => (ω.2.1, ω.1 + ω.2.2)) := by
      refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
      simp only [Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h1] at h2
        have : ω₁.1 + ω₁.2.2 + ω₂.2.1 = ω₂.1 + ω₂.2.2 + ω₂.2.1 := by rw [← sub_eq_zero] at h2 ⊢; rw [← h2]; abel
        exact add_right_cancel this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [← h1]
        calc ω₁.1 + (ω₁.2.1 + ω₁.2.2) = (ω₁.1 + ω₁.2.2) + ω₁.2.1 := by abel
          _ = (ω₂.1 + ω₂.2.2) + ω₁.2.1 := by rw [h2]
          _ = ω₂.1 + (ω₁.2.1 + ω₂.2.2) := by abel
    -- reindex `(y, (x, z)) ↦ (x, (y, z))`
    let e : G × (G × G) ≃ G × (G × G) :=
      { toFun := fun ω => (ω.2.1, (ω.1, ω.2.2))
        invFun := fun ω => (ω.2.1, (ω.1, ω.2.2))
        left_inv := fun ω => rfl
        right_inv := fun ω => rfl }
    have hPe : P ∘ e = chainProdLaw b (chainProdLaw a r) := by
      funext ω; simp only [hPdef, chainProdLaw, Function.comp, e, Equiv.coe_fn_mk]; ring
    rw [hc, ← chain_ent_comp_equiv e P]
    have hU : ((fun ω : G × (G × G) => (ω.2.1, ω.1 + ω.2.2)) ∘ e) =
        fun ω => ((fun y => y) ω.1, (fun ω' : G × G => ω'.1 + ω'.2) ω.2) := by
      funext ω; rfl
    rw [hU, hPe]
    refine (chain_ent_prodLaw_pair hb (chain_isLaw_prodLaw ha hr) (fun y => y) (fun ω' => ω'.1 + ω'.2)).trans ?_
    rw [chain_ent_prodLaw_add_id]
  -- `H(S, X) = H(X) + H(Y + Z)`
  have e3 : ent P (fun ω => (ω.1 + (ω.2.1 + ω.2.2), ω.1)) =
      ent a (fun x => x) + entropy (lawConv b r) := by
    have hc : ent P (fun ω => (ω.1 + (ω.2.1 + ω.2.2), ω.1)) =
        ent P (fun ω => ((fun x => x) ω.1, (fun ω' : G × G => ω'.1 + ω'.2) ω.2)) := by
      refine ent_congr hP _ _ fun ω₁ ω₂ => ?_
      simp only [Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        rw [h2] at h1
        exact add_left_cancel h1
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1, h2], h1⟩
    rw [hc, hPdef]
    refine (chain_ent_prodLaw_pair ha hbr (fun x => x) (fun ω' => ω'.1 + ω'.2)).trans ?_
    rw [chain_ent_prodLaw_add_id]
  -- `H(S) = H(a * (b * r))`
  have e4 : ent P (fun ω => ω.1 + (ω.2.1 + ω.2.2)) = entropy (lawConv a (lawConv b r)) := by
    rw [ent_eq_entropy]
    congr 1
    funext s
    rw [hPdef, chain_pr_prodLaw_add a (chainProdLaw b r) (fun ω => ω.1 + ω.2) s, chain_pr_prodLaw_add_id]
    rfl
  have e5 : ent r (fun x => x) = entropy r := chain_ent_id r
  rw [e1, e2, e3, e4] at hsub
  linarith

end Chain

end LeanProofs.Entropy
