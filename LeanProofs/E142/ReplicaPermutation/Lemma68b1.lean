import LeanProofs.E142.ReplicaPermutation.Lemma68a
import LeanProofs.Common.EntropyRV4
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Lemma 6.8(b), first inequality: `G_shuf(q) ≥ E_Z[D_L(q_Z ‖ R_Z)] - l/Q`

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.7606-7631.

Route (avoids the full exact law (sec6-replica-law)). With `Z = Z(W)` the column histograms:
1. `H(W̃) - H(W) = H(W̃ | Z) - H(W | Z)` (`Z` is a function of `W` and of `W̃`: `hist_shuffle`);
2. `H(W̃ | Z) ≥ H(W̃ | W) ≥ l log n! - E ∑_{i,x} log c_{i,x}!` (counting bound on `H(σ | W, W̃)`: the fibre of
   `s ↦ s(w)` has at most `∏_i ∏_x c_{i,x}!` elements, `card_fiber_le`, from Mathlib `DomMulAct.stabilizer_card`);
3. `log n! - ∑_x log c_x! ≥ ∑_x c_x log(n/c_x) - n` (`column_bound`; `n! ≥ (n/e)^n`, `c! ≤ c^c`);
4. `∑_x c_{i,x} log(n/c_{i,x}) = ∑_a -log(c_{i, W_i^{(a)}}/n)` (pointwise) and row symmetry of `W`;
5. `H(W | Z) ≤ n H(W^{(1)} | Z)` (chain rule, row symmetry);
6. `E_Z D(q_Z ‖ R_Z) = ∑_i E[-log(c_{i,V'_i}/n)] - H(V' | Z)` (`tower_condP`), and `(V', Z) =d (W^{(1)}, Z)` by the swap
   symmetry of the coupling and `Z(W) = Z(W')` on its support (`hist_Wp_eq`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

section Hist

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {n : ℕ}

lemma hist_perm_col (w : Arr V n) (i : Fin l) (g : Equiv.Perm (Fin n)) (x : V i) :
    (univ.filter fun a => w (g a) i = x).card = (univ.filter fun a => w a i = x).card := by
  rw [← card_map g.toEmbedding]
  congr 1
  ext b
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hb; exact ⟨g.symm b, by simp [hb], by simp⟩

lemma hist_shuffle (s : Perms l n) (w : Arr V n) : hist (shuffle s w) = hist w := by
  funext i x
  exact hist_perm_col w i (s i) x

lemma hist_rows (α : Equiv.Perm (Fin n)) (w : Arr V n) : hist (fun b => w (α b)) = hist w := by
  funext i x
  exact hist_perm_col w i α x

lemma sum_hist (w : Arr V n) (i : Fin l) : ∑ x, (hist w i x : ℝ) = n := by
  unfold hist
  have := card_eq_sum_card_fiberwise (f := fun a => w a i) (s := univ) (t := univ)
    (fun a _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this.symm

lemma sum_rows_eq (w : Arr V n) (i : Fin l) (F : V i → ℝ) :
    ∑ a, F (w a i) = ∑ x, (hist w i x : ℝ) * F x := by
  rw [← sum_fiberwise univ (fun a => w a i) (fun a => F (w a i))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul]
  rfl

/-- The fibre of `s ↦ s(w)` has at most `∏_i ∏_x c_{i,x}!` elements. -/
lemma card_fiber_le (w w' : Arr V n) :
    ((univ.filter fun s : Perms l n => shuffle s w = w').card : ℝ) ≤
      ∏ i, ∏ x, ((hist w i x).factorial : ℝ) := by
  classical
  by_cases h : ∃ s₀ : Perms l n, shuffle s₀ w = w'
  · obtain ⟨s₀, hs₀⟩ := h
    set t : Finset (Perms l n) := Fintype.piFinset fun i =>
      (univ.filter fun g : Equiv.Perm (Fin n) => (fun a => w a i) ∘ ⇑g = fun a => w a i) with ht
    have h1 : (univ.filter fun s : Perms l n => shuffle s w = w').card ≤ t.card := by
      refine card_le_card_of_injOn (fun s i => s i * (s₀ i)⁻¹) ?_ ?_
      · intro s hs
        rw [Finset.mem_coe, mem_filter] at hs
        rw [Finset.mem_coe, ht, Fintype.mem_piFinset]
        intro i
        rw [mem_filter]
        refine ⟨mem_univ _, funext fun b => ?_⟩
        have e := congrFun (congrFun (hs.2.trans hs₀.symm) ((s₀ i)⁻¹ b)) i
        simp only [shuffle] at e
        rw [show (s₀ i) ((s₀ i)⁻¹ b) = b from by simp] at e
        simp only [Function.comp_apply, Equiv.Perm.mul_apply]
        exact e
      · intro s _ s' _ hss
        funext i
        exact mul_right_cancel (congrFun hss i)
    have h2 : t.card = ∏ i, ∏ x, (hist w i x).factorial := by
      rw [ht, Fintype.card_piFinset]
      refine prod_congr rfl fun i _ => ?_
      rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
      refine prod_congr rfl fun x _ => ?_
      rw [Fintype.card_subtype]
      rfl
    have := h1.trans (le_of_eq h2)
    exact_mod_cast this
  · push Not at h
    have : (univ.filter fun s : Perms l n => shuffle s w = w') = ∅ := by
      ext s; simp [h s]
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- `∑_x c_x log(n/c_x) - n ≤ log n! - ∑_x log c_x!` for counts summing to `n`. -/
lemma column_bound {α : Type*} [Fintype α] (c : α → ℕ) (hsum : ∑ x, (c x : ℝ) = n) (hn : 1 ≤ n) :
    ∑ x, (c x : ℝ) * -Real.log (c x / n) - n ≤
      Real.log (n.factorial : ℝ) - ∑ x, Real.log ((c x).factorial : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∑ x, (c x : ℝ) * -Real.log (c x / n) =
      (n : ℝ) * Real.log n - ∑ x, (c x : ℝ) * Real.log (c x) := by
    have hn' : (n : ℝ) * Real.log n = ∑ x, (c x : ℝ) * Real.log n := by rw [← sum_mul, hsum]
    rw [hn', ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases Nat.eq_zero_or_pos (c x) with h0 | hpos
    · simp [h0]
    · have : (0 : ℝ) < c x := by exact_mod_cast hpos
      rw [Real.log_div this.ne' hnpos.ne']; ring
  have hf : ∀ x, Real.log ((c x).factorial : ℝ) ≤ (c x : ℝ) * Real.log (c x) := by
    intro x
    have h1 : ((c x).factorial : ℝ) ≤ (c x : ℝ) ^ (c x) := by exact_mod_cast Nat.factorial_le_pow (c x)
    have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos (c x)) h1
    rwa [Real.log_pow] at h2
  have := log_factorial_ge n hn
  have h3 := sum_le_sum fun x (_ : x ∈ univ) => hf x
  linarith

end Hist

section Main

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {n : ℕ} {q : Word V → ℝ}

/-- The swap `(A, B) ↦ (B, A)` of the coupling space. -/
def swapEquiv : CΩ (V := V) n ≃ CΩ (V := V) n := Equiv.prodComm _ _

lemma coupling_swapEquiv (ω : CΩ (V := V) n) : coupling n q (swapEquiv ω) = coupling n q ω :=
  coupling_swap ω.1 ω.2

/-- Row permutation of `W`: `(W, σ, W', σ') ↦ (W ∘ α, α^{-1} σ, W', σ')`. -/
def rowMap1 (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) : CΩ (V := V) n :=
  ((fun b => ω.1.1 (α b), fun i => α⁻¹ * ω.1.2 i), ω.2)

def rowEquiv1 (α : Equiv.Perm (Fin n)) : CΩ (V := V) n ≃ CΩ (V := V) n where
  toFun := rowMap1 α
  invFun := rowMap1 α⁻¹
  left_inv ω := by
    unfold rowMap1
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext b; simp
    · funext i; simp
  right_inv ω := by
    unfold rowMap1
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext b; simp
    · funext i; simp

lemma coupling_rowEquiv1 (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) :
    coupling n q (rowEquiv1 α ω) = coupling n q ω := by
  have e : rowEquiv1 α ω = swapEquiv (rowEquiv α (swapEquiv ω)) := rfl
  rw [e, coupling_swapEquiv, coupling_rowEquiv, coupling_swapEquiv]

lemma hist_Wp_eq {ω : CΩ (V := V) n} (h : 0 < coupling n q ω) : hist (Wp ω) = hist (Wc ω) := by
  have hs : shufOf n ω.1 = shufOf n ω.2 := by
    by_contra hne
    unfold coupling at h; rw [if_neg hne] at h; exact lt_irrefl 0 h
  have e1 := hist_shuffle ω.1.2 ω.1.1
  have e2 := hist_shuffle ω.2.2 ω.2.1
  unfold shufOf at hs
  rw [hs] at e1
  exact e2.symm.trans e1

variable [NeZero n]

/-- `E_Z D(q_Z ‖ R_Z) = ∑_i E[-log(c_{i,V'_i}/n)] - H(V' | Z)` (in nats). -/
lemma expect_kl_eq (hq : IsLaw q) :
    ∑ ω, coupling n q ω * klReal (qZ n q (Zc ω)) (RZ n (Zc ω)) =
      ∑ i, ∑ ω, coupling n q ω * -Real.log ((Zc ω i (Vp ω i) : ℝ) / n) - cent (coupling n q) Vp Zc := by
  have hc := isLaw_coupling n hq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold klReal qZ
  rw [tower_condP hc Vp Zc (fun v z => Real.log (pr (condP (coupling n q) Zc z) Vp v / RZ n z v))]
  have hpt : ∀ ω, 0 < coupling n q ω →
      Real.log (pr (condP (coupling n q) Zc (Zc ω)) Vp (Vp ω) / RZ n (Zc ω) (Vp ω)) =
        (-Real.log (pr (coupling n q) Zc (Zc ω)) -
          -Real.log (pr (coupling n q) (fun ω => (Vp ω, Zc ω)) (Vp ω, Zc ω))) +
        ∑ i, -Real.log ((Zc ω i (Vp ω i) : ℝ) / n) := by
    intro ω hω
    rw [pr_condP]
    have hp1 := pr_pos hc (fun ω => (Vp ω, Zc ω)) hω
    have hp2 := pr_pos hc Zc hω
    have hcnt : ∀ i, (0 : ℝ) < Zc ω i (Vp ω i) := by
      intro i
      have : Zc ω = hist (Wp ω) := (hist_Wp_eq hω).symm
      rw [this]
      unfold hist
      have h0 : 0 < (univ.filter fun a : Fin n => Wp ω a i = Vp ω i).card :=
        card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      exact_mod_cast h0
    have hR : 0 < RZ n (Zc ω) (Vp ω) := prod_pos fun i _ => div_pos (hcnt i) hnpos
    rw [Real.log_div (div_pos hp1 hp2).ne' hR.ne', Real.log_div hp1.ne' hp2.ne']
    unfold RZ
    rw [Real.log_prod fun i _ => (div_pos (hcnt i) hnpos).ne', sum_neg_distrib]
    ring
  rw [sum_congr_supp hc _ _ hpt]
  simp_rw [mul_add, mul_sub]
  rw [sum_add_distrib, sum_sub_distrib]
  unfold cent ent
  rw [sum_comm (f := fun i ω => coupling n q ω * -Real.log ((Zc ω i (Vp ω i) : ℝ) / n))]
  simp_rw [mul_sum]
  ring

/-- The swap symmetry: `(V', Z) =d (W^{(1)}, Z)`. -/
lemma cent_Vp_Zc (hq : IsLaw q) :
    cent (coupling n q) Vp Zc = cent (coupling n q) (fun ω => Wc ω 0) Zc := by
  have hc := isLaw_coupling n hq
  unfold cent
  have e1 : ent (coupling n q) (fun ω => (Vp ω, Zc ω)) =
      ent (coupling n q) (fun ω => (Wc ω 0, hist (Wp ω))) :=
    (ent_comp_equiv swapEquiv (coupling_swapEquiv (q := q))
      (fun ω : CΩ (V := V) n => (Vp ω, Zc ω))).symm
  have e2 : ent (coupling n q) Zc = ent (coupling n q) (fun ω => hist (Wp ω)) :=
    (ent_comp_equiv swapEquiv (coupling_swapEquiv (q := q)) Zc).symm
  have e3 : ent (coupling n q) (fun ω => (Wc ω 0, hist (Wp ω))) =
      ent (coupling n q) (fun ω => (Wc ω 0, Zc ω)) :=
    ent_congr_supp hc _ _ fun ω₁ ω₂ h₁ h₂ => by
      unfold Zc; rw [hist_Wp_eq h₁, hist_Wp_eq h₂]
  have e4 : ent (coupling n q) (fun ω => hist (Wp ω)) = ent (coupling n q) Zc :=
    ent_congr_supp hc _ _ fun ω₁ ω₂ h₁ h₂ => by
      unfold Zc; rw [hist_Wp_eq h₁, hist_Wp_eq h₂]
  rw [e1, e2, e3, e4]

lemma expect_Vp_Zc (hq : IsLaw q) (F : Word V → (∀ i, V i → ℕ) → ℝ) :
    ∑ ω, coupling n q ω * F (Vp ω) (Zc ω) = ∑ ω, coupling n q ω * F (Wc ω 0) (Zc ω) := by
  have hc := isLaw_coupling n hq
  rw [← Equiv.sum_comp swapEquiv (fun ω => coupling n q ω * F (Vp ω) (Zc ω))]
  simp_rw [coupling_swapEquiv]
  refine sum_congr_supp hc _ _ fun ω hω => ?_
  show F (Wc ω 0) (hist (Wp ω)) = F (Wc ω 0) (Zc ω)
  rw [hist_Wp_eq hω]; rfl

lemma Wc_rowEquiv1 (a : Fin n) (ω : CΩ (V := V) n) :
    Wc (rowEquiv1 (Equiv.swap 0 a) ω) 0 = Wc ω a := by
  show ω.1.1 (Equiv.swap 0 a 0) = ω.1.1 a
  rw [Equiv.swap_apply_left]

lemma Zc_rowEquiv1 (α : Equiv.Perm (Fin n)) (ω : CΩ (V := V) n) :
    Zc (rowEquiv1 α ω) = Zc ω := hist_rows α ω.1.1

/-- `H(W | Z) ≤ n H(W^{(1)} | Z)`. -/
lemma cent_Wc_le (hq : IsLaw q) :
    cent (coupling n q) Wc Zc ≤ (n : ℝ) * cent (coupling n q) (fun ω => Wc ω 0) Zc := by
  have hc := isLaw_coupling n hq
  rw [cent_chain hc Wc Zc]
  have hrow : ∀ a : Fin n, cent (coupling n q) (fun ω => Wc ω a) Zc =
      cent (coupling n q) (fun ω => Wc ω 0) Zc := by
    intro a
    unfold cent
    have e1 := ent_comp_equiv (rowEquiv1 (Equiv.swap 0 a)) (coupling_rowEquiv1 (q := q) (Equiv.swap 0 a))
      (fun ω : CΩ (V := V) n => (Wc ω 0, Zc ω))
    have e2 := ent_comp_equiv (rowEquiv1 (Equiv.swap 0 a)) (coupling_rowEquiv1 (q := q) (Equiv.swap 0 a)) Zc
    simp only [Wc_rowEquiv1, Zc_rowEquiv1] at e1 e2
    rw [e1]
  calc ∑ a : Fin n, cent (coupling n q) (fun ω => Wc ω a) (fun ω => (Zc ω, preRV Wc a.val ω))
      ≤ ∑ a : Fin n, cent (coupling n q) (fun ω => Wc ω a) Zc :=
        sum_le_sum fun a _ => cent_le_cent hc _ _ _
    _ = ∑ _a : Fin n, cent (coupling n q) (fun ω => Wc ω 0) Zc := sum_congr rfl fun a _ => hrow a
    _ = _ := by simp

lemma expect_row (hq : IsLaw q) (a : Fin n) (F : Word V → (∀ i, V i → ℕ) → ℝ) :
    ∑ ω, coupling n q ω * F (Wc ω a) (Zc ω) = ∑ ω, coupling n q ω * F (Wc ω 0) (Zc ω) := by
  rw [← Equiv.sum_comp (rowEquiv1 (Equiv.swap 0 a)) (fun ω => coupling n q ω * F (Wc ω 0) (Zc ω))]
  refine sum_congr rfl fun ω _ => ?_
  rw [coupling_rowEquiv1, Wc_rowEquiv1, Zc_rowEquiv1]


theorem shuffle_gain_ge_kl (hq : IsLaw q) :
    (n : ℝ) * ∑ ω, coupling n q ω * klReal (qZ n q (Zc ω)) (RZ n (Zc ω)) - n * l ≤
      ent (baseLaw n q) (shufOf n) - ent (baseLaw n q) (fun y => y.1) := by
  have hc := isLaw_coupling n hq
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set Wt : CΩ (V := V) n → Arr V n := fun ω => shufOf n ω.1 with hWt
  -- step 1
  have hS : ent (baseLaw n q) (shufOf n) = ent (coupling n q) Wt := (ent_coupling_fst hq (shufOf n)).symm
  have hW : ent (baseLaw n q) (fun y => y.1) = ent (coupling n q) Wc :=
    (ent_coupling_fst hq (fun y : Arr V n × Perms l n => y.1)).symm
  have hZt : ∀ ω, Zc ω = hist (Wt ω) := fun ω => (hist_shuffle ω.1.2 ω.1.1).symm
  have e1 : ent (coupling n q) Wt = cent (coupling n q) Wt Zc + ent (coupling n q) Zc := by
    unfold cent
    have : ent (coupling n q) Wt = ent (coupling n q) (fun ω => (Wt ω, Zc ω)) :=
      ent_congr hc _ _ fun ω₁ ω₂ => by
        constructor
        · intro h; rw [Prod.mk.injEq, hZt ω₁, hZt ω₂, h]; exact ⟨rfl, rfl⟩
        · intro h; exact (Prod.mk.injEq _ _ _ _ ▸ h).1
    rw [this]; ring
  have e2 : ent (coupling n q) Wc = cent (coupling n q) Wc Zc + ent (coupling n q) Zc := by
    unfold cent
    have : ent (coupling n q) Wc = ent (coupling n q) (fun ω => (Wc ω, Zc ω)) :=
      ent_congr hc _ _ fun ω₁ ω₂ => by
        constructor
        · intro h; rw [Prod.mk.injEq]; unfold Zc; rw [h]; exact ⟨rfl, rfl⟩
        · intro h; exact (Prod.mk.injEq _ _ _ _ ▸ h).1
    rw [this]; ring
  -- step 2
  have s2 : cent (coupling n q) Wt Wc ≤ cent (coupling n q) Wt Zc := cent_le_cent_fun hc Wt Wc hist
  -- step 3: counting bound
  have hA : ent (coupling n q) (fun ω => ω.1) = ent (coupling n q) Wc + l * Real.log (n.factorial : ℝ) := by
    have h1 := ent_coupling_fst hq (fun y : Arr V n × Perms l n => y)
    rw [h1, ent_baseLaw_id hq, ← hW]
  have hA2 : ent (coupling n q) (fun ω => ω.1) =
      ent (coupling n q) (fun ω => (ω.1.2, (Wt ω, Wc ω))) :=
    ent_congr hc _ _ fun ω₁ ω₂ => by
      constructor
      · intro h; rw [hWt]; simp only; unfold Wc; rw [h]
      · intro h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.2 h.1
  have hcount := cent_le_of_count hc (fun ω => ω.1.2) (fun ω => (Wt ω, Wc ω))
    (fun y => ∏ i, ∏ x, ((hist y.2 i x).factorial : ℝ))
    (fun y => univ.filter fun s : Perms l n => shuffle s y.2 = y.1)
    (fun y => card_fiber_le y.2 y.1)
    (fun ω _ => mem_filter.2 ⟨mem_univ _, rfl⟩)
  have hlogN : ∀ ω : CΩ (V := V) n, Real.log (∏ i, ∏ x, ((hist (Wc ω) i x).factorial : ℝ)) =
      ∑ i, ∑ x, Real.log ((hist (Wc ω) i x).factorial : ℝ) := by
    intro ω
    rw [Real.log_prod fun (i : Fin l) _ => (prod_pos fun (x : V i) _ => by positivity).ne']
    refine sum_congr rfl fun i _ => ?_
    rw [Real.log_prod fun x _ => by positivity]
  simp_rw [hlogN] at hcount
  have s3 : (l : ℝ) * Real.log (n.factorial : ℝ) -
      ∑ ω, coupling n q ω * ∑ i, ∑ x, Real.log ((hist (Wc ω) i x).factorial : ℝ) ≤
      cent (coupling n q) Wt Wc := by
    unfold cent at hcount ⊢
    linarith
  -- step 4: column bound, pointwise
  have s4 : ∀ ω : CΩ (V := V) n, ∑ i, (∑ a, -Real.log ((Zc ω i (Wc ω a i) : ℝ) / n)) - n * l ≤
      l * Real.log (n.factorial : ℝ) - ∑ i, ∑ x, Real.log ((hist (Wc ω) i x).factorial : ℝ) := by
    intro ω
    have hcol : ∀ i, (∑ a, -Real.log ((Zc ω i (Wc ω a i) : ℝ) / n)) - n ≤
        Real.log (n.factorial : ℝ) - ∑ x, Real.log ((hist (Wc ω) i x).factorial : ℝ) := by
      intro i
      rw [sum_rows_eq (Wc ω) i (fun x => -Real.log ((Zc ω i x : ℝ) / n))]
      exact column_bound (hist (Wc ω) i) (sum_hist (Wc ω) i) hn
    have := sum_le_sum fun (i : Fin l) (_ : i ∈ univ) => hcol i
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have s4' : ∑ ω, coupling n q ω * (∑ i, (∑ a, -Real.log ((Zc ω i (Wc ω a i) : ℝ) / n)) - n * l) ≤
      ∑ ω, coupling n q ω * (l * Real.log (n.factorial : ℝ) -
        ∑ i, ∑ x, Real.log ((hist (Wc ω) i x).factorial : ℝ)) :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (s4 ω) (hc.1 ω)
  -- step 4': row symmetry
  have hrows : ∑ ω, coupling n q ω * ∑ i, (∑ a, -Real.log ((Zc ω i (Wc ω a i) : ℝ) / n)) =
      (n : ℝ) * ∑ i, ∑ ω, coupling n q ω * -Real.log ((Zc ω i (Wc ω 0 i) : ℝ) / n) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    have : ∀ a : Fin n, ∑ ω, coupling n q ω * -Real.log ((Zc ω i (Wc ω a i) : ℝ) / n) =
        ∑ ω, coupling n q ω * -Real.log ((Zc ω i (Wc ω 0 i) : ℝ) / n) :=
      fun a => expect_row hq a (fun v z => -Real.log ((z i (v i) : ℝ) / n))
    rw [sum_congr rfl fun a _ => this a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  -- step 5, 6
  have s5 := cent_Wc_le hq (n := n)
  have hkl := expect_kl_eq hq (n := n)
  have hswap := cent_Vp_Zc hq (n := n)
  have hswapE : ∀ i, ∑ ω, coupling n q ω * -Real.log ((Zc ω i (Vp ω i) : ℝ) / n) =
      ∑ ω, coupling n q ω * -Real.log ((Zc ω i (Wc ω 0 i) : ℝ) / n) :=
    fun i => expect_Vp_Zc hq (fun v z => -Real.log ((z i (v i) : ℝ) / n))
  rw [sum_congr rfl fun i _ => hswapE i, hswap] at hkl
  have hsumc : ∀ c : ℝ, ∑ ω, coupling n q ω * c = c := fun c => by rw [← sum_mul, hc.2, one_mul]
  simp only [mul_sub, sum_sub_distrib, hsumc] at s4'
  rw [hrows] at s4'
  rw [hS, hW, e1, e2, hkl]
  nlinarith [s2, s3, s4', s5]

end Main

end LeanProofs.E142.ReplicaPermutation.Replica

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy Replica


theorem lemma_6_8_b_first :
    ∀ (l : ℕ) (V : Fin l → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (n : ℕ) [NeZero n],
      1 ≤ l → ∀ q : Word V → ℝ, IsLaw q → ∀ L : ℝ, 1 < L →
      eZ n q L - l / Real.log L ≤ gShuf n q L := by
  intro l V _ _ n _ _ q hq L hL
  have hQ : 0 < Real.log L := Real.log_pos hL
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have core := shuffle_gain_ge_kl hq (n := n)
  unfold eZ gShuf Entropy.expect
  have e : (∑ ω, coupling n q ω * klReal (qZ n q (Zc ω)) (RZ n (Zc ω))) / Real.log L - l / Real.log L =
      ((n : ℝ) * ∑ ω, coupling n q ω * klReal (qZ n q (Zc ω)) (RZ n (Zc ω)) - n * l) / n / Real.log L := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right core hnpos.le) hQ.le

/-- The bound `w_π ≤ n^{-d(π)} ≤ L^{-s d(π)}` of Lemma 6.8(b) (l.7518 and l.7690), for `n ≥ L^s`. -/
theorem wPi_bound {l : ℕ} (n : ℕ) [NeZero n] (L s : ℝ) (hL : 1 < L) (hs : L ^ s ≤ (n : ℝ))
    (π : Finpartition (Finset.univ : Finset (Fin l))) :
    wPi n π ≤ (n : ℝ) ^ (-defect π) ∧ (n : ℝ) ^ (-defect π) ≤ L ^ (-(s * defect π)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 ≤ defect π := by
    unfold defect; linarith [card_parts_le π]
  refine ⟨?_, ?_⟩
  · unfold wPi defect
    rw [neg_sub, Real.rpow_sub hnpos, Real.rpow_natCast, Real.rpow_natCast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.descFactorial_le_pow n _
  · have hLs : 0 < L ^ s := Real.rpow_pos_of_pos (by linarith) s
    have h1 := Real.rpow_le_rpow_of_nonpos hLs hs (neg_nonpos.2 hd)
    rw [← Real.rpow_mul (by linarith)] at h1
    rwa [show s * -defect π = -(s * defect π) by ring] at h1

end LeanProofs.E142.ReplicaPermutation
