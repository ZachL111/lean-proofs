import LeanProofs.E142.ReplicaPermutation.Lemma68b1

/-!
# Lemma 6.8(b): the conditional law of `j = τ(1)` given `(W, V')`, and `W ⊥ V' | Z`

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.7388-7481 (items 1 to 3 before Lemma 6.8).

* `pr_WVj_mul`: (sec6-cond-j), `P(W=w, V'=v', j=J) · ∏_i c_{i,v'_i} = P(W=w, V'=v') · 1{w_i^{(J_i)} = v'_i ∀ i}`.
  The paper reads it off the exact law (sec6-replica-law). Here it comes from a symmetry: replacing `σ_i` by
  `swap(J_i, J'_i) ∘ σ_i` in every column, when `w_i^{(J_i)} = w_i^{(J'_i)}`, preserves the coupling and `(W, W')`
  and moves `j` from `J` to `J'` (`jSwapEquiv`); so the law is constant on the product set
  `{J : w_i^{(J_i)} = v'_i}`, of size `∏_i c_{i,v'_i}`, and vanishes off it (`W' = τ(W)` on the support).
* `pr_WVPi_mul`: (sec6-cond-pi) in counting form,
  `P(W=w, V'=v', Π=π) · ∏_i c_{i,v'_i} = P(W=w, V'=v') · #{J : π(J) = π, w_i^{(J_i)} = v'_i ∀ i}`.
* `pr_WV_eq`: `P(W=w, V'=v') = q^{⊗n}(w) q_{Z(w)}(v')` on the support (the conditional independence of `W` and
  `V'` given `Z`, l.7653-7655). From the column-permutation map `(w, σ) ↦ (g(w), g^{-1}σ)` (`colEquiv`), which
  preserves `W̃` and multiplies the coupling by `q^{⊗n}(g w)/q^{⊗n}(w)`, and the transitivity of column
  permutations on a histogram class (`exists_shuffle_of_hist`, from Mathlib's `Equiv.ofFiberEquiv`).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

section General

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
variable {β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- A measure-preserving bijection that maps the event `X = b` onto the event `X = b'`. -/
lemma pr_eq_of_equiv (e : Ω ≃ Ω) (he : ∀ ω, P (e ω) = P ω) (X : Ω → β) (b b' : β)
    (h : ∀ ω, X (e ω) = b' ↔ X ω = b) : pr P X b' = pr P X b := by
  unfold pr
  rw [sum_filter, sum_filter, ← Equiv.sum_comp e (fun ω => if X ω = b' then P ω else 0)]
  refine sum_congr rfl fun ω _ => ?_
  simp only [h ω, he]

/-- Marginal of a pair, summed over a finite second coordinate. -/
lemma sum_pr_pair_univ [Fintype γ] (X : Ω → β) (Y : Ω → γ) (x : β) :
    ∑ y, pr P (fun ω => (X ω, Y ω)) (x, y) = pr P X x := by
  rw [← sum_pr_pair' (P := P) X Y x]
  refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
  unfold pr
  refine sum_eq_zero fun ω hω => ?_
  exact absurd (mem_image.2 ⟨ω, mem_univ ω, (Prod.mk.inj (mem_filter.1 hω).2).2⟩) hy

/-- The law of `(X, f(Y))` from that of `(X, Y)`. -/
lemma pr_pair_comp [Fintype γ] (X : Ω → β) (Y : Ω → γ) (f : γ → δ) (x : β) (z : δ) :
    pr P (fun ω => (X ω, f (Y ω))) (x, z) = ∑ y ∈ univ.filter (fun y => f y = z),
      pr P (fun ω => (X ω, Y ω)) (x, y) := by
  unfold pr
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => (X ω, f (Y ω)) = (x, z)) (g := Y)
    (t := univ.filter fun y => f y = z) (fun ω hω => by
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω ⊢; exact hω.2)]
  refine sum_congr rfl fun y hy => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hy ⊢
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2, hy]⟩, h2⟩

/-- The law of `f(X)` as a sum of the law of `X` over the fibre of `f`. -/
lemma pr_comp_sum [Fintype β] (X : Ω → β) (f : β → δ) (z : δ) :
    pr P (fun ω => f (X ω)) z = ∑ x ∈ univ.filter (fun x => f x = z), pr P X x := by
  unfold pr
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => f (X ω) = z) (g := X)
    (t := univ.filter fun x => f x = z) (fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact hω)]
  refine sum_congr rfl fun x hx => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨by rw [h, hx], h⟩

/-- The law of `(Y, f(X))` as a sum of the law of `(X, Y)` over the fibre of `f`. -/
lemma pr_pair_comp' [Fintype β] (X : Ω → β) (Y : Ω → γ) (f : β → δ) (y : γ) (z : δ) :
    pr P (fun ω => (Y ω, f (X ω))) (y, z) = ∑ x ∈ univ.filter (fun x => f x = z),
      pr P (fun ω => (X ω, Y ω)) (x, y) := by
  rw [pr_pair_comp Y X f y z]
  exact sum_congr rfl fun x _ => pr_pair_swap Y X y x

end General

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {n : ℕ} {q : Word V → ℝ}

section Support

lemma shufOf_eq_of_pos {ω : CΩ (V := V) n} (h : 0 < coupling n q ω) : shufOf n ω.1 = shufOf n ω.2 := by
  by_contra hne
  unfold coupling at h; rw [if_neg hne] at h; exact lt_irrefl 0 h

/-- On the support, `W' = τ(W)` (l.7388-7392). -/
lemma Wp_eq_tau {ω : CΩ (V := V) n} (h : 0 < coupling n q ω) (a : Fin n) (i : Fin l) :
    Wp ω a i = Wc ω (tau ω i a) i := by
  have hs := congrFun (congrFun (shufOf_eq_of_pos h) ((ω.2.2 i)⁻¹ a)) i
  simp only [shufOf, shuffle] at hs
  simp only [Wp, Wc, tau, Equiv.Perm.mul_apply]
  rw [hs]
  simp

lemma Vp_eq_jRow [NeZero n] {ω : CΩ (V := V) n} (h : 0 < coupling n q ω) (i : Fin l) :
    Vp ω i = Wc ω (jRow ω i) i := Wp_eq_tau h 0 i

lemma coupling_congr_fst {y₁ y : Arr V n × Perms l n} (y' : Arr V n × Perms l n)
    (hs : shufOf n y₁ = shufOf n y) (hb : baseLaw n q y₁ = baseLaw n q y) :
    coupling n q (y₁, y') = coupling n q (y, y') := by
  unfold coupling; simp only; rw [hs, hb]

lemma pr_coupling_Wc (hq : IsLaw q) (w : Arr V n) : pr (coupling n q) Wc w = iidLaw q w := by
  have := pr_coupling_fst hq (fun y : Arr V n × Perms l n => y.1) w
  rw [pr_baseLaw_fst] at this
  exact this

end Support

section JSwap

/-- Left multiplication of `σ_i` by `swap(J_i, J'_i)` in every column, when `W` takes the same value at rows
`J_i` and `J'_i` of every column `i`; the identity otherwise. -/
def jSwapMap (J J' : Fin l → Fin n) (ω : CΩ (V := V) n) : CΩ (V := V) n :=
  if ∀ i, Wc ω (J i) i = Wc ω (J' i) i then
    ((ω.1.1, fun i => Equiv.swap (J i) (J' i) * ω.1.2 i), ω.2) else ω

lemma jSwapMap_pos {J J' : Fin l → Fin n} {ω : CΩ (V := V) n} (h : ∀ i, Wc ω (J i) i = Wc ω (J' i) i) :
    jSwapMap J J' ω = ((ω.1.1, fun i => Equiv.swap (J i) (J' i) * ω.1.2 i), ω.2) := if_pos h

lemma jSwapMap_neg {J J' : Fin l → Fin n} {ω : CΩ (V := V) n} (h : ¬ ∀ i, Wc ω (J i) i = Wc ω (J' i) i) :
    jSwapMap J J' ω = ω := if_neg h

lemma Wc_jSwapMap (J J' : Fin l → Fin n) (ω : CΩ (V := V) n) : Wc (jSwapMap J J' ω) = Wc ω := by
  by_cases h : ∀ i, Wc ω (J i) i = Wc ω (J' i) i
  · rw [jSwapMap_pos h]; rfl
  · rw [jSwapMap_neg h]

lemma snd_jSwapMap (J J' : Fin l → Fin n) (ω : CΩ (V := V) n) : (jSwapMap J J' ω).2 = ω.2 := by
  by_cases h : ∀ i, Wc ω (J i) i = Wc ω (J' i) i
  · rw [jSwapMap_pos h]
  · rw [jSwapMap_neg h]

lemma jSwapMap_invol (J J' : Fin l → Fin n) (ω : CΩ (V := V) n) :
    jSwapMap J J' (jSwapMap J J' ω) = ω := by
  by_cases h : ∀ i, Wc ω (J i) i = Wc ω (J' i) i
  · have h' : ∀ i, Wc (jSwapMap J J' ω) (J i) i = Wc (jSwapMap J J' ω) (J' i) i := by
      rw [Wc_jSwapMap]; exact h
    rw [jSwapMap_pos h']
    rw [jSwapMap_pos h]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    exact Equiv.swap_mul_self_mul _ _ _
  · rw [jSwapMap_neg h, jSwapMap_neg h]

/-- `jSwapMap J J'` as a bijection (an involution). -/
def jSwapEquiv (J J' : Fin l → Fin n) : CΩ (V := V) n ≃ CΩ (V := V) n where
  toFun := jSwapMap J J'
  invFun := jSwapMap J J'
  left_inv := jSwapMap_invol J J'
  right_inv := jSwapMap_invol J J'

lemma coupling_jSwap (J J' : Fin l → Fin n) (ω : CΩ (V := V) n) :
    coupling n q (jSwapEquiv J J' ω) = coupling n q ω := by
  show coupling n q (jSwapMap J J' ω) = coupling n q ω
  by_cases h : ∀ i, Wc ω (J i) i = Wc ω (J' i) i
  · rw [jSwapMap_pos h]
    refine coupling_congr_fst ω.2 ?_ rfl
    funext a i
    simp only [shufOf, shuffle, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact (h i).symm
    · rw [h2]; exact h i
    · rfl
  · rw [jSwapMap_neg h]

lemma jRow_jSwapMap [NeZero n] {J J' : Fin l → Fin n} {ω : CΩ (V := V) n}
    (h : ∀ i, Wc ω (J i) i = Wc ω (J' i) i) (i : Fin l) :
    jRow (jSwapMap J J' ω) i = Equiv.swap (J i) (J' i) (jRow ω i) := by
  rw [jSwapMap_pos h]
  simp [jRow, tau, Equiv.Perm.mul_apply]

variable [NeZero n]

/-- `(W, V', j)` as one variable. -/
def wvj (ω : CΩ (V := V) n) : (Arr V n × Word V) × (Fin l → Fin n) := ((Wc ω, Vp ω), jRow ω)

/-- The law of `(W, V', j)` is constant on the product set `{J : w_i^{(J_i)} = v'_i}`. -/
lemma pr_wvj_eq (w : Arr V n) (v' : Word V) {J J' : Fin l → Fin n}
    (hJ : ∀ i, w (J i) i = v' i) (hJ' : ∀ i, w (J' i) i = v' i) :
    pr (coupling n q) wvj ((w, v'), J') = pr (coupling n q) wvj ((w, v'), J) := by
  refine pr_eq_of_equiv (jSwapEquiv J J') (coupling_jSwap J J') _ _ _ fun ω => ?_
  have hW : Wc (jSwapEquiv J J' ω) = Wc ω := Wc_jSwapMap J J' ω
  have hV : Vp (jSwapEquiv J J' ω) = Vp ω := by
    show (jSwapMap J J' ω).2.1 0 = ω.2.1 0
    rw [snd_jSwapMap]
  simp only [wvj, Prod.mk.injEq, hW, hV]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    subst h1
    have hc : ∀ i, Wc ω (J i) i = Wc ω (J' i) i := fun i => (hJ i).trans (hJ' i).symm
    refine ⟨⟨rfl, h2⟩, funext fun i => ?_⟩
    have := congrFun h3 i
    have e : jRow (jSwapEquiv J J' ω) i = Equiv.swap (J i) (J' i) (jRow ω i) := jRow_jSwapMap hc i
    rw [e, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at this
    exact this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    subst h1
    have hc : ∀ i, Wc ω (J i) i = Wc ω (J' i) i := fun i => (hJ i).trans (hJ' i).symm
    refine ⟨⟨rfl, h2⟩, funext fun i => ?_⟩
    have e : jRow (jSwapEquiv J J' ω) i = Equiv.swap (J i) (J' i) (jRow ω i) := jRow_jSwapMap hc i
    rw [e, h3]
    exact Equiv.swap_apply_left _ _

lemma pr_wvj_zero (hq : IsLaw q) (w : Arr V n) (v' : Word V) {J : Fin l → Fin n}
    (hJ : ¬ ∀ i, w (J i) i = v' i) : pr (coupling n q) wvj ((w, v'), J) = 0 := by
  have hc := isLaw_coupling n hq
  unfold pr
  refine sum_eq_zero fun ω hω => ?_
  rcases (hc.1 ω).lt_or_eq with hpos | h0
  · exfalso
    apply hJ
    have hx := (mem_filter.1 hω).2
    simp only [wvj, Prod.mk.injEq] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    intro i
    rw [← h1, ← h2, ← h3]
    exact (Vp_eq_jRow hpos i).symm
  · exact h0.symm

/-- The product set `{J : w_i^{(J_i)} = v'_i ∀ i}`. -/
def jSet (w : Arr V n) (v' : Word V) : Finset (Fin l → Fin n) :=
  Fintype.piFinset fun i => univ.filter fun b => w b i = v' i

lemma mem_jSet {w : Arr V n} {v' : Word V} {J : Fin l → Fin n} :
    J ∈ jSet w v' ↔ ∀ i, w (J i) i = v' i := by
  simp [jSet, Fintype.mem_piFinset]

/-- `C(w, v') = ∏_i c_{i, v'_i}`. -/
def cProd (w : Arr V n) (v' : Word V) : ℝ := ∏ i, (hist w i (v' i) : ℝ)

lemma card_jSet (w : Arr V n) (v' : Word V) : ((jSet w v').card : ℝ) = cProd w v' := by
  unfold jSet cProd
  rw [Fintype.card_piFinset]
  push_cast
  rfl

/-- (sec6-cond-j): `P(W=w, V'=v', j=J) · ∏_i c_{i,v'_i} = P(W=w, V'=v') · 1{w_i^{(J_i)} = v'_i ∀ i}`. -/
theorem pr_wvj_mul (hq : IsLaw q) (w : Arr V n) (v' : Word V) (J : Fin l → Fin n) :
    pr (coupling n q) wvj ((w, v'), J) * cProd w v' =
      pr (coupling n q) (fun ω => (Wc ω, Vp ω)) (w, v') * (if J ∈ jSet w v' then 1 else 0) := by
  have hsum : pr (coupling n q) (fun ω => (Wc ω, Vp ω)) (w, v') =
      ∑ J' ∈ jSet w v', pr (coupling n q) wvj ((w, v'), J') := by
    rw [← sum_pr_pair_univ (P := coupling n q) (fun ω => (Wc ω, Vp ω)) jRow (w, v')]
    refine (sum_subset (subset_univ _) fun J' _ hJ' => ?_).symm
    exact pr_wvj_zero hq w v' (fun h => hJ' (mem_jSet.2 h))
  by_cases hJ : J ∈ jSet w v'
  · rw [if_pos hJ, mul_one, hsum, ← card_jSet, sum_congr rfl fun J' hJ' =>
      pr_wvj_eq w v' (mem_jSet.1 hJ) (mem_jSet.1 hJ'), sum_const, nsmul_eq_mul, mul_comm]
  · rw [if_neg hJ, mul_zero, pr_wvj_zero hq w v' (fun h => hJ (mem_jSet.2 h)), zero_mul]

/-- `cnt(w, v', π) = #{J : π(J) = π, w_i^{(J_i)} = v'_i ∀ i}`. -/
def cntPi (w : Arr V n) (v' : Word V) (π : Finpartition (univ : Finset (Fin l))) : ℕ :=
  ((jSet w v').filter fun J => partOfTuple J = π).card

/-- (sec6-cond-pi) in counting form:
`P(W=w, V'=v', Π=π) · ∏_i c_{i,v'_i} = P(W=w, V'=v') · #{J : π(J) = π, w_i^{(J_i)} = v'_i ∀ i}`. -/
theorem pr_wvPi_mul (hq : IsLaw q) (w : Arr V n) (v' : Word V) (π : Finpartition (univ : Finset (Fin l))) :
    pr (coupling n q) (fun ω => ((Wc ω, Vp ω), partOf ω)) ((w, v'), π) * cProd w v' =
      pr (coupling n q) (fun ω => (Wc ω, Vp ω)) (w, v') * cntPi w v' π := by
  have e : pr (coupling n q) (fun ω => ((Wc ω, Vp ω), partOf ω)) ((w, v'), π) =
      ∑ J ∈ univ.filter (fun J => partOfTuple J = π), pr (coupling n q) wvj ((w, v'), J) :=
    pr_pair_comp (fun ω => (Wc ω, Vp ω)) jRow partOfTuple (w, v') π
  rw [e, sum_mul, sum_congr rfl fun J _ => pr_wvj_mul hq w v' J, ← mul_sum, sum_boole, cntPi]
  have hset : (univ.filter (fun J => partOfTuple J = π)).filter (fun J => J ∈ jSet w v') =
      (jSet w v').filter (fun J => partOfTuple J = π) := by
    ext J; simp [and_comm]
  rw [hset]

end JSwap

section Col

/-- `shuffle g (shuffle h w) = shuffle (h g) w`. -/
lemma shuffle_shuffle (g h : Perms l n) (w : Arr V n) :
    shuffle g (shuffle h w) = shuffle (fun i => h i * g i) w := rfl

/-- The column-permutation map `(W, σ, W', σ') ↦ (g(W), g^{-1}σ, W', σ')`. -/
def colMap (g : Perms l n) (ω : CΩ (V := V) n) : CΩ (V := V) n :=
  ((shuffle g ω.1.1, fun i => (g i)⁻¹ * ω.1.2 i), ω.2)

lemma colMap_colMap_inv (g : Perms l n) (ω : CΩ (V := V) n) :
    colMap (fun i => (g i)⁻¹) (colMap g ω) = ω := by
  unfold colMap
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · simp only [shuffle_shuffle]; funext a i; simp [shuffle]
  · funext i; simp

lemma colMap_inv_colMap (g : Perms l n) (ω : CΩ (V := V) n) :
    colMap g (colMap (fun i => (g i)⁻¹) ω) = ω := by
  have := colMap_colMap_inv (fun i => (g i)⁻¹) ω
  simpa using this

/-- `colMap g` as a bijection. -/
def colEquiv (g : Perms l n) : CΩ (V := V) n ≃ CΩ (V := V) n where
  toFun := colMap g
  invFun := colMap fun i => (g i)⁻¹
  left_inv := colMap_colMap_inv g
  right_inv := colMap_inv_colMap g

lemma coupling_colMap (g : Perms l n) (ω : CΩ (V := V) n) :
    coupling n q (colMap g ω) * iidLaw q (Wc ω) = coupling n q ω * iidLaw q (shuffle g (Wc ω)) := by
  have hs : shufOf n (colMap g ω).1 = shufOf n ω.1 := by
    funext a i; simp [shufOf, shuffle, colMap, Equiv.Perm.mul_apply]
  have h2 : (colMap g ω).2 = ω.2 := rfl
  unfold coupling
  rw [hs, h2]
  split_ifs with h
  · simp only [colMap, baseLaw, Wc]
    ring
  · ring

lemma shuffle_injective (g : Perms l n) : Function.Injective (shuffle (V := V) g) := by
  intro w₁ w₂ h
  have e1 : shuffle (fun i => (g i)⁻¹) (shuffle g w₁) = w₁ := by
    rw [shuffle_shuffle]; funext a i; simp [shuffle]
  have e2 : shuffle (fun i => (g i)⁻¹) (shuffle g w₂) = w₂ := by
    rw [shuffle_shuffle]; funext a i; simp [shuffle]
  rw [← e1, ← e2, h]

variable [NeZero n]

lemma pr_WV_shuffle (w : Arr V n) (v' : Word V) (g : Perms l n) :
    pr (coupling n q) (fun ω => (Wc ω, Vp ω)) (shuffle g w, v') * iidLaw q w =
      pr (coupling n q) (fun ω => (Wc ω, Vp ω)) (w, v') * iidLaw q (shuffle g w) := by
  unfold pr
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [← Equiv.sum_comp (colEquiv g)]
  refine sum_congr rfl fun ω _ => ?_
  have hW : Wc (colEquiv g ω) = shuffle g (Wc ω) := rfl
  have hV : Vp (colEquiv g ω) = Vp ω := rfl
  simp only [hW, hV, Prod.mk.injEq, (shuffle_injective g).eq_iff]
  by_cases h : Wc ω = w ∧ Vp ω = v'
  · rw [if_pos h, if_pos h]
    have := coupling_colMap (q := q) g ω
    rw [h.1] at this
    exact this
  · rw [if_neg h, if_neg h]

/-- Column permutations act transitively on a histogram class. -/
lemma exists_shuffle_of_hist {w w₁ : Arr V n} (h : hist w₁ = hist w) : ∃ g : Perms l n, shuffle g w = w₁ := by
  classical
  have hcol : ∀ i, ∃ e : Equiv.Perm (Fin n), ∀ a, w (e a) i = w₁ a i := by
    intro i
    have hc : ∀ x : V i, Fintype.card {a // w₁ a i = x} = Fintype.card {b // w b i = x} := by
      intro x
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun (congrFun h i) x
    exact ⟨Equiv.ofFiberEquiv (f := fun a => w₁ a i) (g := fun b => w b i)
      (fun x => Fintype.equivOfCardEq (hc x)), fun a => Equiv.ofFiberEquiv_map (f := fun a => w₁ a i)
        (g := fun b => w b i) (fun x => Fintype.equivOfCardEq (hc x)) a⟩
  choose g hg using hcol
  exact ⟨g, funext fun a => funext fun i => hg i a⟩

/-- `P(W=w, V'=v') P(Z=Z(w)) = q^{⊗n}(w) P(V'=v', Z=Z(w))`. -/
theorem pr_WV_mul (hq : IsLaw q) (w : Arr V n) (v' : Word V) :
    pr (coupling n q) (fun ω => (Wc ω, Vp ω)) (w, v') * pr (coupling n q) Zc (hist w) =
      iidLaw q w * pr (coupling n q) (fun ω => (Vp ω, Zc ω)) (v', hist w) := by
  have hZ : pr (coupling n q) Zc (hist w) =
      ∑ w₁ ∈ (univ : Finset (Arr V n)).filter (fun w₁ => hist w₁ = hist w), iidLaw q w₁ := by
    show pr (coupling n q) (fun ω => hist (Wc ω)) (hist w) = _
    rw [pr_comp_sum Wc hist (hist w)]
    exact sum_congr rfl fun w₁ _ => pr_coupling_Wc hq w₁
  have hVZ : pr (coupling n q) (fun ω => (Vp ω, Zc ω)) (v', hist w) =
      ∑ w₁ ∈ (univ : Finset (Arr V n)).filter (fun w₁ => hist w₁ = hist w),
        pr (coupling n q) (fun ω => (Wc ω, Vp ω)) (w₁, v') :=
    pr_pair_comp' Wc Vp hist v' (hist w)
  rw [hZ, hVZ, mul_sum, mul_sum]
  refine sum_congr rfl fun w₁ hw₁ => ?_
  obtain ⟨g, rfl⟩ := exists_shuffle_of_hist (mem_filter.1 hw₁).2
  rw [mul_comm (iidLaw q w), pr_WV_shuffle]

/-- On the support, `P(W = W, V' = V') = q^{⊗n}(W) q_Z(V')`. -/
theorem pr_WV_eq (hq : IsLaw q) {ω : CΩ (V := V) n} (h : 0 < coupling n q ω) :
    pr (coupling n q) (fun ω => (Wc ω, Vp ω)) (Wc ω, Vp ω) = iidLaw q (Wc ω) * qZ n q (Zc ω) (Vp ω) := by
  have hc := isLaw_coupling n hq
  have hZ := pr_pos hc Zc h
  have := pr_WV_mul hq (Wc ω) (Vp ω)
  unfold qZ
  rw [pr_condP]
  have e : Zc ω = hist (Wc ω) := rfl
  rw [e] at hZ ⊢
  field_simp
  linarith

end Col

end LeanProofs.E142.ReplicaPermutation.Replica
