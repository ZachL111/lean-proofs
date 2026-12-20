import LeanProofs.E142.ReplicaPermutation.Lemma68b2
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Lemma 6.8(b): counting tuples, the block-product marginal, and conditional laws

Paper: erdos-142 commit `1d79401`, `replica-permutation/main.tex`, l.7456-7481 and l.7656-7690.

* `card_partTuples`: the tuples `J ∈ [n]^l` inducing a partition `π` number `(n)_{|π|}` (they correspond to
  injective maps from the blocks of `π` to `[n]`; Mathlib `Fintype.card_embedding_eq`), l.7464-7468.
* `sum_iid_cntPi`: `∑_w q^{⊗n}(w) cnt(w, v', π) = (n)_{|π|} ∏_{D ∈ π} q_D(v'_D)`: the `v'`-marginal of
  `Q_π(w, v') = P(W = w) R_π(v'; w)` is the block-product law `R_π(v')` (l.7671-7681).
* `cent_le_cgibbs`: the conditional Gibbs bound `H(X | Y) ≤ E[-log h(X, Y)]` for every kernel `h` with
  `∑_x h(x, y) ≤ 1`; it replaces the data-processing inequality of l.7683-7687.
* `sum_pr_ent_condP`, `sum_pr_mul_condP`, `ent_add_klReal`: averaging over the conditional laws given `Π`.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation.Replica

open LeanProofs.Entropy

section Partitions

variable {l n : ℕ}

lemma mem_part_partOfTuple (J : Fin l → Fin n) (i k : Fin l) : k ∈ (partOfTuple J).part i ↔ J i = J k := by
  have : DecidableRel (Setoid.ker J).r := fun a b => inferInstanceAs (Decidable (J a = J b))
  unfold partOfTuple
  convert Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker J) (a := i) (b := k)
  exact Iff.rfl

lemma finpartition_eq_of_part {π π' : Finpartition (univ : Finset (Fin l))} (h : ∀ i, π.part i = π'.part i) :
    π = π' := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 (π.ne_bot hp)
    rw [← π.part_eq_of_mem hp ha, h]; exact part_mem' π' a
  · intro hp
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 (π'.ne_bot hp)
    rw [← π'.part_eq_of_mem hp ha, ← h]; exact part_mem' π a

/-- A representative of a block. -/
noncomputable def repOf (π : Finpartition (univ : Finset (Fin l))) (D : π.parts) : Fin l :=
  D.1.min' (Finset.nonempty_iff_ne_empty.2 (π.ne_bot D.2))

lemma repOf_mem (π : Finpartition (univ : Finset (Fin l))) (D : π.parts) : repOf π D ∈ D.1 := min'_mem _ _

lemma part_repOf (π : Finpartition (univ : Finset (Fin l))) (D : π.parts) : π.part (repOf π D) = D.1 :=
  π.part_eq_of_mem D.2 (repOf_mem π D)

/-- Tuples inducing `π` are injective maps from the blocks of `π` to `[n]`. -/
noncomputable def tupleEquiv (π : Finpartition (univ : Finset (Fin l))) :
    {J : Fin l → Fin n // partOfTuple J = π} ≃ (π.parts ↪ Fin n) where
  toFun J := ⟨fun D => J.1 (repOf π D), by
    intro D D' h
    have h1 := (mem_part_partOfTuple J.1 (repOf π D) (repOf π D')).2 h
    rw [J.2] at h1
    rw [mem_part_iff', part_repOf, part_repOf] at h1
    exact Subtype.ext h1.symm⟩
  invFun e := ⟨fun i => e ⟨π.part i, part_mem' π i⟩, by
    refine finpartition_eq_of_part fun i => ?_
    ext k
    rw [mem_part_partOfTuple, mem_part_iff', e.injective.eq_iff, Subtype.mk.injEq, eq_comm]⟩
  left_inv J := by
    refine Subtype.ext (funext fun i => ?_)
    show J.1 (repOf π ⟨π.part i, part_mem' π i⟩) = J.1 i
    have h : repOf π ⟨π.part i, part_mem' π i⟩ ∈ (partOfTuple J.1).part i := by
      rw [J.2]; exact repOf_mem π _
    exact ((mem_part_partOfTuple J.1 i _).1 h).symm
  right_inv e := by
    refine DFunLike.ext _ _ fun D => ?_
    show e ⟨π.part (repOf π D), _⟩ = e D
    congr 1
    exact Subtype.ext (part_repOf π D)

/-- The tuples `J ∈ [n]^l` with `π(J) = π` number `(n)_{|π|}` (l.7464-7468). -/
theorem card_partTuples (π : Finpartition (univ : Finset (Fin l))) :
    (univ.filter fun J : Fin l → Fin n => partOfTuple J = π).card = n.descFactorial π.parts.card := by
  rw [← Fintype.card_subtype, Fintype.card_congr (tupleEquiv π), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_coe]

end Partitions

section Block

variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {n : ℕ} [NeZero n] {q : Word V → ℝ}

lemma margD_nonneg (hq : IsLaw q) (D : Finset (Fin l)) (u : ∀ i : D, V i) : 0 ≤ margD q D u :=
  sum_nonneg fun v _ => hq.1 v

lemma le_margD (hq : IsLaw q) (D : Finset (Fin l)) (v : Word V) : q v ≤ margD q D (restrict D v) :=
  single_le_sum (f := q) (fun v _ => hq.1 v) (mem_filter.2 ⟨mem_univ v, rfl⟩)

/-- `margD` written as a sum with an indicator. -/
lemma margD_eq_sum (D : Finset (Fin l)) (v' : Word V) :
    margD q D (restrict D v') = ∑ v, q v * (if ∀ i ∈ D, v i = v' i then 1 else 0) := by
  unfold margD
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_ite, mul_one, mul_zero]
  refine if_congr ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩ rfl rfl

/-- For a tuple `J` inducing `π`: `P_{q^{⊗n}}(W_i^{(J_i)} = v'_i ∀ i) = ∏_{D ∈ π} q_D(v'_D)` (rows of `W` are
independent and distinct blocks use distinct rows). -/
theorem sum_iid_ind (hq : IsLaw q) (J : Fin l → Fin n) (v' : Word V) :
    ∑ w : Arr V n, iidLaw q w * (if J ∈ jSet w v' then 1 else 0) =
      ∏ D ∈ (partOfTuple J).parts, margD q D (restrict D v') := by
  set G : Fin n → ℝ := fun a => ∑ v, q v * (if ∀ i, J i = a → v i = v' i then 1 else 0) with hG
  have h1 : ∀ w : Arr V n, iidLaw q w * (if J ∈ jSet w v' then (1 : ℝ) else 0) =
      ∏ a, (q (w a) * (if ∀ i, J i = a → w a i = v' i then 1 else 0)) := by
    intro w
    by_cases hJ : J ∈ jSet w v'
    · rw [if_pos hJ, mul_one]
      unfold iidLaw
      refine prod_congr rfl fun a _ => ?_
      rw [if_pos, mul_one]
      intro i hi; rw [← hi]; exact mem_jSet.1 hJ i
    · rw [if_neg hJ, mul_zero]
      rw [mem_jSet] at hJ
      simp only [not_forall] at hJ
      obtain ⟨i, hi⟩ := hJ
      refine (prod_eq_zero (mem_univ (J i)) ?_).symm
      rw [if_neg, mul_zero]
      intro h; exact hi (h i rfl)
  simp_rw [h1]
  rw [← Fintype.prod_sum (f := fun a v => q v * (if ∀ i, J i = a → v i = v' i then 1 else 0))]
  change ∏ a, G a = _
  have h2 : ∏ a, G a = ∏ a ∈ univ.image J, G a := by
    refine (prod_subset (subset_univ _) fun a _ ha => ?_).symm
    have : ∀ v : Word V, (if ∀ i, J i = a → v i = v' i then (1 : ℝ) else 0) = 1 := by
      intro v
      rw [if_pos]
      intro i hi
      exact absurd (mem_image.2 ⟨i, mem_univ i, hi⟩) ha
    simp only [hG, this, mul_one, hq.2]
  have h3 : (partOfTuple J).parts = (univ.image J).image (fun a => univ.filter fun k => J k = a) := by
    rw [← image_part, image_image]
    refine image_congr fun i _ => ?_
    ext k
    simp only [Function.comp, mem_filter, mem_univ, true_and, mem_part_partOfTuple]
    exact eq_comm
  have hinj : Set.InjOn (fun a => univ.filter fun k => J k = a) (univ.image J : Finset (Fin n)) := by
    intro a ha a' _ h
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    have : i ∈ univ.filter fun k => J k = J i := mem_filter.2 ⟨mem_univ i, rfl⟩
    simp only at h
    rw [h] at this
    exact (mem_filter.1 this).2
  rw [h2, h3, prod_image hinj]
  refine prod_congr rfl fun a _ => ?_
  rw [margD_eq_sum]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine if_congr ?_ rfl rfl
  simp only [mem_filter, mem_univ, true_and]

/-- `cnt(w, v', π)` as a sum of indicators. -/
lemma cntPi_eq_sum (w : Arr V n) (v' : Word V) (π : Finpartition (univ : Finset (Fin l))) :
    (cntPi w v' π : ℝ) = ∑ J ∈ univ.filter (fun J => partOfTuple J = π), (if J ∈ jSet w v' then 1 else 0) := by
  rw [sum_boole]
  have hset : (univ.filter (fun J => partOfTuple J = π)).filter (fun J => J ∈ jSet w v') =
      (jSet w v').filter (fun J => partOfTuple J = π) := by
    ext J; simp [and_comm]
  rw [hset]; rfl

/-- The block-product law `R_π(v') = ∏_{D ∈ π} q_D(v'_D)`. -/
noncomputable def blockProd (q : Word V → ℝ) (π : Finpartition (univ : Finset (Fin l))) (v' : Word V) : ℝ :=
  ∏ D ∈ π.parts, margD q D (restrict D v')

/-- `∑_w q^{⊗n}(w) cnt(w, v', π) = (n)_{|π|} R_π(v')` (l.7671-7681). -/
theorem sum_iid_cntPi (hq : IsLaw q) (v' : Word V) (π : Finpartition (univ : Finset (Fin l))) :
    ∑ w : Arr V n, iidLaw q w * (cntPi w v' π : ℝ) = (n.descFactorial π.parts.card : ℝ) * blockProd q π v' := by
  simp_rw [cntPi_eq_sum, mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun J hJ => by
    rw [sum_iid_ind hq J v', (mem_filter.1 hJ).2]]
  rw [sum_const, nsmul_eq_mul, card_partTuples]
  rfl

end Block

section CondGibbs

set_option linter.unusedSectionVars false

variable {Ω : Type*} [Fintype Ω] {P : Ω → ℝ}
variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- The conditional Gibbs bound: `H(X | Y) ≤ E[-log h(X, Y)]` for every nonnegative kernel `h` with
`∑_x h(x, y) ≤ 1` for all `y` that is positive on the support. -/
theorem cent_le_cgibbs [Fintype β] (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) (h : β → γ → ℝ)
    (h0 : ∀ x y, 0 ≤ h x y) (hpos : ∀ ω, 0 < P ω → 0 < h (X ω) (Y ω)) (hsum : ∀ y, ∑ x, h x y ≤ 1) :
    cent P X Y ≤ ∑ ω, P ω * -Real.log (h (X ω) (Y ω)) := by
  set g : β × γ → ℝ := fun t => h t.1 t.2 * pr P Y t.2 with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => mul_nonneg (h0 _ _) (pr_nonneg hP Y _)
  have hgpos : ∀ ω, 0 < P ω → 0 < g (X ω, Y ω) := fun ω hω => mul_pos (hpos ω hω) (pr_pos hP Y hω)
  have hmem : ∀ ω, (X ω, Y ω) ∈ (univ : Finset β) ×ˢ (univ.image Y) := by
    intro ω; simp only [mem_product, mem_univ, mem_image, true_and]; exact ⟨ω, rfl⟩
  have hs : ∑ t ∈ (univ : Finset β) ×ˢ (univ.image Y), g t ≤ 1 := by
    rw [sum_product_right]
    refine le_trans (sum_le_sum fun y _ => ?_) (le_of_eq (sum_pr hP Y))
    simp only [hg]
    rw [← sum_mul]
    exact mul_le_of_le_one_left (pr_nonneg hP Y y) (hsum y)
  have hle := ent_le_of_gibbs' hP (fun ω => (X ω, Y ω)) g hg0 hgpos _ hmem hs
  have hrhs : ∑ ω, P ω * -Real.log (g (X ω, Y ω)) =
      ∑ ω, P ω * -Real.log (h (X ω) (Y ω)) + ent P Y := by
    unfold ent
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hP.1 ω).lt_or_eq with hω | hω
    · simp only [hg]
      rw [Real.log_mul (hpos ω hω).ne' (pr_pos hP Y hω).ne']
      ring
    · rw [← hω]; ring
  unfold cent
  linarith

/-- Averaging over the conditional laws given `Y`. -/
lemma sum_pr_mul_condP (hP : IsLaw P) (Y : Ω → γ) (F : Ω → γ → ℝ) :
    ∑ y ∈ univ.image Y, pr P Y y * ∑ ω, condP P Y y ω * F ω y = ∑ ω, P ω * F ω (Y ω) := by
  have h1 : ∀ y, pr P Y y * ∑ ω, condP P Y y ω * F ω y = ∑ ω ∈ univ.filter (fun ω => Y ω = y), P ω * F ω y := by
    intro y
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    unfold condP
    by_cases hy : Y ω = y
    · rw [if_pos hy, if_pos hy]
      rcases (pr_nonneg hP Y y).lt_or_eq with hp | hp
      · field_simp
      · have : P ω = 0 := by
          have hle : P ω ≤ pr P Y y := by rw [← hy]; exact le_pr hP Y ω
          linarith [hP.1 ω]
        rw [this, ← hp]; ring
    · rw [if_neg hy, if_neg hy]; ring
  rw [sum_congr rfl fun y _ => h1 y]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image Y) (g := Y)
    (fun ω _ => mem_image_of_mem Y (mem_univ ω)) (f := fun ω => P ω * F ω (Y ω))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2]

/-- `∑_y P(Y = y) H(X | Y = y) = H(X | Y)`. -/
lemma sum_pr_ent_condP (hP : IsLaw P) (X : Ω → β) (Y : Ω → γ) :
    ∑ y ∈ univ.image Y, pr P Y y * ent (condP P Y y) X = cent P X Y := by
  unfold ent
  rw [sum_pr_mul_condP hP Y (fun ω y => -Real.log (pr (condP P Y y) X (X ω)))]
  unfold cent ent
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hP.1 ω).lt_or_eq with hω | hω
  · rw [pr_condP, Real.log_div (pr_pos hP (fun ω => (X ω, Y ω)) hω).ne' (pr_pos hP Y hω).ne']
    ring
  · rw [← hω]; ring

/-- `∑_b P(X = b) f(b) = E f(X)` for a finite codomain. -/
lemma sum_pr_mul_eq [Fintype β] (X : Ω → β) (f : β → ℝ) : ∑ b, pr P X b * f b = ∑ ω, P ω * f (X ω) := by
  rw [sum_mul_comp (P := P) X f]
  refine (sum_subset (subset_univ _) fun b _ hb => ?_).symm
  rw [pr_eq_zero_of_not_mem X hb, zero_mul]

/-- `H(X) + D(p_X ‖ m) = E[-log m(X)]` when `p_X ≪ m`. -/
lemma ent_add_klReal [Fintype β] (Q : Ω → ℝ) (X : Ω → β) (m : β → ℝ) (h : AbsCont (pr Q X) m) :
    ent Q X + klReal (pr Q X) m = ∑ u, pr Q X u * -Real.log (m u) := by
  rw [ent_eq_entropy, entropy, klReal, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases hp : pr Q X u = 0
  · rw [hp]; simp
  · have hm : m u ≠ 0 := fun hm => hp (h u hm)
    rw [Real.negMulLog, Real.log_div hp hm]
    ring

end CondGibbs

end LeanProofs.E142.ReplicaPermutation.Replica
