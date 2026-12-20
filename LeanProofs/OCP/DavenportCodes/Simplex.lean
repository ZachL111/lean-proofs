import LeanProofs.OCP.DavenportCodes.Dissoc
import LeanProofs.OCP.DavenportCodes.Theorem1Parts
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace


namespace LeanProofs.OCP.DavenportCodes.Simplex

open Finset

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The pairing of a form `w` with a vector `v`. -/
def dot {t : ℕ} (w v : Fin t → ZMod 3) : ZMod 3 := ∑ k, w k * v k

theorem dot_add {t : ℕ} (w w' v : Fin t → ZMod 3) : dot (w + w') v = dot w v + dot w' v := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_smul {t : ℕ} (c : ZMod 3) (w v : Fin t → ZMod 3) : dot (c • w) v = c * dot w v := by
  simp [dot, mul_sum, mul_assoc]

theorem dot_neg {t : ℕ} (w v : Fin t → ZMod 3) : dot (-w) v = -dot w v := by
  simp [dot, sum_neg_distrib]

theorem dot_zero {t : ℕ} (v : Fin t → ZMod 3) : dot 0 v = 0 := by simp [dot]

theorem dot_add_right {t : ℕ} (w v v' : Fin t → ZMod 3) : dot w (v + v') = dot w v + dot w v' := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_smul_right {t : ℕ} (c : ZMod 3) (w v : Fin t → ZMod 3) : dot w (c • v) = c * dot w v := by
  simp [dot, mul_sum]; refine sum_congr rfl fun _ _ => by ring

/-- `w` is the chosen representative of its projective class: its first nonzero entry is `1`. -/
def IsRep {t : ℕ} (w : Fin t → ZMod 3) : Prop := ∃ k, w k = 1 ∧ ∀ j, j < k → w j = 0

instance {t : ℕ} : DecidablePred (@IsRep t) := fun w => by unfold IsRep; infer_instance

theorem rep_or_neg {t : ℕ} {w : Fin t → ZMod 3} (hw : w ≠ 0) : IsRep w ∨ IsRep (-w) := by
  classical
  have hne : (univ.filter fun k => w k ≠ 0).Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    exact ⟨k, by simpa using hk⟩
  set k := (univ.filter fun k => w k ≠ 0).min' hne with hk
  have hk1 : w k ≠ 0 := by
    have := min'_mem _ hne
    rw [← hk] at this
    simpa using this
  have hk2 : ∀ j, j < k → w j = 0 := by
    intro j hj
    by_contra h
    have := min'_le (univ.filter fun k => w k ≠ 0) j (by simpa using h)
    rw [← hk] at this
    exact absurd hj (not_lt.mpr this)
  have : w k = 1 ∨ w k = -1 := by
    revert hk1; generalize w k = c; revert c; decide
  rcases this with h | h
  · exact Or.inl ⟨k, h, hk2⟩
  · exact Or.inr ⟨k, by simp [h], fun j hj => by simp [hk2 j hj]⟩

theorem not_rep_and_neg {t : ℕ} {w : Fin t → ZMod 3} (h1 : IsRep w) (h2 : IsRep (-w)) : False := by
  obtain ⟨k, hk, hk'⟩ := h1
  obtain ⟨l, hl, hl'⟩ := h2
  rcases lt_trichotomy k l with h | rfl | h
  · have := hl' k h
    simp [hk] at this
  · simp only [Pi.neg_apply, hk] at hl
    exact absurd hl (by decide)
  · have := hk' l h
    simp [this] at hl

/-- The representatives. -/
def P (t : ℕ) : Finset (Fin t → ZMod 3) := univ.filter IsRep

theorem two_mul_card_filter_rep {t : ℕ} (S : Finset (Fin t → ZMod 3)) (h0 : (0 : Fin t → ZMod 3) ∉ S)
    (hneg : ∀ w, w ∈ S → -w ∈ S) : 2 * (S.filter IsRep).card = S.card := by
  classical
  have hdisj : Disjoint (S.filter IsRep) ((S.filter IsRep).image (fun w => -w)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw'
    simp only [mem_filter] at hw hu
    exact not_rep_and_neg hu.2 (by simpa using hw.2)
  have hunion : S.filter IsRep ∪ (S.filter IsRep).image (fun w => -w) = S := by
    ext w
    simp only [mem_union, mem_filter, mem_image]
    constructor
    · rintro (⟨h, _⟩ | ⟨u, ⟨hu, _⟩, rfl⟩)
      · exact h
      · exact hneg u hu
    · intro hw
      have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
      rcases rep_or_neg hw0 with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨-w, ⟨hneg w hw, h⟩, neg_neg w⟩
  have := card_union_of_disjoint hdisj
  rw [hunion, card_image_of_injective _ neg_injective] at this
  omega

/-- All fibres of a nonzero linear form have the same size. -/
theorem card_dot_eq {t : ℕ} {v : Fin t → ZMod 3} (hv : v ≠ 0) (c : ZMod 3) :
    (univ.filter fun w => dot w v = c).card = (univ.filter fun w => dot w v = 0).card := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hk : v k ≠ 0 := hk
  let u : Fin t → ZMod 3 := Pi.single k (v k)⁻¹
  have hu : dot u v = 1 := by
    simp only [dot, u]
    rw [sum_eq_single k]
    · simp [inv_mul_cancel₀ hk]
    · intro j _ hj; simp [hj]
    · simp
  have : (univ.filter fun w => dot w v = 0).image (fun w => w + c • u) =
      univ.filter fun w => dot w v = c := by
    ext w
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w', hw', rfl⟩
      rw [dot_add, dot_smul, hu, hw']; ring
    · intro hw
      refine ⟨w - c • u, ?_, by abel⟩
      rw [sub_eq_add_neg, dot_add, dot_neg, dot_smul, hu, hw]; ring
  rw [← this, card_image_of_injective _ (add_left_injective _)]

theorem card_dot_zero {t : ℕ} {v : Fin t → ZMod 3} (hv : v ≠ 0) :
    3 * (univ.filter fun w => dot w v = 0).card = 3 ^ t := by
  classical
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin t → ZMod 3))) (t := univ)
    (f := fun w => dot w v) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  rw [h]
  simp only [card_dot_eq hv]
  simp [ZMod.card]

theorem card_dot_ne {t : ℕ} {v : Fin t → ZMod 3} (hv : v ≠ 0) :
    (univ.filter fun w => dot w v ≠ 0).card = 2 * 3 ^ (t - 1) := by
  classical
  have ht : t ≠ 0 := by rintro rfl; exact hv (Subsingleton.elim _ _)
  have h1 := card_dot_zero hv
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin t → ZMod 3)))
    (fun w => dot w v = 0)
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h2
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at h1 h2
  simp only [ne_eq] at *
  omega

/-- The number of representatives on which a nonzero vector does not vanish is `3^{t-1}`. -/
theorem card_rep_dot_ne {t : ℕ} {v : Fin t → ZMod 3} (hv : v ≠ 0) :
    ((P t).filter fun w => dot w v ≠ 0).card = 3 ^ (t - 1) := by
  classical
  have := two_mul_card_filter_rep (univ.filter fun w => dot w v ≠ 0) (by simp [dot_zero])
    (fun w hw => by simpa [dot_neg] using hw)
  rw [card_dot_ne hv, filter_filter] at this
  have e : (P t).filter (fun w => dot w v ≠ 0) = univ.filter (fun w => dot w v ≠ 0 ∧ IsRep w) := by
    ext w; simp [P, and_comm]
  rw [e]
  omega

theorem two_mul_card_P_add_one (t : ℕ) : 2 * (P t).card + 1 = 3 ^ t := by
  classical
  have := two_mul_card_filter_rep (univ.filter fun w : Fin t → ZMod 3 => w ≠ 0) (by simp)
    (fun w hw => by simpa using hw)
  have e : (univ.filter fun w : Fin t → ZMod 3 => w ≠ 0).filter IsRep = P t := by
    ext w
    simp only [P, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro ⟨k, hk, _⟩ rfl
    simp at hk
  rw [e] at this
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin t → ZMod 3)))
    (fun w => w = 0)
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, filter_eq' univ (0 : Fin t → ZMod 3)]
    at h2
  simp at h2
  simp only [ne_eq] at *
  omega

section Code

variable {t m : ℕ} (hN : (P t).card ≤ m)

/-- The column forms: the representatives, followed by zero forms. -/
noncomputable def col (j : Fin m) : Fin t → ZMod 3 :=
  if h : (j : ℕ) < (P t).card then ((P t).equivFin.symm ⟨j, h⟩ : Fin t → ZMod 3) else 0

/-- The simplex code `v ↦ (col_j(v))_j`. -/
noncomputable def E : (Fin t → ZMod 3) →ₗ[ZMod 3] (Fin m → ZMod 3) where
  toFun v j := dot (col j) v
  map_add' v v' := by funext j; simp [dot_add_right]
  map_smul' c v := by funext j; simp [dot_smul_right]

theorem col_of_lt {j : Fin m} (h : (j : ℕ) < (P t).card) :
    col j = ((P t).equivFin.symm ⟨j, h⟩ : Fin t → ZMod 3) := by
  simp [col, h]

theorem col_of_not_lt {j : Fin m} (h : ¬ (j : ℕ) < (P t).card) : col (t := t) j = 0 := by
  simp [col, h]

theorem lt_of_dot_ne {j : Fin m} {v : Fin t → ZMod 3} (h : dot (col j) v ≠ 0) :
    (j : ℕ) < (P t).card := by
  by_contra h'
  rw [col_of_not_lt h', dot_zero] at h
  exact h rfl

include hN in
theorem weight_E {v : Fin t → ZMod 3} (hv : v ≠ 0) :
    (univ.filter fun j : Fin m => E v j ≠ 0).card = 3 ^ (t - 1) := by
  classical
  rw [← card_rep_dot_ne hv]
  apply Finset.card_nbij (fun j => col j)
  · intro j hj
    simp only [mem_coe, mem_filter] at hj ⊢
    have hj2 : dot (col j) v ≠ 0 := hj.2
    have h := lt_of_dot_ne hj2
    rw [col_of_lt h] at hj2 ⊢
    exact ⟨((P t).equivFin.symm ⟨j, h⟩).2, hj2⟩
  · intro j hj j' hj' he
    rw [mem_coe, mem_filter] at hj hj'
    have h1 := lt_of_dot_ne (show dot (col j) v ≠ 0 from hj.2)
    have h2 := lt_of_dot_ne (show dot (col j') v ≠ 0 from hj'.2)
    have he' : col j = col j' := he
    rw [col_of_lt h1, col_of_lt h2] at he'
    have := (P t).equivFin.symm.injective (Subtype.ext he')
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro w hw
    rw [mem_coe, mem_filter] at hw
    let i := (P t).equivFin ⟨w, hw.1⟩
    have hi : (i : ℕ) < (P t).card := i.2
    have hcol : col (t := t) (⟨i, lt_of_lt_of_le hi hN⟩ : Fin m) = w := by
      rw [col_of_lt (m := m) (j := ⟨i, lt_of_lt_of_le hi hN⟩) hi]
      simp [i]
    refine ⟨⟨i, lt_of_lt_of_le hi hN⟩, ?_, hcol⟩
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    show dot (col _) v ≠ 0
    rw [hcol]
    exact hw.2

include hN in
theorem E_injective : Function.Injective (E (t := t) (m := m)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra h
  have := weight_E hN h
  rw [hv] at this
  simp at this
  exact absurd this (by positivity)

end Code

/-- A linear map onto `𝔽_3^r` with kernel exactly the simplex code. -/
theorem exists_map {r t : ℕ} (hN : (P t).card ≤ r + t) :
    ∃ f : (Fin (r + t) → ZMod 3) →ₗ[ZMod 3] (Fin r → ZMod 3),
      ∀ x, f x = 0 ↔ x ∈ LinearMap.range (E (t := t) (m := r + t)) := by
  set C := LinearMap.range (E (t := t) (m := r + t))
  have h1 : Module.finrank (ZMod 3) C = t := by
    rw [LinearMap.finrank_range_of_inj (E_injective hN)]; simp
  have h2 := Submodule.finrank_quotient_add_finrank C
  rw [h1, Module.finrank_fin_fun] at h2
  have h3 : Module.finrank (ZMod 3) ((Fin (r + t) → ZMod 3) ⧸ C) =
      Module.finrank (ZMod 3) (Fin r → ZMod 3) := by
    rw [Module.finrank_fin_fun]; omega
  let e := LinearEquiv.ofFinrankEq _ _ h3
  refine ⟨e.toLinearMap ∘ₗ C.mkQ, fun x => ?_⟩
  simp [e, Submodule.Quotient.mk_eq_zero]

/-- The balanced coefficients: an integer in `{-1, 0, 1}` is determined by its residue mod 3. -/
theorem signed_eq_zero_of_cast {e : ℤ} (he : e = -1 ∨ e = 0 ∨ e = 1) (h : (e : ZMod 3) = 0) : e = 0 := by
  rcases he with rfl | rfl | rfl
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)

theorem cast_two_signed {e : ℤ} (he : e = -1 ∨ e = 0 ∨ e = 1) :
    (e : ZMod 2) = if e = 0 then 0 else 1 := by
  rcases he with rfl | rfl | rfl <;> decide

theorem cast_three_ne_zero {e : ℤ} (he : e = -1 ∨ e = 0 ∨ e = 1) : (e : ZMod 3) ≠ 0 ↔ e ≠ 0 := by
  rcases he with rfl | rfl | rfl <;> decide

/-- The lower bound construction: `r + T(r)` columns `a_i` with `(1, a_i)` dissociated in `C_2 ⊕ C_3^r`. -/
theorem exists_dissociated (r : ℕ) :
    ∃ a : Fin (r + T r) → (Fin r → ZMod 3), Dissociated (fun i => ((1 : ZMod 2), a i)) := by
  classical
  have hN : (P (T r)).card ≤ r + T r := by
    have h1 := two_mul_card_P_add_one (T r)
    have h2 := T_mem r
    omega
  set t := T r
  obtain ⟨f, hf⟩ := exists_map (r := r) hN
  refine ⟨fun i => f (Pi.single i 1), ?_⟩
  intro ε hε hs
  have hs1 := congrArg Prod.fst hs
  have hs2 := congrArg Prod.snd hs
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
    Prod.snd_zero] at hs1 hs2
  set x : Fin (r + t) → ZMod 3 := fun i => (ε i : ZMod 3)
  have hx : f x = 0 := by
    rw [← hs2]
    have : x = ∑ i, (ε i : ZMod 3) • (Pi.single i 1 : Fin (r + t) → ZMod 3) := by
      funext j
      simp [x, Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨v, hv⟩ := (hf x).mp hx
  by_cases hv0 : v = 0
  · funext i
    have : x i = 0 := by rw [← hv, hv0, map_zero]; rfl
    exact signed_eq_zero_of_cast (hε i) this
  · exfalso
    have hw := weight_E hN hv0
    rw [hv] at hw
    have hsupp : (univ.filter fun j => x j ≠ 0) = univ.filter fun j => ε j ≠ 0 := by
      ext j; simp [x, cast_three_ne_zero (hε j)]
    rw [hsupp] at hw
    have hpar : ∑ i, ε i • (1 : ZMod 2) = ((univ.filter fun j => ε j ≠ 0).card : ZMod 2) := by
      simp only [zsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl (fun i _ => cast_two_signed (hε i))]
      simp [Finset.sum_ite, Finset.filter_not]
    rw [hpar, hw] at hs1
    have hodd : Odd (3 ^ (t - 1)) := Odd.pow (by decide)
    obtain ⟨k, hk⟩ := hodd
    rw [hk] at hs1
    push_cast at hs1
    rw [show (2 : ZMod 2) = 0 from rfl] at hs1
    simp at hs1

end LeanProofs.OCP.DavenportCodes.Simplex
