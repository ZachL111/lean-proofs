import LeanProofs.OCP.DavenportCodes.GroupAlgebra
import LeanProofs.OCP.DavenportCodes.Theorem1Asymp
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.ZMod.IntUnitsPower


namespace LeanProofs.OCP.DavenportCodes

open Finset

/-- The columns of (seven): first three rows mod 3, the fourth mod 9. -/
def seven : Fin 7 → G39 3 1 :=
  ![(![-1, 1, 0], ![4]), (![-1, -1, -1], ![1]), (![1, 0, 0], ![1]), (![0, 1, 0], ![1]),
    (![0, 0, -1], ![1]), (![0, 0, 1], ![1]), (![0, 0, 0], ![1])]

theorem signed_bounds {e : ℤ} (he : e = -1 ∨ e = 0 ∨ e = 1) : -1 ≤ e ∧ e ≤ 1 := by
  rcases he with rfl | rfl | rfl <;> norm_num

/-- The paper's dissociation check of (seven), redone from the four coordinate congruences. -/
theorem seven_dissoc : Dissociated seven := by
  intro ε hε hs
  have h1 := congrFun (congrArg Prod.fst hs) 0
  have h2 := congrFun (congrArg Prod.fst hs) 1
  have h3 := congrFun (congrArg Prod.fst hs) 2
  have h4 := congrFun (congrArg Prod.snd hs) 0
  simp [Fin.sum_univ_seven, seven, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] at h1 h2 h3 h4
  have d1 : (3 : ℤ) ∣ -ε 0 - ε 1 + ε 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
    push_cast; linear_combination h1)
  have d2 : (3 : ℤ) ∣ ε 0 - ε 1 + ε 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
    push_cast; linear_combination h2)
  have d3 : (3 : ℤ) ∣ -ε 1 - ε 4 + ε 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
    push_cast; linear_combination h3)
  have d4 : (9 : ℤ) ∣ 4 * ε 0 + ε 1 + ε 2 + ε 3 + ε 4 + ε 5 + ε 6 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; linear_combination h4)
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 : ℤ, (a0 = -1 ∨ a0 = 0 ∨ a0 = 1) → (a1 = -1 ∨ a1 = 0 ∨ a1 = 1) →
      (a2 = -1 ∨ a2 = 0 ∨ a2 = 1) → (a3 = -1 ∨ a3 = 0 ∨ a3 = 1) → (a4 = -1 ∨ a4 = 0 ∨ a4 = 1) →
      (a5 = -1 ∨ a5 = 0 ∨ a5 = 1) → (a6 = -1 ∨ a6 = 0 ∨ a6 = 1) →
      (3 : ℤ) ∣ -a0 - a1 + a2 → (3 : ℤ) ∣ a0 - a1 + a3 → (3 : ℤ) ∣ -a1 - a4 + a5 →
      (9 : ℤ) ∣ 4 * a0 + a1 + a2 + a3 + a4 + a5 + a6 →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 := by
    intro a0 a1 a2 a3 a4 a5 a6 h0 h1 h2 h3 h4 h5 h6 k1 k2 k3 k4
    rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
      rcases h4 with rfl | rfl | rfl <;> omega
  obtain ⟨z0, z1, z2, z3, z4, z5, z6⟩ := key _ _ _ _ _ _ _ (hε 0) (hε 1) (hε 2) (hε 3) (hε 4) (hε 5)
    (hε 6) d1 d2 d3 d4
  funext i
  fin_cases i <;> assumption

/-- The columns `1, 2, 4` of `C_9`. -/
def nine3 : Fin 3 → ZMod 9 := ![1, 2, 4]

theorem nine3_dissoc : Dissociated nine3 := by
  intro ε hε hs
  simp [Fin.sum_univ_three, nine3] at hs
  have d : (9 : ℤ) ∣ ε 0 + 2 * ε 1 + 4 * ε 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; linear_combination hs)
  have key : ∀ a0 a1 a2 : ℤ, (a0 = -1 ∨ a0 = 0 ∨ a0 = 1) → (a1 = -1 ∨ a1 = 0 ∨ a1 = 1) →
      (a2 = -1 ∨ a2 = 0 ∨ a2 = 1) → (9 : ℤ) ∣ a0 + 2 * a1 + 4 * a2 → a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
    intro a0 a1 a2 h0 h1 h2 k
    rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;> omega
  obtain ⟨z0, z1, z2⟩ := key _ _ _ (hε 0) (hε 1) (hε 2) d
  funext i
  fin_cases i <;> assumption

/-- The sum of the three parts of the construction. -/
abbrev Parts (k a b : ℕ) := (Fin k → G39 3 1) × ((Fin a → ZMod 3) × (Fin b → ZMod 9))

/-- The construction, indexed by `(Σ j : Fin k, Fin 7) ⊕ (Fin a ⊕ Σ j : Fin b, Fin 3)`. -/
def comb (k a b : ℕ) : (Σ _ : Fin k, Fin 7) ⊕ (Fin a ⊕ Σ _ : Fin b, Fin 3) → Parts k a b :=
  Sum.elim (fun x => ((Pi.single x.1 (seven x.2) : Fin k → G39 3 1), 0))
    (fun y => (0, Sum.elim (fun u => ((Pi.single u 1 : Fin a → ZMod 3), 0))
      (fun x => (0, (Pi.single x.1 (nine3 x.2) : Fin b → ZMod 9))) y))

theorem comb_dissoc (k a b : ℕ) : DissocOn (comb k a b) := by
  classical
  have hA : DissocOn (fun x : Σ _ : Fin k, Fin 7 => (Pi.single x.1 (seven x.2) : Fin k → G39 3 1)) :=
    DissocOn.sigma (G := fun _ => G39 3 1) (fun _ => seven_dissoc)
  have hC : DissocOn (fun x : Σ _ : Fin b, Fin 3 => (Pi.single x.1 (nine3 x.2) : Fin b → ZMod 9)) :=
    DissocOn.sigma (G := fun _ => ZMod 9) (fun _ => nine3_dissoc)
  exact hA.sum ((dissocOn_units a).sum hC)

theorem card_comb_index (k a b : ℕ) :
    Fintype.card ((Σ _ : Fin k, Fin 7) ⊕ (Fin a ⊕ Σ _ : Fin b, Fin 3)) = 7 * k + (a + 3 * b) := by
  simp [Fintype.card_sum, Fintype.card_sigma]; ring

/-- The embedding of the parts into `C_3^r ⊕ C_9^s`, for `3k ≤ r` and `k ≤ s`. -/
noncomputable def embed2 (r s k : ℕ) (h1 : 3 * k ≤ r) (h2 : k ≤ s) :
    Parts k (r - 3 * k) (s - k) ≃+ G39 r s := by
  classical
  let e1 : Fin r ≃ (Fin k × Fin 3) ⊕ Fin (r - 3 * k) := Fintype.equivOfCardEq (by simp; omega)
  let e2 : Fin s ≃ Fin k ⊕ Fin (s - k) := Fintype.equivOfCardEq (by simp; omega)
  let toG : Parts k (r - 3 * k) (s - k) →+ G39 r s :=
    { toFun := fun p => (fun i => Sum.elim (fun jl : Fin k × Fin 3 => (p.1 jl.1).1 jl.2) p.2.1 (e1 i),
        fun i => Sum.elim (fun j : Fin k => (p.1 j).2 0) p.2.2 (e2 i))
      map_zero' := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [Prod.fst_zero, Pi.zero_apply, Prod.snd_zero]; cases e1 i <;> simp
        · simp only [Prod.snd_zero, Pi.zero_apply]; cases e2 i <;> simp
      map_add' := fun p p' => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add]; cases e1 i <;> simp
        · simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add]; cases e2 i <;> simp }
  let ofG : G39 r s → Parts k (r - 3 * k) (s - k) := fun g =>
    (fun j => (fun l => g.1 (e1.symm (Sum.inl (j, l))), fun _ => g.2 (e2.symm (Sum.inl j))),
      (fun u => g.1 (e1.symm (Sum.inr u)), fun u => g.2 (e2.symm (Sum.inr u))))
  refine AddEquiv.mk' (Equiv.mk toG ofG ?_ ?_) toG.map_add
  · intro p
    refine Prod.ext (funext fun j => Prod.ext (funext fun l => ?_) (funext fun z => ?_))
      (Prod.ext (funext fun u => ?_) (funext fun u => ?_))
    · simp [toG, ofG]
    · simp [toG, ofG, Subsingleton.elim z 0]
    · simp [toG, ofG]
    · simp [toG, ofG]
  · intro g
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [toG, ofG, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rcases h : e1 i with ⟨j, l⟩ | u <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
        rw [← h, Equiv.symm_apply_apply]
    · simp only [toG, ofG, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rcases h : e2 i with j | u <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
        rw [← h, Equiv.symm_apply_apply]

/-- The lower bound of Theorem 2. -/
theorem lower_G39 (r s : ℕ) : r + 3 * s + min s (r / 3) ≤ dissocMax (G39 r s) := by
  set k := min s (r / 3)
  have h1 : 3 * k ≤ r := by have := min_le_right s (r / 3); omega
  have h2 : k ≤ s := min_le_left _ _
  have := le_dissocMax ((comb_dissoc k (r - 3 * k) (s - k)).map (embed2 r s k h1 h2).toAddMonoidHom
    (embed2 r s k h1 h2).injective)
  rw [card_comb_index] at this
  omega

/-! Generation, for Corollary 5. -/

theorem seven_closure (x : G39 3 1) : x ∈ AddSubgroup.closure (Set.range seven) := by
  have hmem : ∀ i, seven i ∈ AddSubgroup.closure (Set.range seven) :=
    fun i => AddSubgroup.subset_closure (Set.mem_range_self i)
  have e : x = (x.1 0).val • (seven 2 - seven 6) + (x.1 1).val • (seven 3 - seven 6) +
      (x.1 2).val • (seven 5 - seven 6) + (x.2 0).val • seven 6 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> simp [seven]
    · fin_cases i
      simp [seven]
  rw [e]
  refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_) ?_ <;>
    refine AddSubgroup.nsmul_mem _ ?_ _
  all_goals first
    | exact AddSubgroup.sub_mem _ (hmem _) (hmem _)
    | exact hmem _

theorem comb_closure (k a b : ℕ) (p : Parts k a b) :
    p ∈ AddSubgroup.closure (Set.range (comb k a b)) := by
  classical
  set S := AddSubgroup.closure (Set.range (comb k a b))
  have hc : ∀ x, comb k a b x ∈ S := fun x => AddSubgroup.subset_closure (Set.mem_range_self x)
  have hA : ∀ j (x : G39 3 1), ((Pi.single j x : Fin k → G39 3 1), (0 : (Fin a → ZMod 3) × (Fin b → ZMod 9)))
      ∈ S := by
    intro j x
    let φ : G39 3 1 →+ Parts k a b := (AddMonoidHom.inl _ _).comp (AddMonoidHom.single (fun _ : Fin k => G39 3 1) j)
    have : AddSubgroup.closure (Set.range seven) ≤ S.comap φ := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨l, rfl⟩
      exact hc (Sum.inl ⟨j, l⟩)
    exact this (seven_closure x)
  have e : p = ∑ j, ((Pi.single j (p.1 j) : Fin k → G39 3 1), (0 : (Fin a → ZMod 3) × (Fin b → ZMod 9))) +
      ∑ u, (p.2.1 u).val • comb k a b (Sum.inr (Sum.inl u)) +
      ∑ j, (p.2.2 j).val • comb k a b (Sum.inr (Sum.inr ⟨j, 0⟩)) := by
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun u => ?_) (funext fun j => ?_))
    · simp [comb, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · rw [Prod.snd_add, Prod.snd_add, Prod.fst_add, Prod.fst_add, Pi.add_apply, Pi.add_apply,
        Prod.snd_sum, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum, Prod.fst_sum, Prod.fst_sum]
      simp only [Prod.smul_snd, Prod.smul_fst, comb, Sum.elim_inr, Sum.elim_inl, Prod.snd_zero,
        Prod.fst_zero, smul_zero, sum_const_zero, zero_add, add_zero]
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp only [Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, if_true, nsmul_one, ZMod.natCast_zmod_val]
      simp
    · rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, Prod.snd_add, Pi.add_apply, Pi.add_apply,
        Prod.snd_sum, Prod.snd_sum, Prod.snd_sum, Prod.snd_sum, Prod.snd_sum, Prod.snd_sum]
      simp only [Prod.smul_snd, comb, Sum.elim_inr, Sum.elim_inl, Prod.snd_zero,
        smul_zero, sum_const_zero, zero_add]
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp only [nine3, Matrix.cons_val_zero, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_one, ZMod.natCast_zmod_val]
      simp
  rw [e]
  refine S.add_mem (S.add_mem (S.sum_mem fun j _ => hA j _) (S.sum_mem fun u _ => ?_))
    (S.sum_mem fun j _ => ?_)
  · exact S.nsmul_mem (hc _) _
  · exact S.nsmul_mem (hc _) _

/-- For `r ≥ 3s` there is a dissociated sequence of length `r + 4s` generating `C_3^r ⊕ C_9^s`. -/
theorem exists_generating {r s : ℕ} (h : 3 * s ≤ r) :
    ∃ g : Fin (r + 4 * s) → G39 r s, Dissociated g ∧
      ∀ x : G39 r s, x ∈ AddSubgroup.closure (Set.range g) := by
  classical
  have hk : min s (r / 3) = s := min_eq_left (by omega)
  set E := embed2 r s s (by omega) le_rfl
  have hcard : Fintype.card ((Σ _ : Fin s, Fin 7) ⊕ (Fin (r - 3 * s) ⊕ Σ _ : Fin (s - s), Fin 3)) =
      r + 4 * s := by rw [card_comb_index]; simp; omega
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(E ∘ comb s (r - 3 * s) (s - s)) ∘ σ, ?_, ?_⟩
  · exact ((comb_dissoc _ _ _).map E.toAddMonoidHom E.injective).reindex σ
  · intro x
    have hr : Set.range ((E ∘ comb s (r - 3 * s) (s - s)) ∘ σ) =
        E.toAddMonoidHom '' Set.range (comb s (r - 3 * s) (s - s)) := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Set.range_comp]; rfl
    rw [hr, ← AddMonoidHom.map_closure]
    refine ⟨E.symm x, comb_closure _ _ _ _, by simp⟩

end LeanProofs.OCP.DavenportCodes

namespace LeanProofs.OCP.DavenportCodes

/-- First two assertions of Theorem 2 (the classification and the case `s = 1, r = 2` are not proved). -/
theorem theorem_2_bounds :
    (∀ r s : ℕ, r + 3 * s + min s (r / 3) ≤ dissocMax (G39 r s) ∧ dissocMax (G39 r s) ≤ r + 4 * s) ∧
    (∀ r s : ℕ, 3 * s ≤ r → dissocMax (G39 r s) = r + 4 * s) := by
  refine ⟨fun r s => ⟨lower_G39 r s, GroupAlgebra.dissocMax_le_G39 r s⟩, fun r s h => ?_⟩
  have h1 := lower_G39 r s
  have h2 := GroupAlgebra.dissocMax_le_G39 r s
  have : min s (r / 3) = s := min_eq_left (by omega)
  omega

/-- Third assertion of Theorem 2 for every `r ≠ 2`: `r ≥ 3` from the bounds, `r ≤ 1` from `2^m ≤ |G|`. -/
theorem theorem_2_s1_of_ne_two {r : ℕ} (hr : r ≠ 2) : dissocMax (G39 r 1) = r + 3 + min 1 (r / 3) := by
  have h1 := lower_G39 r 1
  have h2 := GroupAlgebra.dissocMax_le_G39 r 1
  by_cases h3 : 3 ≤ r
  · have : min 1 (r / 3) = 1 := min_eq_left (by omega)
    omega
  · have hr1 : r ≤ 1 := by omega
    have hmin : min 1 (r / 3) = 0 := by
      have : r / 3 = 0 := by omega
      simp [this]
    rw [hmin] at h1 ⊢
    apply le_antisymm _ (by omega)
    apply dissocMax_le
    intro m g hg
    have := two_pow_le_card hg
    have hc : Fintype.card (G39 r 1) = 3 ^ r * 9 := by simp [G39, Fintype.card_prod, Fintype.card_fun]
    rw [hc] at this
    interval_cases r
    · by_contra h; push Not at h
      have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · by_contra h; push Not at h
      have : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

end LeanProofs.OCP.DavenportCodes
