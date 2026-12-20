import LeanProofs.OCP.DavenportCodes.Lemma4Count
import LeanProofs.OCP.DavenportCodes.Lemma4OrbitFacts
import LeanProofs.OCP.DavenportCodes.Lemma4CountG
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic


namespace LeanProofs.OCP.DavenportCodes.L4

open Finset Matrix


section inv

variable {A : Matrix (Fin 3) (Fin 3) (ZMod 3)}

theorem vecMul_inj (hA : IsUnit A.det) {v w : Fin 3 → ZMod 3} (h : v ᵥ* A = w ᵥ* A) : v = w := by
  have := congrArg (· ᵥ* A⁻¹) h
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA] using this

theorem mulVec_inv (hA : IsUnit A.det) (x : Fin 3 → ZMod 3) : A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]

theorem mulVec_ne_zero (hA : IsUnit A.det) {y : Fin 3 → ZMod 3} (hy : y ≠ 0) : A *ᵥ y ≠ 0 := by
  intro h
  apply hy
  have := congrArg (A⁻¹ *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA] using this

theorem vecMul_ne_zero (hA : IsUnit A.det) (l : Fin 13) : formL l ᵥ* A ≠ 0 := by
  intro h
  exact formL_ne_zero l (vecMul_inj hA (h.trans (Matrix.zero_vecMul A).symm))

/-- The value of `(actPair C p).1` at a form `l'` with `l ᵥ* C = ± l'`. -/
theorem act_fst_of {C : Matrix (Fin 3) (Fin 3) (ZMod 3)} (hC : IsUnit C.det)
    (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) {l l' : Fin 13} {e : ZMod 3} (he : e = 1 ∨ e = -1)
    (hv : formL l ᵥ* C = e • formL l') : (actPair C p).1 l' = e * p.1 l := by
  have uniq : ∀ l₁, (formL l₁ ᵥ* C = formL l' ∨ formL l₁ ᵥ* C = -formL l') → l₁ = l := by
    intro l₁ h₁
    apply formL_pm_inj
    rcases he with rfl | rfl <;> rcases h₁ with h₁ | h₁
    · left; exact vecMul_inj hC (by rw [h₁, hv, one_smul])
    · right; exact vecMul_inj hC (by rw [h₁, Matrix.neg_vecMul, hv, one_smul])
    · right; exact vecMul_inj hC (by rw [h₁, Matrix.neg_vecMul, hv, neg_smul, one_smul, neg_neg])
    · left; exact vecMul_inj hC (by rw [h₁, hv, neg_smul, one_smul])
  simp only [actPair]
  rw [sum_eq_single l (fun l₁ _ hne => if_neg fun h => hne (uniq l₁ (Or.inl h))) (by simp),
    sum_eq_single l (fun l₁ _ hne => if_neg fun h => hne (uniq l₁ (Or.inr h))) (by simp)]
  have hne := formL_ne_neg l'
  rcases he with rfl | rfl
  · rw [one_smul] at hv
    rw [if_pos hv, if_neg (by rw [hv]; exact hne)]; ring
  · rw [neg_smul, one_smul] at hv
    rw [if_neg (by rw [hv]; exact fun h => hne h.symm), if_pos hv]; ring

/-- The form returned to `𝓛` after the substitution. -/
noncomputable def sg (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) (l : Fin 13) : Fin 13 :=
  if h : formL l ᵥ* A ≠ 0 then Classical.choose (norm_exists _ h) else l

/-- Its sign. -/
noncomputable def eps (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) (l : Fin 13) : ZMod 3 :=
  if formL l ᵥ* A = formL (sg A l) then 1 else -1

theorem eps_pm (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) (l : Fin 13) : eps A l = 1 ∨ eps A l = -1 := by
  unfold eps; split_ifs <;> simp

theorem sg_spec (hA : IsUnit A.det) (l : Fin 13) : formL l ᵥ* A = eps A l • formL (sg A l) := by
  have h := vecMul_ne_zero hA l
  have hs := Classical.choose_spec (norm_exists _ h)
  have e : sg A l = Classical.choose (norm_exists _ h) := by rw [sg, dif_pos h]
  rw [← e] at hs
  unfold eps
  split_ifs with h1
  · rw [one_smul, h1]
  · rw [neg_smul, one_smul]; exact hs.resolve_left h1

theorem sg_inj (hA : IsUnit A.det) : Function.Injective (sg A) := by
  intro l₁ l₂ h
  have h1 := sg_spec hA l₁
  have h2 := sg_spec hA l₂
  rw [h] at h1
  apply formL_pm_inj
  rcases eps_pm A l₁ with e1 | e1 <;> rcases eps_pm A l₂ with e2 | e2 <;> rw [e1] at h1 <;> rw [e2] at h2 <;>
    first
    | exact Or.inl (vecMul_inj hA (h1.trans h2.symm))
    | exact Or.inr (vecMul_inj hA (by rw [Matrix.neg_vecMul, h1, h2]; simp))

noncomputable def sgE (hA : IsUnit A.det) : Fin 13 ≃ Fin 13 :=
  Equiv.ofBijective (sg A) (Finite.injective_iff_bijective.mp (sg_inj hA))

theorem act_fst (hA : IsUnit A.det) (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) (l : Fin 13) :
    (actPair A p).1 (sg A l) = eps A l * p.1 l :=
  act_fst_of hA p (eps_pm A l) (sg_spec hA l)

theorem supp_act (hA : IsUnit A.det) (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) :
    suppL (actPair A p).1 = suppL p.1 := by
  simp only [suppL, card_eq_sum_ones, sum_filter]
  rw [← Equiv.sum_comp (sgE hA)]
  refine sum_congr rfl fun l _ => ?_
  change (if (actPair A p).1 (sg A l) ≠ 0 then 1 else 0) = _
  rw [act_fst hA]
  have : eps A l ≠ 0 := by rcases eps_pm A l with h | h <;> rw [h] <;> decide
  have key : eps A l * p.1 l = 0 ↔ p.1 l = 0 := emul _ _ this
  by_cases hp : p.1 l = 0
  · rw [if_neg (by rw [not_not, key]; exact hp), if_neg (by rw [not_not]; exact hp)]
  · rw [if_pos (by rw [Ne, key]; exact hp), if_pos hp]

theorem sum_smul_vecMul (c : Fin 13 → ZMod 3) (v : Fin 13 → Fin 3 → ZMod 3) :
    (∑ l, c l • v l) ᵥ* A = ∑ l, c l • (v l ᵥ* A) := by
  ext k
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem lin_act (hA : IsUnit A.det) (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) :
    ∑ l, (actPair A p).1 l • formL l = (∑ l, p.1 l • formL l) ᵥ* A := by
  rw [← Equiv.sum_comp (sgE hA), sum_smul_vecMul]
  refine sum_congr rfl fun l _ => ?_
  change (actPair A p).1 (sg A l) • formL (sg A l) = _
  rw [act_fst hA, sg_spec hA, mul_comm, mul_smul]

theorem numer_act (hA : IsUnit A.det) (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) (y : Fin 3 → ZMod 3) :
    ∑ l, bal3 ((actPair A p).1 l) * bal3 (formL l ⬝ᵥ y) = ∑ l, bal3 (p.1 l) * bal3 (formL l ⬝ᵥ (A *ᵥ y)) := by
  rw [← Equiv.sum_comp (sgE hA)]
  refine sum_congr rfl fun l _ => ?_
  change bal3 ((actPair A p).1 (sg A l)) * bal3 (formL (sg A l) ⬝ᵥ y) = _
  rw [act_fst hA, bal_sign _ _ _ (eps_pm A l), dotProduct_mulVec, sg_spec hA, smul_dotProduct, smul_eq_mul]

theorem profile_act (hA : IsUnit A.det) (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) :
    Profile (actPair A p).1 (actPair A p).2 ↔ Profile p.1 p.2 := by
  unfold Profile
  rw [lin_act hA]
  have hz : ∀ X : Fin 3 → ZMod 3, X ᵥ* A = 0 ↔ X = 0 := fun X =>
    ⟨fun h => vecMul_inj hA (h.trans (Matrix.zero_vecMul A).symm), fun h => by rw [h, Matrix.zero_vecMul]⟩
  rw [hz]
  refine and_congr_right fun _ => ?_
  simp only [numer_act hA]
  change (∀ y : Fin 3 → ZMod 3, y ≠ 0 → (p.2 ᵥ* A) ⬝ᵥ y + _ ≠ 0) ↔ _
  simp only [← dotProduct_mulVec]
  constructor
  · intro H x hx
    have hy : A⁻¹ *ᵥ x ≠ 0 := fun h => hx (by rw [← mulVec_inv hA x, h, Matrix.mulVec_zero])
    have := H _ hy
    rwa [mulVec_inv hA] at this
  · intro H y hy
    exact H _ (mulVec_ne_zero hA hy)

end inv

theorem act_one (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) : actPair 1 p = p := by
  have h1 : IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)).det := by simp
  ext l
  · exact (act_fst_of h1 p (Or.inl rfl) (by rw [Matrix.vecMul_one, one_smul])).trans (one_mul _)
  · simp [actPair]

theorem act_mul {A B : Matrix (Fin 3) (Fin 3) (ZMod 3)} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) : actPair (A * B) p = actPair B (actPair A p) := by
  have hAB : IsUnit (A * B).det := by rw [Matrix.det_mul]; exact hA.mul hB
  ext l'
  · obtain ⟨m, hm⟩ := (sgE hB).surjective l'
    obtain ⟨l, hl⟩ := (sgE hA).surjective m
    subst hm hl
    change (actPair (A * B) p).1 (sg B (sg A l)) = (actPair B (actPair A p)).1 (sg B (sg A l))
    rw [act_fst hB, act_fst hA]
    have he : eps B (sg A l) * eps A l = 1 ∨ eps B (sg A l) * eps A l = -1 := by
      rcases eps_pm B (sg A l) with h | h <;> rcases eps_pm A l with h' | h' <;> rw [h, h'] <;> simp
    rw [act_fst_of hAB p he (by rw [← Matrix.vecMul_vecMul, sg_spec hA, Matrix.smul_vecMul, sg_spec hB,
      smul_smul, mul_comm])]
    ring
  · simp [actPair, Matrix.vecMul_vecMul]

theorem stab_sub {A : Matrix (Fin 3) (Fin 3) (ZMod 3)} (hA : IsUnit A.det) (h : actPair A (b₀, h₀) = (b₀, h₀)) :
    A = A1 ∨ A = A2 ∨ A = 1 := by
  have hrow : ∀ l, b₀ l = 1 → ∃ l', b₀ l' = 1 ∧ formL l ᵥ* A = formL l' := by
    intro l hl
    refine ⟨sg A l, ?_⟩
    have h1 := act_fst hA (b₀, h₀) l
    rw [h] at h1
    simp only [hl, mul_one] at h1
    have he := eps_pm A l
    rcases b₀_val (sg A l) with h0 | h0
    · rw [h0] at h1; rcases he with he | he <;> rw [he] at h1 <;> exact absurd h1 (by decide)
    · refine ⟨h0, ?_⟩
      rw [sg_spec hA, ← h1, h0, one_smul]
  have h2 : h₀ ᵥ* A = h₀ := congrArg Prod.snd h
  have eA : A = Matrix.of ![formL 10 ᵥ* A, formL 11 ᵥ* A, h₀ ᵥ* A] := by
    ext i j
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, formL, h₀]
  obtain ⟨l₀, hl₀, e₀⟩ := hrow 10 rfl
  obtain ⟨l₁, hl₁, e₁⟩ := hrow 11 rfl
  rw [e₀, e₁, h2] at eA
  rw [eA] at hrow ⊢
  exact stab_cands l₀ l₁ hl₀ hl₁ hrow

open Classical in
/-- The invertible matrices. -/
noncomputable def Gset : Finset (Matrix (Fin 3) (Fin 3) (ZMod 3)) := univ.filter fun A => IsUnit A.det

open Classical in
/-- The pairs with (profile) and support seven. -/
noncomputable def S7set : Finset ((Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) :=
  univ.filter fun p => Profile p.1 p.2 ∧ suppL p.1 = 7

/-- The orbit of the example. -/
noncomputable def Oset : Finset ((Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) := Gset.image fun A => actPair A (b₀, h₀)

theorem mem_Gset (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) : A ∈ Gset ↔ IsUnit A.det := by simp [Gset]

theorem mem_S7set (p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) : p ∈ S7set ↔ Profile p.1 p.2 ∧ suppL p.1 = 7 := by
  simp [S7set]

theorem mem_Oset (q : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3)) :
    q ∈ Oset ↔ ∃ A, IsUnit A.det ∧ actPair A (b₀, h₀) = q := by
  simp [Oset, mem_Gset]

theorem card_G : Gset.card = 11232 := by
  have e1 : Gset.card = ((range (3 ^ 9)).filter fun c => detZ c % 3 ≠ 0).card := by
    refine card_nbij' matCode matOf ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_coe, mem_Gset] at hA
      rw [mem_coe, mem_filter, mem_range]
      refine ⟨matCode_lt A, ?_⟩
      rw [← matOf_matCode A, det_matOf, isUnit_zmod3, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hA
      omega
    · intro c hc
      rw [mem_coe, mem_filter, mem_range] at hc
      rw [mem_coe, mem_Gset, det_matOf, isUnit_zmod3, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    · intro A _; exact matOf_matCode A
    · intro c hc
      rw [mem_coe, mem_filter, mem_range] at hc
      exact matCode_matOf hc.1
  rw [e1, ← count_G, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  rw [fG_eq]; by_cases h : detZ c % 3 = 0 <;> simp [h]

theorem card_S7 : S7set.card = 3744 := by
  have := lemma_4_counts 7
  rw [if_pos rfl] at this
  exact this

theorem lemma_4_orbit : ∃ p₀ : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3), ∀ p : (Fin 13 → ZMod 3) × (Fin 3 → ZMod 3),
    (Profile p.1 p.2 ∧ suppL p.1 = 7) ↔
      ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 3), IsUnit A.det ∧ p = actPair A p₀ := by
  refine ⟨(b₀, h₀), fun p => ?_⟩
  have hsub : Oset ⊆ S7set := by
    rw [Oset, image_subset_iff]
    intro A hA
    rw [mem_Gset] at hA
    rw [mem_S7set, profile_act hA, supp_act hA]
    exact p₀_mem
  have hfib : ∀ q ∈ Gset.image (fun A => actPair A (b₀, h₀)),
      (Gset.filter fun A => actPair A (b₀, h₀) = q).card ≤ 3 := by
    rw [forall_mem_image]
    intro A₀ hA₀G
    have hA₀ : IsUnit A₀.det := (mem_Gset A₀).mp hA₀G
    have hinv : IsUnit A₀⁻¹.det := by
      rw [Matrix.det_nonsing_inv]; exact hA₀.ringInverse
    calc (Gset.filter fun A => actPair A (b₀, h₀) = actPair A₀ (b₀, h₀)).card
        ≤ ({A1 * A₀, A2 * A₀, A₀} : Finset _).card := by
          apply card_le_card
          intro A hA
          rw [mem_filter, mem_Gset] at hA
          have hAu := hA.1
          have hAe := hA.2
          have hS : actPair (A * A₀⁻¹) (b₀, h₀) = (b₀, h₀) := by
            rw [act_mul hAu hinv, hAe, ← act_mul hA₀ hinv, Matrix.mul_nonsing_inv A₀ hA₀, act_one]
          have hSu : IsUnit (A * A₀⁻¹).det := by rw [Matrix.det_mul]; exact hAu.mul hinv
          have eA : A = (A * A₀⁻¹) * A₀ := by rw [mul_assoc, Matrix.nonsing_inv_mul A₀ hA₀, mul_one]
          rcases stab_sub hSu hS with h | h | h <;> rw [h] at eA <;> simp [eA]
      _ ≤ 3 := card_le_three
  have hcard : 3744 ≤ Oset.card := by
    have := card_le_mul_card_image Gset 3 hfib
    rw [card_G] at this
    show 3744 ≤ (Gset.image fun A => actPair A (b₀, h₀)).card
    omega
  have hEq : Oset = S7set := eq_of_subset_of_card_le hsub (by rw [card_S7]; exact hcard)
  constructor
  · intro hp
    have : p ∈ Oset := by rw [hEq, mem_S7set]; exact hp
    rw [Oset, mem_image] at this
    exact this.imp fun A hA => ⟨(mem_Gset A).mp hA.1, hA.2.symm⟩
  · rintro ⟨A, hA, rfl⟩
    rw [profile_act hA, supp_act hA]
    exact p₀_mem

/-- Lemma 4 of the paper (both parts). -/
theorem lemma_4 : Lemma_4 := ⟨lemma_4_counts, lemma_4_orbit⟩

end LeanProofs.OCP.DavenportCodes.L4
