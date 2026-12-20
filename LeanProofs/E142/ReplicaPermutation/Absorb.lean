import LeanProofs.Common.EntropyChain
import LeanProofs.E142.ReplicaPermutation.Sanity3


open Finset
open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.Entropy

section Absorb

set_option linter.unusedSectionVars false

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {n : ℕ}

/-- The index box `∏_i [-b_i, b_i] ⊂ ℤ^n`. -/
noncomputable def idxBox (b : Fin n → ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Finset.Icc (-(b i : ℤ)) (b i)

lemma card_idxBox (b : Fin n → ℕ) : ((idxBox b).card : ℝ) = ∏ i, (2 * (b i : ℝ) + 1) :=
  card_intBoxIndex b

lemma card_idxBox_pos (b : Fin n → ℕ) : (0 : ℝ) < (idxBox b).card := by
  rw [card_idxBox]; exact prod_pos fun i _ => by positivity

/-- The group map `k ↦ ∑ k_i g_i`. -/
def axSum (axis : Fin n → Γ) (k : Fin n → ℤ) : Γ := ∑ i, k i • axis i

lemma axSum_add (axis : Fin n → Γ) (k k' : Fin n → ℤ) :
    axSum axis (k + k') = axSum axis k + axSum axis k' := by
  simp [axSum, add_smul, sum_add_distrib]

lemma mem_intBox_iff (axis : Fin n → Γ) (s : Fin n → ℕ) (a : Γ) :
    a ∈ intBox axis s ↔ ∃ k ∈ idxBox s, axSum axis k = a := by
  classical
  unfold intBox idxBox axSum
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := mem_image.1 h
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact mem_image.2 ⟨k, hk, rfl⟩

/-- The law of `∑ U_i g_i` for `U` uniform on the index box is the lifted uniform law. -/
lemma pr_unif_axSum (axis : Fin n → Γ) (b : Fin n → ℕ) [DecidableEq Γ] (a : Γ) :
    pr (fun _ : idxBox b => ((idxBox b).card : ℝ)⁻¹) (fun k => axSum axis k.val) a = liftLaw axis b a := by
  classical
  rw [chain_pr_eq_sum_ite]
  rw [Finset.sum_coe_sort (idxBox b) (fun k => if axSum axis k = a then ((idxBox b).card : ℝ)⁻¹ else 0)]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  unfold liftLaw
  rw [← card_intBoxIndex b]
  unfold idxBox axSum
  rw [div_eq_mul_inv]
  congr!

/-- **Lifted-interval absorption.** For the lifted uniform law on axes `g_i` with integer half-widths `b_i` and a
law `X` supported in the integer box with half-widths `s_i`:
`h_N(X) ≤ log ∏ (2(b_i + s_i) + 1) - log ∏ (2 b_i + 1)`. -/
theorem noiseScore_liftLaw_le (axis : Fin n → Γ) (b s : Fin n → ℕ) {X : Γ → ℝ} (hX : IsLaw X)
    (hsupp : ∀ a, X a ≠ 0 → a ∈ intBox axis s) :
    noiseScore (liftLaw axis b) X ≤
      Real.log (∏ i, (2 * ((b i : ℝ) + s i) + 1)) - Real.log (∏ i, (2 * (b i : ℝ) + 1)) := by
  classical
  set S : Finset Γ := univ.filter fun a => X a ≠ 0 with hS
  set K := idxBox b with hK
  set K' := idxBox (b + s) with hK'
  let P₁ : S → ℝ := fun x => X x.val
  let P₂ : K → ℝ := fun _ => (K.card : ℝ)⁻¹
  have hKpos := card_idxBox_pos b
  have hP₁ : IsLaw P₁ := by
    refine ⟨fun x => hX.1 _, ?_⟩
    show ∑ x : S, X x.val = 1
    rw [Finset.sum_coe_sort S X, hS, sum_filter_ne_zero, hX.2]
  have hP₂ : IsLaw P₂ := by
    refine ⟨fun _ => inv_nonneg.2 hKpos.le, ?_⟩
    show ∑ _ : K, ((K.card : ℝ))⁻¹ = 1
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ hKpos.ne'
  -- an integer coefficient vector for each point of the support
  have hex : ∀ x : S, ∃ k ∈ idxBox s, axSum axis k = x.val := fun x =>
    (mem_intBox_iff axis s x.val).1 (hsupp _ (mem_filter.1 x.2).2)
  choose σ hσ hσsum using hex
  set P := chainProdLaw P₁ P₂ with hPdef
  have hP : IsLaw P := chain_isLaw_prodLaw hP₁ hP₂
  -- the law of `∑ U_i g_i`
  have hprU : ∀ a, pr P₂ (fun k => axSum axis k.val) a = liftLaw axis b a := pr_unif_axSum axis b
  have hentN : ent P₂ (fun k => axSum axis k.val) = entropy (liftLaw axis b) := by
    rw [ent_eq_entropy]; congr 1; funext a; exact hprU a
  -- Step 1: `h_N(X) = I(X; X + N)`
  have hY : ent P (fun ω => ω.1.val + axSum axis ω.2.val) = entropy (lawConv X (liftLaw axis b)) := by
    rw [ent_eq_entropy]
    congr 1
    funext a
    rw [hPdef, chain_pr_prodLaw_add_gen P₁ P₂ (fun x => x.val) (fun k => axSum axis k.val) a]
    simp only [hprU, P₁]
    rw [Finset.sum_coe_sort S (fun x => X x * liftLaw axis b (a - x)), hS, Finset.sum_filter]
    unfold lawConv
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h, zero_mul]
  have hXY : ent P (fun ω => (ω.1.val, ω.1.val + axSum axis ω.2.val)) =
      ent P₁ (fun x => x.val) + entropy (liftLaw axis b) := by
    rw [ent_congr hP _ (fun ω => ((fun x : S => x.val) ω.1, (fun k : K => axSum axis k.val) ω.2))
      fun ω₁ ω₂ => by
        simp only [Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨h1, add_left_cancel h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩]
    rw [hPdef]
    refine (chain_ent_prodLaw_pair hP₁ hP₂ (fun x : S => x.val) (fun k : K => axSum axis k.val)).trans ?_
    rw [hentN]
  have hXv : ent P (fun ω => ω.1.val) = ent P₁ (fun x => x.val) := chain_ent_prodLaw_fst P₁ hP₂.2 _
  have step1 : noiseScore (liftLaw axis b) X =
      minf P (fun ω => ω.1.val) (fun ω => ω.1.val + axSum axis ω.2.val) := by
    unfold noiseScore minf
    rw [hY, hXY, hXv]; ring
  -- Step 2: data processing twice
  have step2 : minf P (fun ω => ω.1.val) (fun ω => ω.1.val + axSum axis ω.2.val) ≤
      minf P (fun ω => σ ω.1) (fun ω => σ ω.1 + ω.2.val) := by
    refine (chain_minf_le_of_det_left hP (fun ω => σ ω.1) _ _ fun ω₁ ω₂ h => ?_).trans
      (chain_minf_le_of_det_right hP _ (fun ω => σ ω.1 + ω.2.val) _ fun ω₁ ω₂ h => ?_)
    · show (ω₁.1 : Γ) = ω₂.1
      rw [← hσsum ω₁.1, ← hσsum ω₂.1]
      exact congrArg (axSum axis) h
    · show (ω₁.1 : Γ) + axSum axis ω₁.2.val = ω₂.1 + axSum axis ω₂.2.val
      rw [← hσsum ω₁.1, ← hσsum ω₂.1, ← axSum_add, ← axSum_add]
      exact congrArg (axSum axis) h
  -- Step 3: `I(K'; K' + U) = H(K' + U) - H(U)`
  have hKZ : ent P (fun ω => (σ ω.1, σ ω.1 + ω.2.val)) = ent P₁ σ + ent P₂ (fun k => k.val) := by
    rw [ent_congr hP _ (fun ω => ((fun x => σ x) ω.1, (fun k : K => k.val) ω.2)) fun ω₁ ω₂ => by
        simp only [Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨h1, add_left_cancel h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩]
    rw [hPdef]
    exact chain_ent_prodLaw_pair hP₁ hP₂ (fun x => σ x) (fun k : K => k.val)
  have hKp : ent P (fun ω => σ ω.1) = ent P₁ σ := chain_ent_prodLaw_fst P₁ hP₂.2 _
  have step3 : minf P (fun ω => σ ω.1) (fun ω => σ ω.1 + ω.2.val) =
      ent P (fun ω => σ ω.1 + ω.2.val) - ent P₂ (fun k => k.val) := by
    unfold minf; rw [hKZ, hKp]; ring
  -- Step 4: `H(U) = log |K|`
  have step4 : ent P₂ (fun k => k.val) = Real.log K.card := by
    rw [ent_congr hP₂ (fun k : K => k.val) (fun k => k) fun k₁ k₂ => Subtype.ext_iff.symm, chain_ent_id]
    unfold entropy
    show ∑ _a : K, Real.negMulLog ((K.card : ℝ))⁻¹ = _
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    have hKpos' : (0 : ℝ) < K.card := hKpos
    field_simp
  -- Step 5: `H(K' + U) ≤ log |K'|`
  have hK'pos := card_idxBox_pos (b + s)
  have step5 : ent P (fun ω => σ ω.1 + ω.2.val) ≤ Real.log K'.card := by
    have hmem : ∀ ω : S × K, σ ω.1 + ω.2.val ∈ K' := by
      intro ω
      have h1 := hσ ω.1
      have h2 := ω.2.2
      simp only [hK, hK', idxBox, Fintype.mem_piFinset, mem_Icc, Pi.add_apply] at h1 h2 ⊢
      intro i
      have := h1 i; have := h2 i
      push_cast
      constructor <;> omega
    have h := ent_le_of_gibbs' hP (fun ω => σ ω.1 + ω.2.val) (fun _ => ((K'.card : ℝ))⁻¹)
      (fun _ => inv_nonneg.2 hK'pos.le) (fun _ _ => inv_pos.2 hK'pos) K' hmem
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hK'pos.ne'])
    refine h.trans (le_of_eq ?_)
    rw [Real.log_inv, neg_neg, ← sum_mul, hP.2, one_mul]
  -- conclusion
  have hcK : (K.card : ℝ) = ∏ i, (2 * (b i : ℝ) + 1) := card_idxBox b
  have hcK' : (K'.card : ℝ) = ∏ i, (2 * ((b i : ℝ) + s i) + 1) := by
    rw [hK', card_idxBox]; simp only [Pi.add_apply, Nat.cast_add]
  rw [step1, ← hcK, ← hcK']
  linarith [step2, step3, step4, step5]

/-- The absorption bound in additive form: `h_N(X) ≤ ∑_i 2 s_i / (2 b_i + 1)`. -/
theorem noiseScore_liftLaw_le_sum (axis : Fin n → Γ) (b s : Fin n → ℕ) {X : Γ → ℝ} (hX : IsLaw X)
    (hsupp : ∀ a, X a ≠ 0 → a ∈ intBox axis s) :
    noiseScore (liftLaw axis b) X ≤ ∑ i, 2 * (s i : ℝ) / (2 * b i + 1) := by
  refine (noiseScore_liftLaw_le axis b s hX hsupp).trans ?_
  have hpos : ∀ i, (0 : ℝ) < 2 * (b i : ℝ) + 1 := fun i => by positivity
  have hpos' : ∀ i, (0 : ℝ) < 2 * ((b i : ℝ) + s i) + 1 := fun i => by positivity
  rw [Real.log_prod (fun i _ => (hpos' i).ne'), Real.log_prod (fun i _ => (hpos i).ne'),
    ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← Real.log_div (hpos' i).ne' (hpos i).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hpos' i) (hpos i))).trans (le_of_eq ?_)
  field_simp
  ring

end Absorb

end LeanProofs.E142.ReplicaPermutation
