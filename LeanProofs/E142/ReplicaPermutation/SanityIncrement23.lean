import LeanProofs.E142.ReplicaPermutation.StatementsIncrement23
import LeanProofs.Common.BohrAnalysisSanity
import LeanProofs.Common.WeightedSiftWeight

/-!
# Non-vacuity witnesses for `StatementsIncrement23.lean` (Lemmas 2.3, 2.4, Theorem 2.6 of `replica-permutation`)

The definitions under these statements are those of `BohrAnalysis.lean` (sanity lemmas in
`BohrAnalysisSanity.lean`) and of `WeightedSiftDefs.lean`, whose bodies are those of
`RepeatedSmoothing/StatementsSift.lean` (sanity lemmas in `RepeatedSmoothing/SiftSanity.lean`; the two sets of
definitions agree by `rfl`, checked below).

* `lemma_2_3_nonvacuous`: `G = ZMod 3`, trivial character, `U = 10`, `q = f = h = 1`.
* `lemma_2_4_nonvacuous`: for every admissible `κ, C₁` and **every** choice of `v_high` and threshold `U₀`, some
  `U ≥ U₀` and some instance meet all hypotheses of `Lemma_2_4_main` (and of `Lemma_2_4_final`): `G = ZMod N`,
  `N` odd with `log N ≥ v_high`, `f = q =` point mass, `β = 1`, `a = log N`.
* `theorem_2_6_nonvacuous`: for every `U ≥ 10` and `0 < ξ < 1/100`, `G = ZMod 3`, `f₀ = q₀ =` point mass,
  `β = 1`, `m₀ = U` (then `v₀ = log 3`).
-/

open scoped BigOperators

namespace LeanProofs.E142.ReplicaPermutation

open LeanProofs.FinAnalysis LeanProofs.FinAnalysis.WSift

/-- Sanity: `J = β (f ∘ h)` unfolds as the paper defines it (line 392). (The bodies of the shared sift definitions
are textually those of `RepeatedSmoothing/StatementsSift.lean`, whose sanity lemmas are in `SiftSanity.lean`.) -/
theorem siftJ_apply {G : Type*} [AddCommGroup G] [Fintype G] (β : ℝ) (f h : G → ℝ) (z : G) :
    siftJ β f h z = β * corr f h z := rfl

theorem lemma_2_3_nonvacuous :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (U : ℝ) (Γ : Finset (AddChar G ℂ)) (r : ℝ)
      (q : G → ℝ) (m : ℝ) (j : ℕ) (β a u ℓ : ℝ) (f h : G → ℝ) (s : ℝ) (p : ℕ),
      Odd (Fintype.card G) ∧ 10 ≤ U ∧ IsBohrPresentation Γ r ∧ IsRegular Γ r ∧
      IsDensity q ∧ HasPointCost q Γ r U m j ∧ 1 ≤ m ∧ (j : ℝ) ≤ U ∧
      0 < β ∧ β ≤ 1 ∧ IsSubdensity f ∧ IsSubdensity h ∧
      (∀ x, β * f x ≤ Real.exp a) ∧ (∀ x, β * h x ≤ Real.exp u) ∧
      Real.exp ℓ ≤ β * 𝔼 x, conv f q x * h x ∧
      omega Γ.card U / 2 ≤ s ∧ s ≤ omega Γ.card U ∧ IsRegular Γ (s * r) ∧ 1 ≤ p := by
  have hcard : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  have hd1 : IsDensity (fun _ : ZMod 3 => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
  have hω : 0 < omega ({0} : Finset (AddChar (ZMod 3) ℂ)).card 10 :=
    omega_pos (by simp) (by norm_num)
  have hconv : ∀ x : ZMod 3, conv (fun _ : ZMod 3 => (1 : ℝ)) (fun _ => 1) x = 1 := fun x => by
    simp [conv]
  refine ⟨ZMod 3, inferInstance, inferInstance, 10, {0}, 1, fun _ => 1, 1, 0, 1, 0, 0, 0,
    fun _ => 1, fun _ => 1, omega ({0} : Finset (AddChar (ZMod 3) ℂ)).card 10, 1,
    by rw [ZMod.card]; exact ⟨1, rfl⟩, le_rfl, isBohrPresentation_trivial, isRegular_trivial one_pos, hd1,
    ⟨fun x _ => ?_, fun x => ?_⟩, le_rfl, by norm_num, one_pos, le_rfl, hd1.isSubdensity,
    hd1.isSubdensity, fun x => by simp, fun x => by simp, ?_, by linarith, le_rfl,
    isRegular_trivial (by rw [mul_one]; exact hω), le_rfl⟩
  · rw [bohr_trivial (by simp)]; exact Finset.mem_univ x
  · rw [bohr_trivial zero_le_one, Finset.card_univ, hcard]
    have : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    exact div_le_div_of_nonneg_right this (by norm_num)
  · simp only [hconv, Real.exp_zero, one_mul, mul_one]
    simp

/-- The hypotheses of `Theorem_2_6` can be met for every `U ≥ 10` and `0 < ξ < 1/100`. -/
theorem theorem_2_6_nonvacuous (U ξ : ℝ) (hU : 10 ≤ U) (hξ : 0 < ξ) (hξ1 : ξ < 1 / 100) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (Γ : Finset (AddChar G ℂ)) (r β : ℝ)
      (f₀ q₀ : G → ℝ) (m₀ : ℝ),
      Odd (Fintype.card G) ∧ IsBohrPresentation Γ r ∧ IsRegular Γ r ∧
      0 < β ∧ β ≤ 1 ∧ IsSubdensity f₀ ∧ (∀ x, β * f₀ x ≤ Real.exp U) ∧
      IsDensity q₀ ∧ (∀ x, q₀ x ≠ 0 → x ∈ bohr Γ r) ∧
      (∀ x, q₀ x / (Fintype.card G : ℝ) ≤ Real.exp m₀ / ((bohr Γ r).card : ℝ)) ∧
      U ≤ m₀ ∧ m₀ ≤ U ^ 3 ∧
      Real.log (1 + ξ) ≤ Real.log (β * l2sq (conv f₀ q₀)) := by
  have hcard : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp [ZMod.card]
  have hg : conv (pointMass : ZMod 3 → ℝ) pointMass = pointMass := funext fun x => conv_pointMass _ x
  have h3U : (3 : ℝ) ≤ Real.exp U := by
    have := Real.add_one_le_exp U; linarith
  refine ⟨ZMod 3, inferInstance, inferInstance, {0}, 1, 1, pointMass, pointMass, U,
    by rw [ZMod.card]; exact ⟨1, rfl⟩, isBohrPresentation_trivial, isRegular_trivial one_pos, one_pos, le_rfl,
    isDensity_pointMass.isSubdensity, fun x => ?_, isDensity_pointMass, fun x _ => ?_, fun x => ?_, le_rfl,
    ?_, ?_⟩
  · rw [one_mul]; exact (pointMass_le x).trans (by rw [hcard]; exact h3U)
  · rw [bohr_trivial zero_le_one]; exact Finset.mem_univ x
  · rw [bohr_trivial zero_le_one, Finset.card_univ]
    exact div_le_div_of_nonneg_right ((pointMass_le x).trans (by rw [hcard]; exact h3U)) (by positivity)
  · exact le_self_pow₀ (by linarith) (by norm_num)
  · rw [hg, one_mul, l2sq_pointMass, hcard]
    exact Real.log_le_log (by linarith) (by linarith)

/-- The hypotheses of `Lemma_2_4_main` (and of `Lemma_2_4_final`) can be met beyond every threshold `U₀` and for
every energy threshold `v_high`, for every `0 < κ ≤ 1` and `C₁ ≥ 1`. -/
theorem lemma_2_4_nonvacuous (κ C₁ vHigh U₀ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC₁ : 1 ≤ C₁) :
    ∃ U : ℝ, U₀ ≤ U ∧
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (β a : ℝ) (f : G → ℝ) (Γ : Finset (AddChar G ℂ))
      (r : ℝ) (q : G → ℝ) (m : ℝ) (j : ℕ),
      Odd (Fintype.card G) ∧ IsSubdensity f ∧ (∀ x, β * f x ≤ Real.exp a) ∧ 0 < β ∧ β ≤ 1 ∧
      a ≤ C₁ * U ∧ IsBohrPresentation Γ r ∧ IsRegular Γ r ∧
      IsDensity q ∧ HasPointCost q Γ r U m j ∧ 1 ≤ m ∧ (j : ℝ) ≤ U / 2 ∧ U ≤ m ∧ m ≤ U ^ 6 ∧
      κ * a ≤ Real.log (β * l2sq (conv f q)) ∧ vHigh ≤ Real.log (β * l2sq (conv f q)) := by
  set V : ℝ := max vHigh 1 with hVdef
  set k : ℕ := ⌈Real.exp V⌉₊ with hkdef
  set N : ℕ := 2 * k + 1 with hNdef
  have hV1 : 1 ≤ V := le_max_right _ _
  have hk : Real.exp V ≤ k := Nat.le_ceil _
  have hk' : (k : ℝ) < Real.exp V + 1 := Nat.ceil_lt_add_one (Real.exp_pos V).le
  have hNr : (N : ℝ) = 2 * k + 1 := by simp [hNdef]
  have hNpos : (0 : ℝ) < N := by rw [hNr]; positivity
  have hcard : (Fintype.card (ZMod N) : ℝ) = N := by simp [ZMod.card]
  have hNlow : Real.exp V ≤ N := by rw [hNr]; linarith [Real.exp_pos V]
  have he2 : (5 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp 2
    have h1 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith
  have heV : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hNup : (N : ℝ) ≤ Real.exp (V + 4) := by
    rw [hNr, Real.exp_add]
    nlinarith
  set U : ℝ := max U₀ (max (V + 4) 10) with hUdef
  have hU0 : U₀ ≤ U := le_max_left _ _
  have hUV : V + 4 ≤ U := le_trans (le_max_left _ _) (le_max_right _ _)
  have hU10 : 10 ≤ U := le_trans (le_max_right _ _) (le_max_right _ _)
  have hNU : (N : ℝ) ≤ Real.exp U := hNup.trans (Real.exp_le_exp.2 hUV)
  have hlogN : Real.log N ≤ U := by
    rw [← Real.log_exp U]; exact Real.log_le_log hNpos hNU
  have hlogNV : V ≤ Real.log N := by
    rw [← Real.log_exp V]; exact Real.log_le_log (Real.exp_pos V) hNlow
  have hg : conv (pointMass : ZMod N → ℝ) pointMass = pointMass := funext fun x => conv_pointMass _ x
  have hv : Real.log (1 * l2sq (conv (pointMass : ZMod N → ℝ) pointMass)) = Real.log N := by
    rw [hg, one_mul, l2sq_pointMass, hcard]
  refine ⟨U, hU0, ZMod N, inferInstance, inferInstance, 1, Real.log N, pointMass, {0}, 1, pointMass, U, 0,
    ?_, isDensity_pointMass.isSubdensity, fun x => ?_, one_pos, le_rfl, ?_, isBohrPresentation_trivial,
    isRegular_trivial one_pos, isDensity_pointMass, ⟨fun x _ => ?_, fun x => ?_⟩, by linarith, ?_, le_rfl,
    ?_, ?_, ?_⟩
  · rw [ZMod.card]; exact ⟨k, by omega⟩
  · rw [one_mul, Real.exp_log hNpos, ← hcard]; exact pointMass_le x
  · nlinarith
  · rw [bohr_trivial (by simp)]; exact Finset.mem_univ x
  · rw [bohr_trivial zero_le_one, Finset.card_univ]
    exact div_le_div_of_nonneg_right ((pointMass_le x).trans (by rw [hcard]; exact hNU)) (by positivity)
  · simp; linarith
  · exact le_self_pow₀ (by linarith) (by norm_num)
  · rw [hv]
    have : 0 ≤ Real.log N := by linarith
    nlinarith
  · rw [hv]; exact le_trans (le_max_left _ _) hlogNV

end LeanProofs.E142.ReplicaPermutation
