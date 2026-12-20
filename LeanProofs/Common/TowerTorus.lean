import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Torus towers, shared leaves: averaging over translates and the distance lemma

Leaves of the transfer from a torus set with a height inequality to three-term progression-free sets of
integers (signed-tower Section 6; the same argument in premarked-tower, slope-memory-tower,
two-regime-tower Section 5 and tower-interpolation Section 6).

* `exists_translate_card_ge`: in a group with a translation-invariant probability measure, some translate
  `θ` puts at least `|s| μ(A)` of the points `c i + θ` in `A` (first moment method).
* `volume_univ_pi`: `|S^B| = |S|^B` on the torus `(𝕋^d)^B`.
* `one_div_le_norm_coe_div`: `‖a/Q‖_𝕋 ≥ 1/Q` when `Q ∤ a`.
* `exists_first_nondvd`: for `0 < |Δ| < Q^h` there is `j < h` with `Δ = Q^j a`, `Q ∤ a`.
-/

namespace LeanProofs

open MeasureTheory
open scoped ENNReal

/-- The uniform probability measure on `𝕋 = ℝ/ℤ`. -/
instance unitAddCircle_isProbabilityMeasure : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The torus `𝕋^d = (ℝ/ℤ)^d` with its uniform probability measure (`volume`). -/
abbrev Torus (d : ℕ) := Fin d → UnitAddCircle

instance torusBlocks_isAddLeftInvariant (B d : ℕ) :
    (volume : Measure (Fin B → Torus d)).IsAddLeftInvariant := by
  have : ∀ _ : Fin B, (volume : Measure (Torus d)).IsAddLeftInvariant := fun _ => inferInstance
  exact Measure.pi.isAddLeftInvariant _

open Classical in
/-- First moment method for translates. -/
theorem exists_translate_card_ge {G ι : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {A : Set G} (hA : MeasurableSet A) (s : Finset ι) (c : ι → G) :
    ∃ θ : G, (s.card : ℝ≥0∞) * μ A ≤ ((s.filter (fun i => c i + θ ∈ A)).card : ℝ≥0∞) := by
  set f : G → ℝ≥0∞ := fun θ => ∑ i ∈ s, ((fun θ => c i + θ) ⁻¹' A).indicator 1 θ with hfdef
  have hf : ∀ θ, f θ = ((s.filter (fun i => c i + θ ∈ A)).card : ℝ≥0∞) := by
    intro θ
    simp only [hfdef, Finset.card_filter, Nat.cast_sum, Set.indicator_apply, Set.mem_preimage]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hint : ∫⁻ θ, f θ ∂μ = s.card * μ A := by
    rw [hfdef, lintegral_finsetSum]
    · have : ∀ i ∈ s, ∫⁻ θ, ((fun θ => c i + θ) ⁻¹' A).indicator 1 θ ∂μ = μ A := by
        intro i _
        rw [lintegral_indicator_one (measurable_const_add (c i) hA)]
        exact measure_preimage_add μ (c i) A
      rw [Finset.sum_congr rfl this]; simp
    · intro i _
      exact measurable_one.indicator (measurable_const_add (c i) hA)
  have hfin : ∫⁻ θ, f θ ∂μ ≠ ∞ := by
    rw [hint]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top μ A)
  obtain ⟨θ, hθ⟩ := exists_lintegral_le (μ := μ) hfin
  exact ⟨θ, by rw [← hint, ← hf]; exact hθ⟩

/-- `|S^B| = |S|^B`. -/
theorem volume_univ_pi {B d : ℕ} (S : Set (Torus d)) :
    volume (Set.univ.pi (fun _ : Fin B => S)) = volume S ^ B := by
  rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `‖a/Q‖_𝕋 ≥ 1/Q` when `Q ∤ a`. -/
theorem one_div_le_norm_coe_div {Q : ℕ} (hQ : 0 < Q) {a : ℤ} (ha : ¬ (Q : ℤ) ∣ a) :
    1 / (Q : ℝ) ≤ ‖(((a : ℝ) / Q : ℝ) : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  set n := round ((a : ℝ) / Q)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hne : a - n * Q ≠ 0 := by
    intro h; apply ha; exact ⟨n, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((a - n * Q : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have e : (a : ℝ) / Q - n = ((a - n * Q : ℤ) : ℝ) / Q := by push_cast; field_simp
  rw [e, abs_div, abs_of_pos hQr]
  exact div_le_div_of_nonneg_right h1 hQr.le

/-- For `0 < |Δ| < Q^h` (`Q ≥ 2`) there is `j < h` with `Δ = Q^j a` and `Q ∤ a`. -/
theorem exists_first_nondvd {Q h : ℕ} (hQ : 2 ≤ Q) {Δ : ℤ} (hΔ : Δ ≠ 0) (hlt : |Δ| < (Q : ℤ) ^ h) :
    ∃ j < h, ∃ a : ℤ, Δ = (Q : ℤ) ^ j * a ∧ ¬ (Q : ℤ) ∣ a := by
  classical
  have hex : ∃ j, ¬ (Q : ℤ) ^ j ∣ Δ := by
    refine ⟨h, fun hd => ?_⟩
    have := Int.le_of_dvd (abs_pos.2 hΔ) ((dvd_abs _ _).2 hd)
    linarith
  set k := Nat.find hex with hk
  have hk0 : k ≠ 0 := by
    intro h0; have := Nat.find_spec hex; rw [← hk, h0] at this; simp at this
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk0
  have hdj : (Q : ℤ) ^ j ∣ Δ := by
    have := Nat.find_min hex (show j < k by omega); push_neg at this; exact this
  obtain ⟨a, ha⟩ := hdj
  have hjh : j + 1 ≤ h := by
    by_contra hc
    have : (Q : ℤ) ^ h ∣ Δ := by
      have := Nat.find_min hex (show h < k by omega); push_neg at this; exact this
    have hle := Int.le_of_dvd (abs_pos.2 hΔ) ((dvd_abs _ _).2 this)
    linarith
  refine ⟨j, by omega, a, ha, fun hQa => ?_⟩
  have := Nat.find_spec hex
  rw [← hk, hj] at this
  apply this
  obtain ⟨b, hb⟩ := hQa
  exact ⟨b, by rw [ha, hb]; ring⟩

/-- An odd `Q` that does not divide `a` does not divide `2^e a`. -/
theorem not_dvd_two_pow_mul {Q : ℕ} (hQ : Odd Q) (e : ℕ) {a : ℤ} (ha : ¬ (Q : ℤ) ∣ a) :
    ¬ (Q : ℤ) ∣ (2 ^ e : ℕ) * a := by
  intro h
  have hc : IsCoprime (Q : ℤ) ((2 ^ e : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right e (Nat.coprime_comm.1 (Nat.coprime_two_left.2 hQ)))
  exact ha (hc.dvd_of_dvd_mul_left h)

end LeanProofs
