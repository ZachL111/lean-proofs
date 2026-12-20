import LeanProofs.Common.BohrAnalysis
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.RCLike.Basic


open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### Bohr sets -/

theorem mem_bohr {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    x ∈ bohr Γ ρ ↔ ∀ χ ∈ Γ, ‖1 - χ x‖ ≤ ρ := by
  classical
  simp [bohr]

theorem zero_mem_bohr (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : G) ∈ bohr Γ ρ := by
  rw [mem_bohr]
  intro χ _
  simpa using hρ

theorem bohr_nonempty (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) : (bohr Γ ρ).Nonempty :=
  ⟨0, zero_mem_bohr Γ hρ⟩

theorem bohr_mono (Γ : Finset (AddChar G ℂ)) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : bohr Γ ρ ⊆ bohr Γ ρ' := by
  intro x hx
  rw [mem_bohr] at hx ⊢
  exact fun χ hχ => (hx χ hχ).trans h

theorem bohr_anti_freq {Γ Γ' : Finset (AddChar G ℂ)} (h : Γ ⊆ Γ') (ρ : ℝ) : bohr Γ' ρ ⊆ bohr Γ ρ := by
  intro x hx
  rw [mem_bohr] at hx ⊢
  exact fun χ hχ => hx χ (h hχ)

/-- Bohr sets are symmetric: `-V = V`. -/
theorem neg_mem_bohr {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} (hx : x ∈ bohr Γ ρ) :
    -x ∈ bohr Γ ρ := by
  rw [mem_bohr] at hx ⊢
  intro χ hχ
  have h1 : ‖χ x‖ = 1 := AddChar.norm_apply χ x
  have h2 : χ (-x) = conj (χ x) := AddChar.map_neg_eq_conj χ x
  have h3 : (1 : ℂ) - conj (χ x) = conj (1 - χ x) := by simp
  rw [h2, h3, RCLike.norm_conj]
  exact hx χ hχ

/-- `V_s + V_t ⊆ V_{s+t}` (stated for radii; with `s := s * ρ`, `t := t * ρ` it is the paper's form). -/
theorem add_mem_bohr {Γ : Finset (AddChar G ℂ)} {s t : ℝ} {x y : G}
    (hx : x ∈ bohr Γ s) (hy : y ∈ bohr Γ t) : x + y ∈ bohr Γ (s + t) := by
  rw [mem_bohr] at hx hy ⊢
  intro χ hχ
  have h1 : ‖χ x‖ = 1 := AddChar.norm_apply χ x
  have h2 : (1 : ℂ) - χ (x + y) = (1 - χ x) + χ x * (1 - χ y) := by
    rw [AddChar.map_add_eq_mul]; ring
  calc ‖1 - χ (x + y)‖ = ‖(1 - χ x) + χ x * (1 - χ y)‖ := by rw [h2]
    _ ≤ ‖1 - χ x‖ + ‖χ x * (1 - χ y)‖ := norm_add_le _ _
    _ = ‖1 - χ x‖ + ‖1 - χ y‖ := by rw [norm_mul, h1, one_mul]
    _ ≤ s + t := add_le_add (hx χ hχ) (hy χ hχ)

/-- The paper's form: `V_s + V_t ⊆ V_{s+t}` for dilates of `V(Γ, ρ)`. -/
theorem add_mem_bohr_dilate {Γ : Finset (AddChar G ℂ)} {ρ s t : ℝ} {x y : G}
    (hx : x ∈ bohr Γ (s * ρ)) (hy : y ∈ bohr Γ (t * ρ)) : x + y ∈ bohr Γ ((s + t) * ρ) := by
  rw [add_mul]; exact add_mem_bohr hx hy

theorem sub_mem_bohr {Γ : Finset (AddChar G ℂ)} {s t : ℝ} {x y : G}
    (hx : x ∈ bohr Γ s) (hy : y ∈ bohr Γ t) : x - y ∈ bohr Γ (s + t) := by
  rw [sub_eq_add_neg]; exact add_mem_bohr hx (neg_mem_bohr hy)

/-- A Bohr set of radius at least `2` is the whole group. -/
theorem bohr_eq_univ_of_two_le (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 2 ≤ ρ) : bohr Γ ρ = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_bohr]
  intro χ _
  have h1 : ‖χ x‖ = 1 := AddChar.norm_apply χ x
  calc ‖1 - χ x‖ ≤ ‖(1 : ℂ)‖ + ‖χ x‖ := norm_sub_le _ _
    _ = 2 := by rw [h1]; norm_num
    _ ≤ ρ := hρ

/-- The Bohr set of the trivial character is the whole group ("Start with the whole group, using the
trivial character and radius one", Section 6 of `repeated-smoothing`). -/
theorem bohr_trivial {ρ : ℝ} (hρ : 0 ≤ ρ) : bohr ({0} : Finset (AddChar G ℂ)) ρ = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_bohr, mem_singleton]
  rintro χ rfl
  simpa using hρ

theorem isBohrPresentation_trivial : IsBohrPresentation ({0} : Finset (AddChar G ℂ)) 1 :=
  ⟨singleton_nonempty _, one_pos, le_rfl⟩

/-- The whole group with the trivial character is regular. -/
theorem isRegular_trivial {ρ : ℝ} (hρ : 0 < ρ) : IsRegular ({0} : Finset (AddChar G ℂ)) ρ := by
  intro u hu
  have hu' : |u| ≤ 1 / 100 := by simpa using hu
  have h1 : 0 ≤ (1 + u) * ρ := by
    have : -(1 / 100) ≤ u := (abs_le.1 hu').1
    exact mul_nonneg (by linarith) hρ.le
  rw [bohr_trivial h1, bohr_trivial hρ.le]
  have hc : ((univ : Finset G).card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((univ : Finset G).card : ℝ) := by exact_mod_cast Finset.card_pos.2 univ_nonempty
    exact this.ne'
  rw [div_self hc, sub_self, abs_zero]
  positivity

/-! ### `β_S`, `μ_S` -/

theorem card_pos_real : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos

theorem beta_nonneg (S : Finset G) : 0 ≤ beta S := by unfold beta; positivity

theorem beta_pos {S : Finset G} (hS : S.Nonempty) : 0 < beta S := by
  unfold beta
  have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  exact div_pos this card_pos_real

theorem beta_univ : beta (univ : Finset G) = 1 := by
  unfold beta
  rw [Finset.card_univ]
  exact div_self card_pos_real.ne'

theorem mu_apply (S : Finset G) (x : G) [Decidable (x ∈ S)] :
    mu S x = if x ∈ S then (beta S)⁻¹ else 0 := by
  unfold mu
  by_cases h : x ∈ S <;> simp [h]

theorem mu_nonneg (S : Finset G) (x : G) : 0 ≤ mu S x := by
  classical
  rw [mu_apply]
  split_ifs
  · exact inv_nonneg.2 (beta_nonneg S)
  · exact le_rfl

theorem mu_le (S : Finset G) (x : G) : mu S x ≤ (beta S)⁻¹ := by
  classical
  rw [mu_apply]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.2 (beta_nonneg S)

/-- `𝔼 μ_S = 1` for nonempty `S`. -/
theorem expect_mu {S : Finset G} (hS : S.Nonempty) : 𝔼 x, mu S x = 1 := by
  classical
  have hb : beta S ≠ 0 := (beta_pos hS).ne'
  rw [Fintype.expect_eq_sum_div_card]
  have h1 : ∑ x, mu S x = (S.card : ℝ) * (beta S)⁻¹ := by
    simp only [mu_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  unfold beta
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  field_simp

theorem isDensity_mu {S : Finset G} (hS : S.Nonempty) : IsDensity (mu S) :=
  ⟨mu_nonneg S, expect_mu hS⟩

theorem mu_univ (x : G) : mu (univ : Finset G) x = 1 := by
  classical
  rw [mu_apply, beta_univ]; simp

/-! ### Densities and convolution -/

theorem IsDensity.isSubdensity {f : G → ℝ} (hf : IsDensity f) : IsSubdensity f := ⟨hf.1, hf.2.le⟩

theorem conv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) : 0 ≤ conv f g x :=
  Finset.expect_nonneg fun y _ => mul_nonneg (hf y) (hg (x - y))

theorem conv_comm (f g : G → ℝ) (x : G) : conv f g x = conv g f x := by
  unfold conv
  refine Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y => ?_
  simp [mul_comm]

/-- `𝔼 (f * g) = (𝔼 f)(𝔼 g)`. -/
theorem expect_conv (f g : G → ℝ) : 𝔼 x, conv f g x = (𝔼 x, f x) * (𝔼 x, g x) := by
  unfold conv
  rw [Finset.expect_comm, Finset.expect_mul]
  refine Finset.expect_congr rfl fun y _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  exact Fintype.expect_equiv (Equiv.subRight y) _ _ fun x => by simp

theorem IsDensity.conv {f g : G → ℝ} (hf : IsDensity f) (hg : IsDensity g) : IsDensity (conv f g) :=
  ⟨conv_nonneg hf.1 hg.1, by rw [expect_conv, hf.2, hg.2, one_mul]⟩

theorem IsSubdensity.conv {f g : G → ℝ} (hf : IsSubdensity f) (hg : IsDensity g) :
    IsSubdensity (conv f g) :=
  ⟨conv_nonneg hf.1 hg.1, by rw [expect_conv, hg.2, mul_one]; exact hf.2⟩

/-- Convolution with a density preserves a pointwise upper bound: if `f ≤ c` then `f * q ≤ c`. This is the
fact behind "the new cap holds after convolving" in Section 5 of `repeated-smoothing`. -/
theorem conv_le_of_le {f q : G → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) (hq : IsDensity q) (x : G) :
    conv f q x ≤ c := by
  have h1 : conv f q x ≤ 𝔼 y, c * q (x - y) :=
    Finset.expect_le_expect fun y _ => mul_le_mul_of_nonneg_right (hf y) (hq.1 _)
  have h2 : 𝔼 y, c * q (x - y) = c := by
    rw [← Finset.mul_expect]
    have : 𝔼 y, q (x - y) = 𝔼 y, q y :=
      Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y => by simp
    rw [this, hq.2, mul_one]
  exact h1.trans h2.le

/-- Convolution with a density is monotone: `0 ≤ f ≤ g` pointwise gives `f * q ≤ g * q`. -/
theorem conv_le_conv {f g q : G → ℝ} (hfg : ∀ x, f x ≤ g x) (hq : ∀ x, 0 ≤ q x) (x : G) :
    conv f q x ≤ conv g q x :=
  Finset.expect_le_expect fun y _ => mul_le_mul_of_nonneg_right (hfg y) (hq _)

end LeanProofs.FinAnalysis
