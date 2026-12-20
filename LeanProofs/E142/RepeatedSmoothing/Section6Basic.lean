import LeanProofs.Common.Bohr
import LeanProofs.E142.RepeatedSmoothing.Numerics
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# repeated-smoothing, Section 6: constants, translates, the solution count, small Bohr-set facts

Section 6 of the paper (lines 867-993) fixes `c_loc = 2^{-13}/100` and `σ = 100 c_loc = 2^{-13}`
(line 869). This file holds those constants, the count of ordered solutions of `x + z = 2y`, translates of a
finite set, and the inclusions between the dilates used in Section 6.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

/-- `c_loc = 2^{-13}/100` (line 869). -/
noncomputable def cloc : ℝ := (2 : ℝ)⁻¹ ^ 13 / 100

/-- `σ = 100 c_loc = 2^{-13}` (line 869). -/
noncomputable def sig : ℝ := (2 : ℝ)⁻¹ ^ 13

theorem sig_eq : sig = 100 * cloc := by unfold sig cloc; ring

theorem cloc_pos : 0 < cloc := by unfold cloc; norm_num

theorem sig_pos : 0 < sig := by unfold sig; norm_num

theorem cloc_le : cloc ≤ 1 / 200 := by unfold cloc; norm_num

theorem sig_le : sig ≤ 1 / 1000 := by unfold sig; norm_num

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### The number of ordered solutions of `x + z = 2y` -/

/-- The number of ordered triples `(x, y, z) ∈ S³` with `x + z = 2y` (the solutions counted in eq. (26)). -/
noncomputable def threeAPCount [DecidableEq G] (S : Finset G) : ℕ :=
  ((S ×ˢ S ×ˢ S).filter fun p : G × G × G => p.1 + p.2.2 = p.2.1 + p.2.1).card

/-- A progression-free set has only the diagonal solutions (line 982). -/
theorem threeAPCount_le_card [DecidableEq G] {S : Finset G} (hS : ThreeAPFree (S : Set G)) :
    threeAPCount S ≤ S.card := by
  unfold threeAPCount
  have hsub : ((S ×ˢ S ×ˢ S).filter fun p : G × G × G => p.1 + p.2.2 = p.2.1 + p.2.1) ⊆
      S.image (fun y => (y, y, y)) := by
    intro p hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨hx, hy, hz⟩, he⟩ := hp
    have hxy : p.1 = p.2.1 := hS hx hy hz he
    have hzy : p.2.2 = p.2.1 := by rw [hxy] at he; exact add_left_cancel he
    rw [mem_image]
    refine ⟨p.2.1, hy, ?_⟩
    ext <;> simp [hxy, hzy]
  exact (card_le_card hsub).trans card_image_le

/-- Translates and subsets of progression-free sets are progression-free. -/
theorem threeAPFree_of_subset_image_add [DecidableEq G] {S T : Finset G} (hS : ThreeAPFree (S : Set G))
    {t : G} (hT : T ⊆ S.image (· + t)) : ThreeAPFree (T : Set G) := by
  intro a ha b hb c hc h
  obtain ⟨a', ha', rfl⟩ := mem_image.1 (hT ha)
  obtain ⟨b', hb', rfl⟩ := mem_image.1 (hT hb)
  obtain ⟨c', hc', rfl⟩ := mem_image.1 (hT hc)
  have h' : a' + c' = b' + b' := by
    have : a' + c' + (t + t) = b' + b' + (t + t) := by
      calc a' + c' + (t + t) = (a' + t) + (c' + t) := by abel
        _ = (b' + t) + (b' + t) := h
        _ = b' + b' + (t + t) := by abel
    exact add_right_cancel this
  rw [hS ha' hb' hc' h']

theorem card_image_add [DecidableEq G] (S : Finset G) (t : G) : (S.image (· + t)).card = S.card :=
  card_image_of_injective _ (add_left_injective t)

theorem image_add_image_add [DecidableEq G] (S : Finset G) (t u : G) :
    (S.image (· + t)).image (· + u) = S.image (· + (t + u)) := by
  rw [image_image]; congr 1; funext x; simp [add_assoc]

/-- `|(S + t) ∩ T| = #{a ∈ S : a + t ∈ T}`. -/
theorem card_image_add_inter [DecidableEq G] (S T : Finset G) (t : G) :
    (S.image (· + t) ∩ T).card = (S.filter fun a => a + t ∈ T).card := by
  have : S.image (· + t) ∩ T = (S.filter fun a => a + t ∈ T).image (· + t) := by
    ext x; simp only [mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hx⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hx⟩
  rw [this, card_image_of_injective _ (add_left_injective t)]

/-! ### Bohr sets: small facts used in Section 6 -/

theorem card_bohr_pos' (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < (bohr Γ ρ).card :=
  (bohr_nonempty Γ hρ).card_pos

theorem dilate_mono (Γ : Finset (AddChar G ℂ)) {s t ρ : ℝ} (hρ : 0 ≤ ρ) (h : s ≤ t) :
    bohr Γ (s * ρ) ⊆ bohr Γ (t * ρ) :=
  bohr_mono Γ (mul_le_mul_of_nonneg_right h hρ)

/-- A point of `bohr (χ(·/2)) ρ` lies in `bohr Γ (2ρ)`: it is `y + y` with `y ∈ bohr Γ ρ`. -/
theorem mem_bohr_two_of_mem_halfChars (hG : Odd (Fintype.card G)) {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {x : G} (hx : x ∈ bohr (halfChars hG Γ) ρ) : x ∈ bohr Γ (2 * ρ) := by
  classical
  rw [bohr_halfChars hG Γ ρ, mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have := add_mem_bohr hy hy
  rw [two_nsmul]
  convert this using 2; ring

/-- The support of `μ_S ∘ μ_T` lies in `T - S`. -/
theorem mem_sub_of_corr_mu_ne_zero {S T : Finset G} {z : G} (hz : corr (mu S) (mu T) z ≠ 0) :
    ∃ x ∈ S, x + z ∈ T := by
  classical
  by_contra hno
  push_neg at hno
  apply hz
  unfold corr
  refine Finset.expect_eq_zero fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [mu_apply T, if_neg (hno x hx), mul_zero]
  · rw [mu_apply S, if_neg hx, zero_mul]

/-- `supp (μ_V ∘ μ_V) ⊆ V - V ⊆ V(Γ, 2ρ)`. -/
theorem mem_bohr_of_corr_mu_ne_zero {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {z : G}
    (hz : corr (mu (bohr Γ ρ)) (mu (bohr Γ ρ)) z ≠ 0) : z ∈ bohr Γ (2 * ρ) := by
  obtain ⟨x, hx, hxz⟩ := mem_sub_of_corr_mu_ne_zero hz
  have := sub_mem_bohr hxz hx
  rw [add_sub_cancel_left] at this
  convert this using 2; ring

theorem isDensity_corr {f g : G → ℝ} (hf : IsDensity f) (hg : IsDensity g) : IsDensity (corr f g) := by
  refine ⟨fun z => Finset.expect_nonneg fun y _ => mul_nonneg (hf.1 y) (hg.1 _), ?_⟩
  unfold corr
  rw [Finset.expect_comm]
  have : ∀ y : G, 𝔼 x, f y * g (y + x) = f y := by
    intro y
    rw [← Finset.mul_expect]
    have h2 : 𝔼 x, g (y + x) = 𝔼 x, g x :=
      Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => rfl
    rw [h2, hg.2, mul_one]
  simp_rw [this]; exact hf.2

end LeanProofs.E142.RepeatedSmoothing
