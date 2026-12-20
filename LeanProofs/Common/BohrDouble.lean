import LeanProofs.Common.BohrBasic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

/-!
# The doubling map `2·V` in a group of odd order

RS lines 165-167: "The image `2·V` under the doubling automorphism is a Bohr set of the same rank and radius
with characters `x ↦ χ(x/2)`. This operation commutes with dilation."

* `doubleEquiv hG : G ≃+ G`, `x ↦ 2 • x`, for `hG : Odd (Fintype.card G)`;
* `halfChar hG χ = χ(·/2)`, `halfChars hG Γ` its image of `Γ`;
* `card_halfChars`: same rank; `bohr_halfChars`: `V({χ(·/2)}, ρ) = 2·V(Γ, ρ)` for every radius, hence
  `bohr_halfChars_dilate`: `(2·V)_t = 2·V_t`; `card_bohr_halfChars`: `|2·V| = |V|`;
  `IsBohrPresentation.halfChars`: same radius; `isRegularC_halfChars_iff`: same regularity.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### The doubling map in a group of odd order -/

/-- In a group of odd order, `2 • x = 0` forces `x = 0`. -/
theorem eq_zero_of_two_nsmul_eq_zero (hG : Odd (Fintype.card G)) {x : G} (hx : 2 • x = 0) : x = 0 := by
  have h1 : addOrderOf x ∣ Fintype.card G := addOrderOf_dvd_card
  have h2 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero hx
  have hc : (Fintype.card G).Coprime 2 := Nat.coprime_two_right.2 hG
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hc h1 h2)

/-- Doubling `x ↦ 2 • x` as an additive endomorphism. -/
def doubleHom : G →+ G where
  toFun x := 2 • x
  map_zero' := smul_zero 2
  map_add' x y := smul_add 2 x y

theorem doubleHom_injective (hG : Odd (Fintype.card G)) : Function.Injective (doubleHom (G := G)) :=
  (injective_iff_map_eq_zero _).2 fun _ hx => eq_zero_of_two_nsmul_eq_zero hG hx

/-- The doubling automorphism of a group of odd order (RS line 165). -/
noncomputable def doubleEquiv (hG : Odd (Fintype.card G)) : G ≃+ G :=
  AddEquiv.ofBijective doubleHom
    ⟨doubleHom_injective hG, Finite.injective_iff_surjective.1 (doubleHom_injective hG)⟩

@[simp] theorem doubleEquiv_apply (hG : Odd (Fintype.card G)) (x : G) : doubleEquiv hG x = 2 • x := rfl

theorem two_nsmul_doubleEquiv_symm (hG : Odd (Fintype.card G)) (x : G) :
    2 • (doubleEquiv hG).symm x = x :=
  (doubleEquiv hG).apply_symm_apply x

/-- The character `x ↦ χ(x/2)`. -/
noncomputable def halfChar (hG : Odd (Fintype.card G)) (χ : AddChar G ℂ) : AddChar G ℂ :=
  χ.compAddMonoidHom (doubleEquiv hG).symm.toAddMonoidHom

theorem halfChar_apply (hG : Odd (Fintype.card G)) (χ : AddChar G ℂ) (x : G) :
    halfChar hG χ x = χ ((doubleEquiv hG).symm x) := rfl

theorem halfChar_apply_two_nsmul (hG : Odd (Fintype.card G)) (χ : AddChar G ℂ) (x : G) :
    halfChar hG χ (2 • x) = χ x := by
  rw [halfChar_apply, ← doubleEquiv_apply hG, AddEquiv.symm_apply_apply]

theorem halfChar_injective (hG : Odd (Fintype.card G)) : Function.Injective (halfChar (G := G) hG) := by
  intro χ χ' h
  ext x
  have := congrArg (fun ψ : AddChar G ℂ => ψ (2 • x)) h
  simpa only [halfChar_apply_two_nsmul] using this

/-- The characters `{x ↦ χ(x/2) : χ ∈ Γ}` presenting `2·V(Γ, ρ)` (RS line 166). -/
noncomputable def halfChars (hG : Odd (Fintype.card G)) (Γ : Finset (AddChar G ℂ)) :
    Finset (AddChar G ℂ) :=
  Γ.map ⟨halfChar hG, halfChar_injective hG⟩

/-- `2·V` has the same rank. -/
theorem card_halfChars (hG : Odd (Fintype.card G)) (Γ : Finset (AddChar G ℂ)) :
    (halfChars hG Γ).card = Γ.card :=
  Finset.card_map _

/-- `2·V(Γ, ρ) = V({χ(·/2)}, ρ)`, for every radius `ρ`. With `ρ := t * ρ` this is `(2·V)_t = 2·V_t`
(RS line 167: "This operation commutes with dilation"). -/
theorem bohr_halfChars [DecidableEq G] (hG : Odd (Fintype.card G)) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    bohr (halfChars hG Γ) ρ = (bohr Γ ρ).image (fun x => 2 • x) := by
  classical
  ext x
  simp only [mem_image, mem_bohr, halfChars, forall_mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro h
    refine ⟨(doubleEquiv hG).symm x, ?_, two_nsmul_doubleEquiv_symm hG x⟩
    intro χ hχ
    have := h χ hχ
    rwa [halfChar_apply] at this
  · rintro ⟨y, hy, rfl⟩ χ hχ
    rw [halfChar_apply_two_nsmul]
    exact hy χ hχ

/-- `(2·V)_t = 2·V_t` in the dilate notation: `V({χ(·/2)}, tρ) = 2·V(Γ, tρ)`. -/
theorem bohr_halfChars_dilate [DecidableEq G] (hG : Odd (Fintype.card G)) (Γ : Finset (AddChar G ℂ)) (ρ t : ℝ) :
    bohr (halfChars hG Γ) (t * ρ) = (bohr Γ (t * ρ)).image (fun x => 2 • x) :=
  bohr_halfChars hG Γ (t * ρ)

/-- `|2·V| = |V|` (at every radius). -/
theorem card_bohr_halfChars (hG : Odd (Fintype.card G)) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    (bohr (halfChars hG Γ) ρ).card = (bohr Γ ρ).card := by
  classical
  rw [bohr_halfChars]
  exact Finset.card_image_of_injective _ (doubleHom_injective hG)

/-- `2·V` is a Bohr presentation of the same rank and radius. -/
theorem IsBohrPresentation.halfChars (hG : Odd (Fintype.card G)) {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (h : IsBohrPresentation Γ ρ) : IsBohrPresentation (halfChars hG Γ) ρ :=
  ⟨h.1.map, h.2.1, h.2.2⟩

/-- `2·V` is `C`-regular exactly when `V` is. -/
theorem isRegularC_halfChars_iff (hG : Odd (Fintype.card G)) (C : ℝ) (Γ : Finset (AddChar G ℂ))
    (ρ : ℝ) : IsRegularC C (halfChars hG Γ) ρ ↔ IsRegularC C Γ ρ := by
  unfold IsRegularC
  simp only [card_halfChars, card_bohr_halfChars]

theorem isRegular_halfChars_iff (hG : Odd (Fintype.card G)) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    IsRegular (halfChars hG Γ) ρ ↔ IsRegular Γ ρ :=
  isRegularC_halfChars_iff hG 100 Γ ρ

end LeanProofs.FinAnalysis
