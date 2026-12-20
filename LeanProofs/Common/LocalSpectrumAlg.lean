import LeanProofs.Common.BohrBasic
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# Signed products of characters (for the local spectrum lemma)

RS Lemma 2 (lines 201-235), the combinatorial part: signed products `sprod ε = ∏_χ χ^{ε(χ)}` with
exponents in `{0, 1, -1}` (encoded by `Fin 3`), sets dissociated modulo a set `Q` of characters
(`DissocMod`), the maximality step `exists_eq_mul_sprod_of_not_dissocMod` (RS line 223: "Every desired
character is a member of `Q` times a signed product of the selected characters by maximality and the
symmetry of `Q`"), and `norm_one_sub_sprod_le` (a signed product of `|S|` characters, each within `η` of
one at `x`, is within `|S| η` of one).
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### Signed products of characters -/

/-- The factor of a signed product: `χ^0 = 1`, `χ^1 = χ`, `χ^{-1} = χ⁻¹`, indexed by `Fin 3`
(`0 ↦ 1`, `1 ↦ χ`, `2 ↦ χ⁻¹`). -/
def sel (χ : AddChar G ℂ) (e : Fin 3) : AddChar G ℂ :=
  if e = 0 then 1 else if e = 1 then χ else χ⁻¹

@[simp] theorem sel_zero (χ : AddChar G ℂ) : sel χ 0 = 1 := rfl
@[simp] theorem sel_one (χ : AddChar G ℂ) : sel χ 1 = χ := rfl
@[simp] theorem sel_two (χ : AddChar G ℂ) : sel χ 2 = χ⁻¹ := rfl

/-- The signed product `∏_χ χ^{ε(χ)}` for exponents `ε : AddChar G ℂ → Fin 3` (read as `0, 1, -1`). -/
noncomputable def sprod (ε : AddChar G ℂ → Fin 3) : AddChar G ℂ := ∏ χ, sel χ (ε χ)

/-- The sign swap `1 ↔ -1` of an exponent. -/
def negE (e : Fin 3) : Fin 3 := if e = 0 then 0 else if e = 1 then 2 else 1

theorem sel_negE (χ : AddChar G ℂ) (e : Fin 3) : sel χ (negE e) = (sel χ e)⁻¹ := by
  fin_cases e <;> simp [sel, negE]

theorem sprod_negE (ε : AddChar G ℂ → Fin 3) : sprod (fun χ => negE (ε χ)) = (sprod ε)⁻¹ := by
  unfold sprod
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun χ _ => sel_negE χ (ε χ)

theorem sprod_zero : sprod (fun _ : AddChar G ℂ => (0 : Fin 3)) = 1 := by
  simp [sprod]

/-- `S` is dissociated modulo `Q`: no nonempty product of distinct members of `S` with exponents `±1` lies
in `Q` (RS line 214). Exponent functions vanish off `S`. -/
def DissocMod (Q : Set (AddChar G ℂ)) (S : Finset (AddChar G ℂ)) : Prop :=
  ∀ ε : AddChar G ℂ → Fin 3, (∀ χ, χ ∉ S → ε χ = 0) → ε ≠ 0 → sprod ε ∉ Q

theorem DissocMod.mono {Q : Set (AddChar G ℂ)} {S T : Finset (AddChar G ℂ)} (hS : DissocMod Q S)
    (hTS : T ⊆ S) : DissocMod Q T :=
  fun ε hε hne => hS ε (fun χ hχ => hε χ fun h => hχ (hTS h)) hne

/-- Splitting a signed product at one character. -/
theorem sprod_eq_sel_mul (ε : AddChar G ℂ → Fin 3) (χ₀ : AddChar G ℂ) :
    sprod ε = sel χ₀ (ε χ₀) * sprod (Function.update ε χ₀ 0) := by
  unfold sprod
  rw [← Finset.mul_prod_erase univ _ (mem_univ χ₀), ← Finset.mul_prod_erase univ _ (mem_univ χ₀)]
  simp only [Function.update_self, sel_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun χ hχ => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hχ)]

/-- Maximality (RS line 223): if `S` is dissociated modulo a symmetric `Q` and `insert χ₀ S` is not, then
`χ₀` is a member of `Q` times a signed product of members of `S`. -/
theorem exists_eq_mul_sprod_of_not_dissocMod {Q : Set (AddChar G ℂ)}
    (hQ : ∀ ψ ∈ Q, ψ⁻¹ ∈ Q) {S : Finset (AddChar G ℂ)} (hS : DissocMod Q S) {χ₀ : AddChar G ℂ}
    (hins : ¬ DissocMod Q (insert χ₀ S)) :
    ∃ ψ ∈ Q, ∃ ε : AddChar G ℂ → Fin 3, (∀ χ, χ ∉ S → ε χ = 0) ∧ χ₀ = ψ * sprod ε := by
  unfold DissocMod at hins
  push Not at hins
  obtain ⟨ε, hεsupp, hεne, hεQ⟩ := hins
  set ε' := Function.update ε χ₀ 0 with hε'
  have hε'supp : ∀ χ, χ ∉ S → ε' χ = 0 := by
    intro χ hχ
    by_cases h : χ = χ₀
    · rw [h, hε', Function.update_self]
    · rw [hε', Function.update_of_ne h]
      exact hεsupp χ (by rw [mem_insert]; push Not; exact ⟨h, hχ⟩)
  have hsplit := sprod_eq_sel_mul ε χ₀
  rw [← hε'] at hsplit
  have hneg_supp : ∀ χ, χ ∉ S → negE (ε' χ) = 0 := by
    intro χ hχ; rw [hε'supp χ hχ]; rfl
  have hval : ε χ₀ = 0 ∨ ε χ₀ = 1 ∨ ε χ₀ = 2 := by
    rcases ε χ₀ with ⟨v, hv⟩
    interval_cases v <;> simp
  rcases hval with h0 | h1 | h2
  · exfalso
    have hεε' : ε = ε' := by
      funext χ
      by_cases h : χ = χ₀
      · rw [h, h0, hε', Function.update_self]
      · rw [hε', Function.update_of_ne h]
    exact hS ε (by rw [hεε']; exact hε'supp) hεne hεQ
  · rw [h1, sel_one] at hsplit
    refine ⟨sprod ε, hεQ, fun χ => negE (ε' χ), hneg_supp, ?_⟩
    rw [sprod_negE, hsplit, mul_inv_cancel_right]
  · rw [h2, sel_two] at hsplit
    refine ⟨(sprod ε)⁻¹, hQ _ hεQ, ε', hε'supp, ?_⟩
    rw [hsplit, mul_inv_rev, inv_inv, mul_comm (sprod ε')⁻¹ χ₀, inv_mul_cancel_right]

/-! ### Characters near one -/

theorem norm_one_sub_mul_apply_le (ψ φ : AddChar G ℂ) (x : G) :
    ‖1 - (ψ * φ) x‖ ≤ ‖1 - ψ x‖ + ‖1 - φ x‖ := by
  have h1 : ‖ψ x‖ = 1 := AddChar.norm_apply ψ x
  have h2 : (1 : ℂ) - (ψ * φ) x = (1 - ψ x) + ψ x * (1 - φ x) := by
    rw [AddChar.mul_apply]; ring
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, h1, one_mul]

theorem norm_one_sub_prod_apply_le {ι : Type*} (s : Finset ι) (ψ : ι → AddChar G ℂ) (x : G) :
    ‖1 - (∏ i ∈ s, ψ i) x‖ ≤ ∑ i ∈ s, ‖1 - ψ i x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (norm_one_sub_mul_apply_le _ _ x).trans (by linarith)

theorem norm_one_sub_inv_apply (χ : AddChar G ℂ) (x : G) : ‖1 - χ⁻¹ x‖ = ‖1 - χ x‖ := by
  rw [AddChar.inv_apply, AddChar.map_neg_eq_conj]
  have : (1 : ℂ) - conj (χ x) = conj (1 - χ x) := by simp
  rw [this, RCLike.norm_conj]

theorem norm_one_sub_sel_apply_le (χ : AddChar G ℂ) (e : Fin 3) (x : G) :
    ‖1 - sel χ e x‖ ≤ if e = 0 then 0 else ‖1 - χ x‖ := by
  fin_cases e
  · simp [sel]
  · simp [sel]
  · have : sel χ 2 = χ⁻¹ := rfl
    simp only [Fin.reduceFinMk, Fin.isValue] at *
    rw [this, norm_one_sub_inv_apply]
    simp

/-- A signed product of characters supported on `S`, each within `η` of one at `x`, is within
`|S| η` of one at `x`. -/
theorem norm_one_sub_sprod_le {S : Finset (AddChar G ℂ)} {ε : AddChar G ℂ → Fin 3}
    (hε : ∀ χ, χ ∉ S → ε χ = 0) {x : G} {η : ℝ} (hx : ∀ χ ∈ S, ‖1 - χ x‖ ≤ η) (hη : 0 ≤ η) :
    ‖1 - sprod ε x‖ ≤ S.card * η := by
  classical
  unfold sprod
  refine (norm_one_sub_prod_apply_le _ _ x).trans ?_
  calc ∑ χ, ‖1 - sel χ (ε χ) x‖ ≤ ∑ χ, (if χ ∈ S then η else 0) := by
        refine Finset.sum_le_sum fun χ _ => (norm_one_sub_sel_apply_le χ (ε χ) x).trans ?_
        by_cases hχ : χ ∈ S
        · rw [if_pos hχ]; split_ifs
          · exact hη
          · exact hx χ hχ
        · rw [if_neg hχ, hε χ hχ, if_pos rfl]
    _ = S.card * η := by
        rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

end LeanProofs.FinAnalysis
