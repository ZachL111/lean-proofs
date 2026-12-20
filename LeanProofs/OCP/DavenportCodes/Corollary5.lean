import LeanProofs.OCP.DavenportCodes.Theorem2Bounds
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real


namespace LeanProofs.OCP.DavenportCodes

open Finset

/-- The coordinate generator `e_i` of `(ℤ/9ℤ)^m`. -/
def unit9 {m : ℕ} (i : Fin m) : Fin m → ZMod 9 := Pi.single i 1

theorem sum_signed_units {m : ℕ} (ε : Fin m → ℤ) : ∑ i, ε i • unit9 i = fun i => (ε i : ZMod 9) := by
  funext j
  simp [unit9, Finset.sum_apply, Pi.single_apply]

theorem signed9 {e : ℤ} (he : e = -1 ∨ e = 0 ∨ e = 1) :
    ((e : ZMod 9) = 0 ∨ (e : ZMod 9) = 1 ∨ (e : ZMod 9) = -1) ∧ ((e : ZMod 9) = 0 → e = 0) := by
  rcases he with rfl | rfl | rfl <;> decide

/-- The nine-cycle code condition for a kernel is dissociation of the images of the generators. -/
theorem code_iff {m : ℕ} {G : Type} [AddCommGroup G] (ψ : (Fin m → ZMod 9) →+ G) :
    IsNineCycleCode ψ.ker ↔ Dissociated (fun i => ψ (unit9 i)) := by
  constructor
  · intro hc ε hε hs
    have hx : ψ (fun i => (ε i : ZMod 9)) = 0 := by
      rw [← sum_signed_units, map_sum, ← hs]
      exact Finset.sum_congr rfl fun i _ => map_zsmul ψ (ε i) (unit9 i)
    by_contra hne
    have hx0 : (fun i => (ε i : ZMod 9)) ≠ 0 := by
      intro h
      apply hne
      funext i
      exact (signed9 (hε i)).2 (congrFun h i)
    obtain ⟨i, h1, h2, h3⟩ := hc _ hx 0 (AddSubgroup.zero_mem _) hx0
    simp only [Pi.zero_apply, sub_zero] at h1 h2 h3
    rcases (signed9 (hε i)).1 with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  · intro hd x hx y hy hxy
    by_contra hcon
    push Not at hcon
    let d : Fin m → ZMod 9 := x - y
    have hd3 : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = -1 := by
      intro i
      by_cases h0 : d i = 0
      · exact Or.inl h0
      by_cases h1 : d i = 1
      · exact Or.inr (Or.inl h1)
      exact Or.inr (Or.inr (hcon i h0 h1))
    let ε : Fin m → ℤ := fun i => if d i = 0 then 0 else if d i = 1 then 1 else -1
    have hε : IsSigned ε := fun i => by
      simp only [ε]; split_ifs <;> simp
    have hcast : (fun i => (ε i : ZMod 9)) = d := by
      funext i
      simp only [ε]
      rcases hd3 i with h | h | h <;> simp [h] <;> decide
    have hs : ∑ i, ε i • ψ (unit9 i) = 0 := by
      have : ψ (fun i => (ε i : ZMod 9)) = 0 := by
        rw [hcast]
        exact ψ.ker.sub_mem hx hy
      rw [← sum_signed_units, map_sum] at this
      rw [← this]
      exact (Finset.sum_congr rfl fun i _ => map_zsmul ψ (ε i) (unit9 i)).symm
    have := hd ε hε hs
    apply hxy
    have hd0 : d = 0 := by rw [← hcast, this]; funext i; simp
    exact sub_eq_zero.mp hd0

theorem card_G39 (r s : ℕ) : Nat.card (G39 r s) = 3 ^ r * 9 ^ s := by
  simp [G39]

/-- A code with quotient `C_3^r ⊕ C_9^s` has length `m ≤ r + 4s` and `|H| 3^r 9^s = 9^m`. -/
theorem code_facts {m r s : ℕ} {H : AddSubgroup (Fin m → ZMod 9)} (hc : IsNineCycleCode H)
    (hq : HasQuotient H r s) : m ≤ r + 4 * s ∧ 3 ^ r * 9 ^ s * Nat.card H = 9 ^ m := by
  obtain ⟨φ⟩ := hq
  let ψ : (Fin m → ZMod 9) →+ G39 r s := φ.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  have hker : ψ.ker = H := by
    ext x
    simp [ψ, AddMonoidHom.mem_ker, QuotientAddGroup.eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rw [← hker] at hc
    exact GroupAlgebra.length_le ((code_iff ψ).mp hc)
  · have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [Nat.card_congr φ.toEquiv, card_G39] at h
    rw [← h]
    simp [Nat.card_fun, Nat.card_zmod]

/-- The homomorphism `x ↦ ∑ x_i g_i` from `(ℤ/9ℤ)^m`. -/
noncomputable def sumHom {m r s : ℕ} (g : Fin m → G39 r s) : (Fin m → ZMod 9) →+ G39 r s :=
  ∑ i, (ZMod.lift 9 ⟨zmultiplesHom (G39 r s) (g i), by
    show (9 : ℤ) • g i = 0
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, Prod.fst_zero, Pi.zero_apply]
      generalize (g i).1 j = a; revert a; decide
    · simp only [Prod.smul_snd, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply]
      generalize (g i).2 j = a; revert a; decide⟩).comp (Pi.evalAddMonoidHom (fun _ => ZMod 9) i)

theorem sumHom_unit {m r s : ℕ} (g : Fin m → G39 r s) (i : Fin m) : sumHom g (unit9 i) = g i := by
  classical
  simp only [sumHom, AddMonoidHom.finset_sum_apply, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply,
    unit9, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [if_true]
    have : (1 : ZMod 9) = ((1 : ℤ) : ZMod 9) := by simp
    rw [this, ZMod.lift_coe]
    simp
  · intro j _ hj
    simp [hj]
  · simp

theorem corollary_5 : Corollary_5 := by
  refine ⟨?_, ?_⟩
  · intro m r s H hc hq hrs
    obtain ⟨hm, hcard⟩ := code_facts hc hq
    have h9 : (9 : ℝ) ^ m = 3 ^ r * 9 ^ s * (Nat.card H : ℝ) := by exact_mod_cast hcard.symm
    have hH : (Nat.card H : ℝ) = (3 : ℝ) ^ ((2 * m : ℝ) - (r + 2 * s)) := by
      rw [Real.rpow_sub (by norm_num)]
      have e1 : (3 : ℝ) ^ (2 * m : ℝ) = 9 ^ m := by
        rw [show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]; norm_num
      have e2 : (3 : ℝ) ^ ((r : ℝ) + 2 * s) = 3 ^ r * 9 ^ s := by
        rw [show ((r : ℝ) + 2 * s) = ((r + 2 * s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_add,
          pow_mul]; norm_num
      rw [e1, e2, h9]
      field_simp
    have h81 : (81 : ℝ) ^ ((m : ℝ) / 3) = (3 : ℝ) ^ (4 * (m : ℝ) / 3) := by
      rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [hH, h81]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (m : ℝ) ≤ r + 4 * s := by exact_mod_cast hm
    have : (2 * s : ℝ) ≤ r := by exact_mod_cast hrs
    linarith
  · intro r s hrs
    refine ⟨?_, fun m H hc hq => (code_facts hc hq).1⟩
    obtain ⟨g, hg, hgen⟩ := exists_generating hrs
    have hsurj : Function.Surjective (sumHom g) := by
      intro x
      have hle : AddSubgroup.closure (Set.range g) ≤ (sumHom g).range := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨unit9 i, sumHom_unit g i⟩
      exact hle (hgen x)
    refine ⟨(sumHom g).ker, ?_, ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj⟩⟩
    rw [code_iff]
    simpa [sumHom_unit] using hg

end LeanProofs.OCP.DavenportCodes
