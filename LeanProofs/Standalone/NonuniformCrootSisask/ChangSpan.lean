import LeanProofs.Standalone.NonuniformCrootSisask.SanityMain
import Mathlib.FieldTheory.Finite.Basic

/-!
# Lemma 4.2(2) of nonuniform-croot-sisask: maximal dissociated sets span (source lines 593-607)

`Γ ⊆ span_{-1,0,1}(Λ)` for a maximal dissociated `Λ ⊆ Γ`; in `F_p^{n_p}` (`p ≥ 3` prime), `F_p`-independent sets are
dissociated and a maximal `F_p`-independent `Λ ⊆ Γ` has `Γ ⊆ span_{F_p}(Λ)`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

section General

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem maxDissociated_span {Λ Γ : Finset (AddChar G ℂ)} (h : IsMaxDissociatedIn Λ Γ) :
    (Γ : Set (AddChar G ℂ)) ⊆ (Λ.mulSpan : Set (AddChar G ℂ)) := by
  classical
  obtain ⟨hΛΓ, hdis, hmax⟩ := h
  intro γ hγ
  by_cases hγΛ : γ ∈ Λ
  · exact Finset.subset_mulSpan hγΛ
  have hnot : ¬ IsDissociated (insert γ Λ) := by
    intro hd
    have := hmax (insert γ Λ) (subset_insert _ _) (insert_subset hγ hΛΓ) hd
    exact hγΛ (this ▸ mem_insert_self γ Λ)
  unfold IsDissociated at hnot
  push Not at hnot
  obtain ⟨σ, hσ, hprod, ξ₀, hξ₀, hσξ₀⟩ := hnot
  rw [prod_insert hγΛ] at hprod
  -- `σ γ ≠ 0`, otherwise the relation lives on `Λ`
  have hσγ : σ γ ≠ 0 := by
    intro h0
    rw [h0, zpow_zero, one_mul] at hprod
    rcases mem_insert.1 hξ₀ with rfl | hξ₀Λ
    · exact hσξ₀ h0
    · exact hσξ₀ (hdis σ hσ hprod ξ₀ hξ₀Λ)
  have hsq : σ γ * σ γ = 1 := by rcases hσ γ with h | h | h <;> simp_all
  -- `γ = ∏_{ξ ∈ Λ} ξ ^ (-σ γ σ ξ)`
  rw [Finset.mem_coe, Finset.mem_mulSpan]
  refine ⟨fun ξ => -(σ γ * σ ξ), fun ξ => ?_, ?_⟩
  · rcases hσ γ with h1 | h1 | h1 <;> rcases hσ ξ with h2 | h2 | h2 <;> simp [h1, h2]
  · have hP : ∏ ξ ∈ Λ, ξ ^ σ ξ = (γ ^ σ γ)⁻¹ := eq_inv_of_mul_eq_one_right hprod
    calc ∏ ξ ∈ Λ, ξ ^ (-(σ γ * σ ξ)) = (∏ ξ ∈ Λ, ξ ^ σ ξ) ^ (-σ γ) := by
          rw [← Finset.prod_zpow]
          refine prod_congr rfl fun ξ _ => ?_
          rw [← zpow_mul]; congr 1; ring
      _ = γ := by rw [hP, inv_zpow', neg_neg, ← zpow_mul, hsq, zpow_one]

end General

section Fp

variable {p : ℕ} [NeZero p] {np : ℕ}

lemma char_pow_p (hp : p.Prime) (ξ : AddChar (Fin np → ZMod p) ℂ) : ξ ^ p = 1 := by
  ext x
  rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow, AddChar.one_apply]
  have : p • x = 0 := by ext i; simp
  rw [this, AddChar.map_zero_eq_one]

lemma zpow_eq_pow_mod (hp : p.Prime) (ξ : AddChar (Fin np → ZMod p) ℂ) (m : ℤ) :
    ξ ^ m = ξ ^ (m % (p : ℤ)).toNat := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h1 : ξ ^ (p : ℤ) = 1 := by rw [zpow_natCast]; exact char_pow_p hp ξ
  conv_lhs => rw [← Int.emod_add_ediv_mul m p, zpow_add, mul_comm (m / p) (p : ℤ), zpow_mul, h1, one_zpow,
    mul_one]
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')]

theorem fpIndependent_dissociated (hp : p.Prime) (hp3 : 3 ≤ p) {Λ : Finset (AddChar (Fin np → ZMod p) ℂ)}
    (h : IsFpIndependent p Λ) : IsDissociated Λ := by
  intro σ hσ hprod ξ hξ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  set a : AddChar (Fin np → ZMod p) ℂ → ℕ := fun η => (σ η % (p : ℤ)).toNat
  have ha : ∀ η, a η < p := by
    intro η
    have h1 := Int.emod_lt_of_pos (σ η) hp0
    have h2 := Int.emod_nonneg (σ η) hp0.ne'
    simp only [a]; omega
  have hprod' : ∏ η ∈ Λ, η ^ a η = 1 := by
    rw [← hprod]; exact prod_congr rfl fun η _ => (zpow_eq_pow_mod hp η (σ η)).symm
  have h0 := h a ha hprod' ξ hξ
  simp only [a] at h0
  have h2 := Int.emod_nonneg (σ ξ) hp0.ne'
  have h3 : σ ξ % (p : ℤ) = 0 := by omega
  have hd : (p : ℤ) ∣ σ ξ := Int.dvd_of_emod_eq_zero h3
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rcases hσ ξ with h4 | h4 | h4 <;> simp [h4] <;> omega

theorem maxFpIndependent_span (hp : p.Prime) {Λ Γ : Finset (AddChar (Fin np → ZMod p) ℂ)}
    (h : IsMaxFpIndependentIn p Λ Γ) : (Γ : Set (AddChar (Fin np → ZMod p) ℂ)) ⊆ fpSpan p Λ := by
  classical
  obtain ⟨hΛΓ, hind, hmax⟩ := h
  have hp0 : 0 < p := hp.pos
  intro γ hγ
  by_cases hγΛ : γ ∈ Λ
  · have h2 := hp.two_le
    refine ⟨fun η => if η = γ then 1 else 0, fun η => by dsimp only; split_ifs <;> omega, ?_⟩
    simp only [pow_ite, pow_one, pow_zero]
    rw [Finset.prod_ite_eq' Λ γ (fun η => η), if_pos hγΛ]
  have hnot : ¬ IsFpIndependent p (insert γ Λ) := by
    intro hd
    have := hmax (insert γ Λ) (subset_insert _ _) (insert_subset hγ hΛΓ) hd
    exact hγΛ (this ▸ mem_insert_self γ Λ)
  unfold IsFpIndependent at hnot
  push Not at hnot
  obtain ⟨a, ha, hprod, ξ₀, hξ₀, haξ₀⟩ := hnot
  rw [prod_insert hγΛ] at hprod
  have haγ : a γ ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hprod
    rcases mem_insert.1 hξ₀ with rfl | hξ₀Λ
    · exact haξ₀ h0
    · exact haξ₀ (hind a ha hprod ξ₀ hξ₀Λ)
  -- an inverse `b` of `a γ` modulo `p`
  haveI : Fact p.Prime := ⟨hp⟩
  have hne : ((a γ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact haγ (Nat.eq_zero_of_dvd_of_lt hd (ha γ))
  set b : ZMod p := ((a γ : ℕ) : ZMod p) ^ (p - 2)
  have hb : b * ((a γ : ℕ) : ZMod p) = 1 := by
    simp only [b]
    rw [← pow_succ, show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one hne
  have hmod : (b.val * a γ) % p = 1 := by
    have := congrArg ZMod.val hb
    rwa [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (ha γ), ZMod.val_one] at this
  have hpowmod : ∀ (η : AddChar (Fin np → ZMod p) ℂ) (n : ℕ), η ^ n = η ^ (n % p) := by
    intro η n
    conv_lhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, char_pow_p hp η, one_pow, mul_one]
  have hγa : γ ^ a γ = (∏ ξ ∈ Λ, ξ ^ a ξ)⁻¹ := eq_inv_of_mul_eq_one_left hprod
  have hγ1 : γ = ((∏ ξ ∈ Λ, ξ ^ a ξ)⁻¹) ^ b.val := by
    rw [← hγa, ← pow_mul, mul_comm, hpowmod γ, hmod, pow_one]
  set c : AddChar (Fin np → ZMod p) ℂ → ℕ := fun ξ => ((-((a ξ * b.val : ℕ) : ℤ)) % (p : ℤ)).toNat
  have hc : ∀ ξ, c ξ < p := by
    intro ξ
    have hp0' : (0 : ℤ) < p := by exact_mod_cast hp0
    have h1 := Int.emod_lt_of_pos (-((a ξ * b.val : ℕ) : ℤ)) hp0'
    have h2 := Int.emod_nonneg (-((a ξ * b.val : ℕ) : ℤ)) hp0'.ne'
    simp only [c]; omega
  refine ⟨c, hc, ?_⟩
  rw [hγ1, inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine prod_congr rfl fun ξ _ => ?_
  rw [← pow_mul, ← zpow_natCast ξ (a ξ * b.val), ← zpow_neg, zpow_eq_pow_mod hp ξ]

end Fp

end LeanProofs.Standalone.NonuniformCrootSisask
