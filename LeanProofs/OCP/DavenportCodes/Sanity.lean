import LeanProofs.OCP.DavenportCodes.Statements
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-! Sanity lemmas for the definitions of `Statements.lean`, and a non-vacuity witness for Lemma 3. -/

namespace LeanProofs.OCP.DavenportCodes

open Finset

theorem two_mul_add_two_lt_three_pow (t : ℕ) (ht : 2 ≤ t) : 2 * t + 2 < 3 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- `T(0) = 1`. -/
theorem T_zero : T 0 = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨by norm_num, fun t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at ht
  by_contra h
  have := two_mul_add_two_lt_three_pow t (by omega)
  omega

/-- `T(2) = 2`. -/
theorem T_two : T 2 = 2 := by
  apply IsGreatest.csSup_eq
  refine ⟨by norm_num, fun t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at ht
  by_contra h
  have h3 : 3 ≤ t := by omega
  have : 3 * (2 * t + 2) < 3 ^ t := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [pow_succ]
    have := two_mul_add_two_lt_three_pow s (by omega)
    omega
  omega

/-- The empty sequence is dissociated. -/
theorem dissociated_empty (G : Type) [AddCommGroup G] : Dissociated (fun i : Fin 0 => (0 : G)) := by
  intro ε _ _; funext i; exact i.elim0

/-- A single nonzero element of `ZMod 3` is dissociated. -/
theorem dissociated_one : Dissociated (fun _ : Fin 1 => (1 : ZMod 3)) := by
  intro ε hε hs
  simp only [Fin.sum_univ_one, zsmul_eq_mul, mul_one] at hs
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rcases hε 0 with h | h | h <;> rw [h] at hs
  · exact absurd hs (by decide)
  · exact h
  · exact absurd hs (by decide)

/-- Lemma 3: the hypothesis (sep) is met by a constant `f` on `𝔽_3^1` with label `1`. -/
theorem nonvacuous_lemma_3 : ∃ (f : (Fin 1 → ZMod 3) → (Fin 0 → ZMod 3)) (b : Fin 1 → Fin 1 → ZMod 2),
    Separating f b := by
  refine ⟨fun _ => Fin.elim0, fun _ _ => 1, fun x y hxy _ => ?_⟩
  have h0 : x 0 ≠ y 0 := fun h => hxy (funext fun i => by fin_cases i; exact h)
  intro hs
  have := congrFun hs 0
  have hf : (univ.filter fun i : Fin 1 => x i ≠ y i) = univ := by
    ext i; have hi : i = 0 := Subsingleton.elim _ _
    subst hi; simp [h0]
  rw [hf] at this
  simp at this

/-- Subset sums of a dissociated sequence are distinct, so `2^m ≤ |G|`. -/
theorem two_pow_le_card {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ} {g : Fin m → G}
    (hg : Dissociated g) : 2 ^ m ≤ Fintype.card G := by
  classical
  let F : (Fin m → Bool) → G := fun e => ∑ i, (if e i then g i else 0)
  have hF : Function.Injective F := by
    intro e e' h
    have := hg (fun i => (if e i then 1 else 0) - (if e' i then 1 else 0)) (fun i => by
      simp only []; generalize e i = a; generalize e' i = b; cases a <;> cases b <;> simp) (by
      simp only [F] at h
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
      rw [h, sub_self])
    funext i
    have hi := congrFun this i
    simp only [Pi.zero_apply] at hi
    cases h1 : e i <;> cases h2 : e' i <;> simp_all
  have := Fintype.card_le_of_injective F hF
  simpa using this

/-- A prefix of a dissociated sequence is dissociated. -/
theorem dissociated_prefix {G : Type} [AddCommGroup G] {m n : ℕ} (h : n ≤ m) {g : Fin m → G}
    (hg : Dissociated g) : Dissociated (fun i : Fin n => g (Fin.castLE h i)) := by
  intro ε hε hs
  let ε' : Fin m → ℤ := fun j => if hj : (j : ℕ) < n then ε ⟨j, hj⟩ else 0
  have h1 : IsSigned ε' := fun j => by
    simp only [ε']; split_ifs
    · exact hε _
    · exact Or.inr (Or.inl rfl)
  have h2 : ∑ j, ε' j • g j = 0 := by
    rw [← hs]
    rw [← Finset.sum_subset (s₁ := univ.map (Fin.castLEEmb h)) (subset_univ _) ?_, Finset.sum_map]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [ε', Fin.castLEEmb, i.2]
    · intro j _ hj
      have : ¬ (j : ℕ) < n := by
        intro hlt; exact hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, mem_univ _, by ext; simp [Fin.castLEEmb]⟩)
      simp [ε', this]
  have := hg ε' h1 h2
  funext i
  have := congrFun this (Fin.castLE h i)
  simpa [ε', i.2] using this

/-- For a finite group, `𝖣_±(G) = d(G) + 1`. -/
theorem davenportPM_eq {G : Type} [AddCommGroup G] [Fintype G] :
    davenportPM G = dissocMax G + 1 := by
  classical
  have hbdd : BddAbove {m | ∃ g : Fin m → G, Dissociated g} :=
    ⟨Fintype.card G, fun m ⟨g, hg⟩ => (Nat.lt_two_pow_self).le.trans (two_pow_le_card hg)⟩
  have hne : ({m | ∃ g : Fin m → G, Dissociated g} : Set ℕ).Nonempty :=
    ⟨0, fun i => i.elim0, fun ε _ _ => funext fun i => i.elim0⟩
  obtain ⟨g₀, hg₀⟩ := Nat.sSup_mem hne hbdd
  apply le_antisymm
  · apply Nat.sInf_le
    intro g hg
    have := le_csSup hbdd ⟨g, hg⟩
    unfold dissocMax at this
    omega
  · apply le_csInf ⟨dissocMax G + 1, by
      intro g hg; have := le_csSup hbdd ⟨g, hg⟩; unfold dissocMax at this; omega⟩
    intro ℓ hℓ
    by_contra hlt
    push Not at hlt
    exact hℓ _ (dissociated_prefix (by unfold dissocMax at hlt; omega) hg₀)

end LeanProofs.OCP.DavenportCodes
