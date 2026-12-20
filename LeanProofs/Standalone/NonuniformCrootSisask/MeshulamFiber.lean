import LeanProofs.Standalone.NonuniformCrootSisask.MeshulamFourier
import Mathlib.Algebra.Polynomial.Roots

/-!
# Lemma 5.1, the hyperplane step (source lines 983-1001)

For a nontrivial character `χ` of a group `V` of prime exponent `p` and order `p^d`, the level sets of `χ` are the
`p` cosets of its kernel, and some coset `x₀ + ker χ` has `p |A ∩ (x₀ + ker χ)| ≥ |A| + |S(χ)|`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset ComplexConjugate

section

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

lemma norm_char_apply (χ : AddChar V ℂ) (x : V) : ‖χ x‖ = 1 := by
  have h := LeanProofs.FinAnalysis.conj_char_mul_char χ x
  rw [mul_comm, Complex.mul_conj] at h
  have h2 : Complex.normSq (χ x) = 1 := by exact_mod_cast h
  rw [Complex.norm_def, h2, Real.sqrt_one]

/-- The kernel `{x : χ x = 1}` as a finset. -/
noncomputable def kerSet (χ : AddChar V ℂ) : Finset V := univ.filter (fun x => χ x = 1)

lemma card_level_eq (χ : AddChar V ℂ) (x₀ : V) :
    (univ.filter (fun x => χ x = χ x₀)).card = (kerSet χ).card := by
  unfold kerSet
  refine Finset.card_nbij' (fun x => x - x₀) (fun k => k + x₀) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
    rw [AddChar.map_sub_eq_div, hx, div_self]
    exact (AddChar.val_isUnit χ x₀).ne_zero
  · intro k hk
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
    rw [AddChar.map_add_eq_mul, hk, one_mul]
  · intro x _; simp
  · intro k _; simp

/-- The fiber structure: with `W` the set of values of a nontrivial `χ`, `|W| = p`, `|V| = p |ker χ|`, the values
sum to zero, and some coset of the kernel carries `p |A ∩ coset| ≥ |A| + |S(χ)|`. -/
theorem exists_rich_coset {p d : ℕ} (hp : p.Prime) (hV : ∀ x : V, p • x = 0)
    (hcard : Fintype.card V = p ^ d) {χ : AddChar V ℂ} (hχ : χ ≠ 1) (A : Finset V) :
    (kerSet χ).card * p = Fintype.card V ∧
    ∃ x₀ : V, (A.card : ℝ) + ‖charSum A χ‖ ≤ p * ((A.filter (fun x => χ x = χ x₀)).card : ℝ) := by
  set W := univ.image χ with hW
  set k := (kerSet χ).card
  -- |V| = |W| k
  have hVW : Fintype.card V = W.card * k := by
    rw [← Finset.card_univ, card_eq_sum_card_image χ univ]
    rw [Finset.sum_congr rfl (g := fun _ => k)]
    · rw [sum_const, smul_eq_mul]
    · intro w hw
      obtain ⟨x₀, -, rfl⟩ := mem_image.1 hw
      exact card_level_eq χ x₀
  have hk0 : 0 < k := Finset.card_pos.2 ⟨0, by simp [kerSet]⟩
  -- |W| ≤ p
  have hWp : W.card ≤ p := by
    have hsub : W ⊆ (Polynomial.nthRoots p (1 : ℂ)).toFinset := by
      intro w hw
      obtain ⟨x, -, rfl⟩ := mem_image.1 hw
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hp.pos]
      exact char_pow_eq_one hV χ x
    exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p 1))
  -- |W| ≥ 2
  have hW2 : 2 ≤ W.card := by
    obtain ⟨x₁, hx₁⟩ : ∃ x, χ x ≠ 1 := by
      by_contra hcon
      push Not at hcon
      apply hχ
      ext x
      simp [hcon x]
    have h1 : (1 : ℂ) ∈ W := mem_image.2 ⟨0, mem_univ _, AddChar.map_zero_eq_one χ⟩
    have h2 : χ x₁ ∈ W := mem_image.2 ⟨x₁, mem_univ _, rfl⟩
    have : ({1, χ x₁} : Finset ℂ) ⊆ W := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    have hc := card_le_card this
    rwa [card_pair (Ne.symm hx₁)] at hc
  -- |W| = p
  have hWeq : W.card = p := by
    have hdvd : W.card ∣ p ^ d := ⟨k, by rw [← hcard, hVW]⟩
    obtain ⟨e, he, hWe⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    rcases e with _ | _ | e
    · rw [hWe] at hW2; simp at hW2
    · simpa using hWe
    · exfalso
      have : p ^ (e + 2) ≤ p := hWe ▸ hWp
      have h2 : p * p ≤ p ^ (e + 2) := by
        rw [pow_add, sq]; exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
      nlinarith [hp.two_le]
  refine ⟨by rw [hVW, hWeq, mul_comm], ?_⟩
  -- the values sum to zero
  have hsumW : ∑ w ∈ W, w = 0 := by
    have h0 : ∑ x, χ x = 0 := by
      rw [AddChar.sum_eq_ite]; exact if_neg hχ
    have h1 : ∑ x, χ x = ∑ w ∈ W, (k : ℂ) * w := by
      rw [← sum_fiberwise_of_maps_to' (s := univ) (t := W) (g := χ) (fun x _ => mem_image_of_mem χ (mem_univ x))
        (fun w => w)]
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨x₀, -, rfl⟩ := mem_image.1 hw
      rw [sum_const, card_level_eq χ x₀, nsmul_eq_mul]
    rw [h1, ← mul_sum] at h0
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    exact (mul_eq_zero.1 h0).resolve_left hk
  -- level counts of `A`
  set a : ℂ → ℝ := fun w => ((A.filter (fun x => χ x = w)).card : ℝ)
  have hsumA : ∑ w ∈ W, a w = A.card := by
    have := card_eq_sum_card_fiberwise (s := A) (t := W) (f := χ) (fun x _ => mem_image_of_mem χ (mem_univ x))
    simp only [a]
    exact_mod_cast this.symm
  have hS : charSum A χ = ∑ w ∈ W, (a w : ℂ) * w := by
    unfold charSum
    rw [← sum_fiberwise_of_maps_to' (s := A) (t := W) (g := χ) (fun x _ => mem_image_of_mem χ (mem_univ x))
      (fun w => w)]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_const, nsmul_eq_mul]
    simp only [a, Complex.ofReal_natCast]
  -- the maximal level count
  have hWne : W.Nonempty := ⟨1, mem_image.2 ⟨0, mem_univ _, AddChar.map_zero_eq_one χ⟩⟩
  obtain ⟨w₀, hw₀, hmax⟩ := exists_max_image W a hWne
  have hnorm : ‖charSum A χ‖ ≤ p * a w₀ - A.card := by
    have e : charSum A χ = ∑ w ∈ W, ((a w - a w₀ : ℝ) : ℂ) * w := by
      rw [hS]
      have : ∑ w ∈ W, ((a w - a w₀ : ℝ) : ℂ) * w = ∑ w ∈ W, (a w : ℂ) * w - (a w₀ : ℂ) * ∑ w ∈ W, w := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by push_cast; ring
      rw [this, hsumW, mul_zero, sub_zero]
    rw [e]
    calc ‖∑ w ∈ W, ((a w - a w₀ : ℝ) : ℂ) * w‖ ≤ ∑ w ∈ W, ‖((a w - a w₀ : ℝ) : ℂ) * w‖ := norm_sum_le _ _
      _ = ∑ w ∈ W, (a w₀ - a w) := by
          refine sum_congr rfl fun w hw => ?_
          obtain ⟨x, -, rfl⟩ := mem_image.1 hw
          rw [norm_mul, norm_char_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith [hmax _ hw])]
          ring
      _ = p * a w₀ - A.card := by
          rw [sum_sub_distrib, sum_const, hWeq, hsumA, nsmul_eq_mul]
  obtain ⟨x₀, -, hx₀⟩ := mem_image.1 hw₀
  refine ⟨x₀, ?_⟩
  rw [hx₀]
  linarith

end

end LeanProofs.Standalone.NonuniformCrootSisask
