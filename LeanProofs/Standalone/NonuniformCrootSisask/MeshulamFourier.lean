import LeanProofs.Standalone.NonuniformCrootSisask.StatementsMain
import LeanProofs.Common.Fourier

/-!
# Lemma 5.1, the Fourier step (source lines 963-982)

For a 3-AP-free `A` in a finite abelian group `V` of odd exponent `p`, with `S(χ) = ∑_{x∈A} χ(x)`:
`N |A| = ∑_χ S(χ)² conj(S(χ²))`, Parseval `∑_χ |S(χ)|² = N|A|`, and hence
`|A|² - N ≤ |S(χ₀)| (N - |A|)` for a nontrivial `χ₀` maximizing `|S|`.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset ComplexConjugate

section

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- `S(χ) = ∑_{x ∈ A} χ(x)`. -/
noncomputable def charSum (A : Finset V) (χ : AddChar V ℂ) : ℂ := ∑ x ∈ A, χ x

lemma char_pow_eq_one {p : ℕ} (hV : ∀ x : V, p • x = 0) (χ : AddChar V ℂ) (x : V) : χ x ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, hV, AddChar.map_zero_eq_one]

lemma sq_char_ne_one {p : ℕ} (hp : Odd p) (hV : ∀ x : V, p • x = 0) {χ : AddChar V ℂ} (hχ : χ ≠ 1) :
    χ * χ ≠ 1 := by
  intro h
  apply hχ
  ext x
  have h2 : χ x * χ x = 1 := by
    have := congrArg (fun ψ : AddChar V ℂ => ψ x) h
    simpa [AddChar.mul_apply] using this
  have hpx := char_pow_eq_one hV χ x
  obtain ⟨k, rfl⟩ := hp
  have : χ x ^ (2 * k + 1) = χ x := by
    rw [pow_succ, pow_mul, sq, h2, one_pow, one_mul]
  rw [AddChar.one_apply, ← this, hpx]

/-- Parseval for `S`: `∑_χ |S(χ)|² = N |A|`. -/
lemma sum_normSq_charSum (A : Finset V) :
    ∑ χ : AddChar V ℂ, Complex.normSq (charSum A χ) = (Fintype.card V : ℝ) * A.card := by
  have h : ((∑ χ : AddChar V ℂ, Complex.normSq (charSum A χ) : ℝ) : ℂ) =
      ((Fintype.card V : ℝ) * A.card : ℝ) := by
    push_cast
    simp_rw [← Complex.mul_conj, charSum, map_sum, sum_mul_sum]
    rw [Finset.sum_comm]
    calc ∑ x ∈ A, ∑ χ : AddChar V ℂ, ∑ y ∈ A, χ x * conj (χ y)
        = ∑ x ∈ A, ∑ y ∈ A, ∑ χ : AddChar V ℂ, χ x * conj (χ y) :=
          sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x ∈ A, ∑ y ∈ A, (if x = y then (Fintype.card V : ℂ) else 0) := by
          simp_rw [LeanProofs.FinAnalysis.sum_char_mul_conj]
      _ = ∑ x ∈ A, (Fintype.card V : ℂ) := by
          refine sum_congr rfl fun x hx => ?_
          rw [Finset.sum_ite_eq A x (fun _ => (Fintype.card V : ℂ)), if_pos hx]
      _ = (Fintype.card V : ℂ) * A.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast h

/-- The counting identity `N |A| = ∑_χ S(χ)² conj(S(χ²))` for 3-AP-free `A`. -/
lemma count_identity {A : Finset V} (hA : ThreeAPFree (A : Set V)) :
    ((Fintype.card V : ℂ) * A.card) = ∑ χ : AddChar V ℂ, charSum A χ ^ 2 * conj (charSum A (χ * χ)) := by
  -- both sides equal `∑_{x,y,z ∈ A} ∑_χ χ(x + y) conj χ(2z)`
  have hsq : ∀ (χ : AddChar V ℂ) (z : V), (χ * χ) z = χ (z + z) := by
    intro χ z; rw [AddChar.mul_apply, AddChar.map_add_eq_mul]
  have hpt : ∀ χ : AddChar V ℂ, charSum A χ ^ 2 * conj (charSum A (χ * χ)) =
      ∑ z ∈ A, ∑ y ∈ A, ∑ x ∈ A, χ (x + y) * conj (χ (z + z)) := by
    intro χ
    simp only [charSum, sq, map_sum, sum_mul, mul_sum, hsq]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by
      rw [AddChar.map_add_eq_mul χ z y]
  have hR : ∑ χ : AddChar V ℂ, charSum A χ ^ 2 * conj (charSum A (χ * χ)) =
      ∑ z ∈ A, ∑ y ∈ A, ∑ x ∈ A, ∑ χ : AddChar V ℂ, χ (x + y) * conj (χ (z + z)) := by
    rw [sum_congr rfl fun χ _ => hpt χ, Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun y _ => Finset.sum_comm
  rw [hR]
  simp_rw [LeanProofs.FinAnalysis.sum_char_mul_conj]
  -- only `x = y = z` contributes
  have hz : ∀ z ∈ A, ∑ x ∈ A, ∑ y ∈ A, (if x + y = z + z then (Fintype.card V : ℂ) else 0) =
      (Fintype.card V : ℂ) := by
    intro z hzA
    have hxy : ∀ x ∈ A, ∀ y ∈ A, (x + y = z + z ↔ x = z ∧ y = z) := by
      intro x hx y hy
      constructor
      · intro hsum
        have h1 : x = z := hA hx hzA hy hsum
        subst h1
        exact ⟨rfl, add_left_cancel hsum⟩
      · rintro ⟨rfl, rfl⟩; rfl
    calc ∑ x ∈ A, ∑ y ∈ A, (if x + y = z + z then (Fintype.card V : ℂ) else 0)
        = ∑ x ∈ A, ∑ y ∈ A, (if x = z ∧ y = z then (Fintype.card V : ℂ) else 0) :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [if_congr (hxy x hx y hy) rfl rfl]
      _ = ∑ x ∈ A, (if x = z then (Fintype.card V : ℂ) else 0) := by
          refine sum_congr rfl fun x _ => ?_
          by_cases hxz : x = z
          · subst hxz
            simp [hzA]
          · simp [hxz]
      _ = (Fintype.card V : ℂ) := by rw [Finset.sum_ite_eq' A z (fun _ => (Fintype.card V : ℂ)), if_pos hzA]
  calc ((Fintype.card V : ℂ) * A.card) = ∑ z ∈ A, (Fintype.card V : ℂ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ z ∈ A, ∑ x ∈ A, ∑ y ∈ A, (if x + y = z + z then (Fintype.card V : ℂ) else 0) :=
        sum_congr rfl fun z hz' => (hz z hz').symm
    _ = _ := sum_congr rfl fun z _ => Finset.sum_comm

end

end LeanProofs.Standalone.NonuniformCrootSisask
