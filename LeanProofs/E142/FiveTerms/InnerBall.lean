import LeanProofs.E142.FiveTerms.InnerDet
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.ZMod

/-!
# five-terms, Lemma 4: lattice points in a ball, and the existence of `α`

The paper bounds the Haar measure of a ball of radius `R` in `𝕋^t` by `(√(2πe) R/√t)^t` through a Gaussian
majorant. On the grid `(ZMod P)^t` the corresponding quantity is the number of integer vectors of squared
norm below `ρ²` (`ρ = R P`). We bound it by `(2e(1 + ρ/√t))^t`: Cauchy–Schwarz puts the vector in the
`ℓ¹`-ball of radius `√t ρ`, and the exponential moment `∑ exp(-s ∑|vⱼ|)` with `s = √t/ρ` factorises into
geometric series. This keeps the shape `(C R/√t)^t` that gives the factor `√t` of Lemma 4.

`exists_avoid`: if `P > 2M` is prime and `4M (2e(1 + ρ/√t))^t < P^t`, some `a ∈ (ZMod P)^t` avoids the ball
(the union bound over the `4M` multiples, as in the paper).
-/

namespace LeanProofs.E142.FiveTerms

open Finset

theorem sum_Icc_pow_natAbs_le (W : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∑ k ∈ Finset.Icc (-(W : ℤ)) W, x ^ k.natAbs ≤ 2 * (1 - x)⁻¹ := by
  set A : Finset ℤ := (Finset.range (W + 1)).image (fun n : ℕ => (n : ℤ))
  set B : Finset ℤ := (Finset.range (W + 1)).image (fun n : ℕ => -(n : ℤ))
  have sub : Finset.Icc (-(W : ℤ)) W ⊆ A ∪ B := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_union]
    rcases le_or_gt 0 k with h | h
    · left; exact Finset.mem_image.2 ⟨k.toNat, by rw [Finset.mem_range]; omega, by omega⟩
    · right; exact Finset.mem_image.2 ⟨(-k).toNat, by rw [Finset.mem_range]; omega, by omega⟩
  have hA : ∑ k ∈ A, x ^ k.natAbs = ∑ n ∈ Finset.range (W + 1), x ^ n := by
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    simp
  have hB : ∑ k ∈ B, x ^ k.natAbs = ∑ n ∈ Finset.range (W + 1), x ^ n := by
    rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
    simp
  have g : ∑ n ∈ Finset.range (W + 1), x ^ n ≤ (1 - x)⁻¹ := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := W + 1) hx0.le hx1
    rwa [← Finset.range_eq_Ico, pow_zero, one_div] at this
  calc ∑ k ∈ Finset.Icc (-(W : ℤ)) W, x ^ k.natAbs ≤ ∑ k ∈ A ∪ B, x ^ k.natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ k ∈ A ∪ B, x ^ k.natAbs + ∑ k ∈ A ∩ B, x ^ k.natAbs :=
        le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))
    _ = ∑ k ∈ A, x ^ k.natAbs + ∑ k ∈ B, x ^ k.natAbs := Finset.sum_union_inter
    _ ≤ 2 * (1 - x)⁻¹ := by rw [hA, hB]; linarith

/-- The integer vectors in `[-W, W]^t` of squared norm below `ρ²`. -/
noncomputable def ballPts (t W : ℕ) (ρ : ℝ) : Finset (Fin t → ℤ) :=
  (Fintype.piFinset fun _ : Fin t => Finset.Icc (-(W : ℤ)) W).filter
    (fun v => ∑ j, ((v j : ℤ) : ℝ) ^ 2 < ρ ^ 2)

/-- Lattice-point count in a ball: at most `(2e(1 + ρ/√t))^t`. -/
theorem card_ballPts_le (t W : ℕ) (ht : 0 < t) {ρ : ℝ} (hρ : 0 < ρ) :
    ((ballPts t W ρ).card : ℝ) ≤ (2 * Real.exp 1 * (1 + ρ / Real.sqrt t)) ^ t := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 htR
  set s : ℝ := Real.sqrt t / ρ with hs
  have hs0 : 0 < s := div_pos hst hρ
  set x : ℝ := Real.exp (-s) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hx, Real.exp_lt_one_iff]; linarith
  -- pointwise exponential bound on the ball
  have point : ∀ v ∈ ballPts t W ρ, (1 : ℝ) ≤ Real.exp t * ∏ j, x ^ (v j).natAbs := by
    intro v hv
    have hv2 := (Finset.mem_filter.1 hv).2
    have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin t)))
      (f := fun j => ((v j).natAbs : ℝ))
    simp only [Finset.card_univ, Fintype.card_fin] at cs
    have e2 : ∀ j, ((v j).natAbs : ℝ) ^ 2 = ((v j : ℤ) : ℝ) ^ 2 := by
      intro j; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    simp only [e2] at cs
    have hsum0 : 0 ≤ ∑ j, ((v j).natAbs : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hsum : ∑ j, ((v j).natAbs : ℝ) ≤ Real.sqrt t * ρ := by
      have h1 : (∑ j, ((v j).natAbs : ℝ)) ^ 2 ≤ (Real.sqrt t * ρ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htR.le]; nlinarith
      exact abs_le_of_sq_le_sq' h1 (by positivity) |>.2
    have hprod : ∏ j, x ^ (v j).natAbs = Real.exp (-(s * ∑ j, ((v j).natAbs : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [hx, ← Real.exp_nat_mul]; ring_nf
    rw [hprod, ← Real.exp_add, Real.one_le_exp_iff]
    have : s * (Real.sqrt t * ρ) = t := by
      rw [hs]; field_simp; rw [Real.sq_sqrt htR.le]
    nlinarith
  -- geometric series
  have hgeo := sum_Icc_pow_natAbs_le W hx0 hx1
  have hinv : (1 - x)⁻¹ ≤ 1 + ρ / Real.sqrt t := by
    have h1 : x * (1 + s) ≤ 1 := by
      have := Real.add_one_le_exp s
      have h2 : x * Real.exp s = 1 := by rw [hx, ← Real.exp_add]; simp
      nlinarith
    have h3 : s / (1 + s) ≤ 1 - x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc (1 - x)⁻¹ ≤ (s / (1 + s))⁻¹ := inv_anti₀ (by positivity) h3
      _ = 1 + ρ / Real.sqrt t := by rw [inv_div, hs]; field_simp; ring
  calc ((ballPts t W ρ).card : ℝ) = ∑ v ∈ ballPts t W ρ, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ ballPts t W ρ, Real.exp t * ∏ j, x ^ (v j).natAbs := Finset.sum_le_sum point
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.Icc (-(W : ℤ)) W),
          Real.exp t * ∏ j, x ^ (v j).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = Real.exp t * (∑ k ∈ Finset.Icc (-(W : ℤ)) W, x ^ k.natAbs) ^ t := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.prod_univ_sum (fun _ : Fin t => Finset.Icc (-(W : ℤ)) W) (fun _ k => x ^ k.natAbs)]
        simp
    _ ≤ Real.exp t * (2 * (1 + ρ / Real.sqrt t)) ^ t := by
        have hS : ∑ k ∈ Finset.Icc (-(W : ℤ)) W, x ^ k.natAbs ≤ 2 * (1 + ρ / Real.sqrt t) := by
          linarith
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hS t) (Real.exp_pos _).le
    _ = (2 * Real.exp 1 * (1 + ρ / Real.sqrt t)) ^ t := by
        simp only [mul_pow]
        rw [← Real.exp_nat_mul, mul_one]; ring

/-- Existence of `α` (grid version of `(eq:avoid)`), by the union bound over `0 < |h| ≤ 2M`. -/
theorem exists_avoid (P t M : ℕ) [hP : Fact P.Prime] (ht : 0 < t) {ρ : ℝ} (hρ : 0 < ρ)
    (hPM : 2 * M < P)
    (hcount : 4 * (M : ℝ) * (2 * Real.exp 1 * (1 + ρ / Real.sqrt t)) ^ t < (P : ℝ) ^ t) :
    ∃ a : Fin t → ZMod P, Avoids P t M (ρ ^ 2) a := by
  set W : ℕ := ⌈ρ⌉₊
  set V := ballPts t W ρ
  set H : Finset ℤ := (Finset.Icc (-(2 * M : ℤ)) (2 * M)).erase 0
  set Bad : Finset (Fin t → ZMod P) :=
    (H ×ˢ V).image (fun p => fun j => ((p.1 : ZMod P))⁻¹ * (p.2 j : ZMod P))
  have hH : H.card = 4 * M := by
    rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]; omega
  have hBad : (Bad.card : ℝ) < (Finset.univ : Finset (Fin t → ZMod P)).card := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    calc (Bad.card : ℝ) ≤ ((H ×ˢ V).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = 4 * (M : ℝ) * V.card := by rw [Finset.card_product, hH]; push_cast; ring
      _ ≤ 4 * (M : ℝ) * (2 * Real.exp 1 * (1 + ρ / Real.sqrt t)) ^ t := by
        gcongr; exact card_ballPts_le t W ht hρ
      _ < (P : ℝ) ^ t := hcount
      _ = ((P ^ t : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (by exact_mod_cast hBad)
  refine ⟨a, fun h hne hh v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  apply ha
  have hhP : (h : ZMod P) ≠ 0 := by
    intro h0
    apply hne
    apply int_eq_zero_of_cast h0
    have : (2 * M : ℤ) < P := by exact_mod_cast hPM
    linarith
  have hvV : v ∈ V := by
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 (fun j => ?_), hlt⟩
    have hj : ((v j : ℤ) : ℝ) ^ 2 < ρ ^ 2 := by
      calc ((v j : ℤ) : ℝ) ^ 2 ≤ ∑ i, ((v i : ℤ) : ℝ) ^ 2 :=
            Finset.single_le_sum (f := fun i => ((v i : ℤ) : ℝ) ^ 2) (fun _ _ => by positivity)
              (Finset.mem_univ j)
        _ < ρ ^ 2 := hlt
    have habs : |((v j : ℤ) : ℝ)| < ρ := abs_lt_of_sq_lt_sq hj hρ.le
    have hW : ρ ≤ (W : ℝ) := Nat.le_ceil ρ
    rw [abs_lt] at habs
    rw [Finset.mem_Icc]
    constructor
    · have : (-(W : ℝ)) < (v j : ℝ) := by linarith
      exact_mod_cast this.le
    · have : ((v j : ℤ) : ℝ) < (W : ℝ) := by linarith
      exact_mod_cast this.le
  refine Finset.mem_image.2 ⟨(h, v), Finset.mem_product.2 ⟨?_, hvV⟩, ?_⟩
  · refine Finset.mem_erase.2 ⟨hne, Finset.mem_Icc.2 ?_⟩
    rw [abs_le] at hh; exact hh
  · funext j
    simp only
    rw [hv j, ← mul_assoc, inv_mul_cancel₀ hhP, one_mul]

end LeanProofs.E142.FiveTerms
