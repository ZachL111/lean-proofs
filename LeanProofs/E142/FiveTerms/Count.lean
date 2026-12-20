import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

/-!
# five-terms, Lemma 3: second moments on product sets and the bin pigeonhole

Self-contained counting used in the proof of Lemma 3 (Chebyshev for a sum of independent coordinates of a
uniformly random word, then the most populated bin of width `η`).
-/

namespace LeanProofs.E142.FiveTerms

open Finset

/-- Second moment of a sum of centred coordinates over a product set. -/
theorem sum_sq_piFinset {α : Type*} [DecidableEq α] (d : ℕ) (D : Finset α) (h : α → ℝ)
    (h0 : ∑ b ∈ D, h b = 0) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin d => D), (∑ j, h (f j)) ^ 2 =
      d * (D.card : ℝ) ^ (d - 1) * ∑ b ∈ D, h b ^ 2 := by
  have pair : ∀ j k : Fin d, ∑ f ∈ Fintype.piFinset (fun _ : Fin d => D), h (f j) * h (f k) =
      if j = k then (D.card : ℝ) ^ (d - 1) * ∑ b ∈ D, h b ^ 2 else 0 := by
    intro j k
    have e : ∀ f : Fin d → α, h (f j) * h (f k) =
        ∏ i, ((if i = j then h (f i) else 1) * (if i = k then h (f i) else 1)) := by
      intro f
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j, Finset.prod_ite_eq' Finset.univ k]
      simp
    simp_rw [e]
    rw [← Finset.prod_univ_sum (fun _ : Fin d => D)
      (fun i b => (if i = j then h b else 1) * (if i = k then h b else 1))]
    split_ifs with hjk
    · subst hjk
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hrest : ∀ i ∈ Finset.univ.erase j,
          ∑ b ∈ D, ((if i = j then h b else 1) * (if i = j then h b else 1)) = (D.card : ℝ) := by
        intro i hi; simp only [if_neg (Finset.ne_of_mem_erase hi)]; simp
      rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      simp only [if_true, ← sq]; ring
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [if_true, if_neg hjk, mul_one, h0, zero_mul]
  calc ∑ f ∈ Fintype.piFinset (fun _ : Fin d => D), (∑ j, h (f j)) ^ 2
      = ∑ j, ∑ k, ∑ f ∈ Fintype.piFinset (fun _ : Fin d => D), h (f j) * h (f k) := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
    _ = d * (D.card : ℝ) ^ (d - 1) * ∑ b ∈ D, h b ^ 2 := by
        simp_rw [pair]
        simp; ring

/-- Chebyshev: the number of points where `|G - m| ≥ τ` is at most the second moment over `τ²`. -/
theorem card_dev_le {β : Type*} (s : Finset β) (G : β → ℝ) (m τ : ℝ) (hτ : 0 < τ) :
    ((s.filter (fun a => τ ≤ |G a - m|)).card : ℝ) * τ ^ 2 ≤ ∑ a ∈ s, (G a - m) ^ 2 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum (fun a _ => ?_)
  split_ifs with h
  · have h2 : τ ^ 2 ≤ (G a - m) ^ 2 := by
      rw [← sq_abs (G a - m)]; exact pow_le_pow_left₀ hτ.le h 2
    simpa using h2
  · positivity

/-- Bin pigeonhole: if every value of `F` on `s` lies in `(c - ℓ, c + ℓ)`, some half-open bin
`[hη, (h+1)η)` contains at least `|s| / (2ℓ/η + 2)` of the points. -/
theorem exists_bin {β : Type*} (s : Finset β) (hs : s.Nonempty) (F : β → ℝ) (c ℓ η : ℝ) (hη : 0 < η)
    (hF : ∀ a ∈ s, c - ℓ < F a ∧ F a < c + ℓ) :
    ∃ h : ℤ, (s.card : ℝ) ≤ (2 * ℓ / η + 2) * ((s.filter (fun a => ⌊F a / η⌋ = h)).card : ℝ) := by
  set lo := ⌊(c - ℓ) / η⌋
  set hi := ⌊(c + ℓ) / η⌋
  have maps : ∀ a ∈ s, ⌊F a / η⌋ ∈ Finset.Icc lo hi := by
    intro a ha
    obtain ⟨h1, h2⟩ := hF a ha
    exact Finset.mem_Icc.2 ⟨Int.floor_mono (div_le_div_of_nonneg_right h1.le hη.le),
      Int.floor_mono (div_le_div_of_nonneg_right h2.le hη.le)⟩
  obtain ⟨a0, ha0⟩ := hs
  have tne : (Finset.Icc lo hi).Nonempty := ⟨_, maps a0 ha0⟩
  have hcard : ((Finset.Icc lo hi).card : ℝ) ≤ 2 * ℓ / η + 2 := by
    rw [Int.card_Icc]
    have hle : lo ≤ hi := Finset.mem_Icc.1 (maps a0 ha0) |>.1.trans (Finset.mem_Icc.1 (maps a0 ha0)).2
    rw [show (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
    push_cast
    have e1 := Int.floor_le ((c + ℓ) / η)
    have e2 := Int.lt_floor_add_one ((c - ℓ) / η)
    have : (c + ℓ) / η - (c - ℓ) / η = 2 * ℓ / η := by field_simp; ring
    linarith
  have hb : (Finset.Icc lo hi).card • ((s.card : ℝ) / (2 * ℓ / η + 2)) ≤ (s.card : ℝ) := by
    have hpos : 0 < 2 * ℓ / η + 2 := by
      have := hcard; have : (1 : ℝ) ≤ (Finset.Icc lo hi).card := by exact_mod_cast tne.card_pos
      linarith
    rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (α := ℝ) s.card)
    linarith
  obtain ⟨h, -, hh⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps tne hb
  refine ⟨h, ?_⟩
  have hpos : 0 < 2 * ℓ / η + 2 := by
    have := hcard; have : (1 : ℝ) ≤ (Finset.Icc lo hi).card := by exact_mod_cast tne.card_pos
    linarith
  rw [div_le_iff₀ hpos] at hh
  linarith

end LeanProofs.E142.FiveTerms
