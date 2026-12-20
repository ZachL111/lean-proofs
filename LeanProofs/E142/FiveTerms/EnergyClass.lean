import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The most frequent difference class (five-terms, proof of Theorem 1; periodic-lifts, Lemma 2)

For `E : A → [0, M)` and `Y ⊆ [0, M)` there is an integer `c` such that the set `A' = {n ∈ A : E n - c ∈ Y}`
has at least `|A| |Y| / (2M)` elements. On `A'` the map `n ↦ E n - c` lands in `Y`.
-/

namespace LeanProofs.E142.FiveTerms

open Finset

theorem energy_class (A Y : Finset ℕ) (E : ℕ → ℕ) (M : ℕ) (hE : ∀ n ∈ A, E n < M)
    (hY : ∀ m ∈ Y, m < M) (hA : A.Nonempty) (hYne : Y.Nonempty) :
    ∃ c : ℤ, ((A.card * Y.card : ℕ) : ℝ) ≤
      2 * M * ((A.filter (fun n => ∃ m ∈ Y, (E n : ℤ) - c = m)).card : ℝ) := by
  set s := A ×ˢ Y
  set f : ℕ × ℕ → ℤ := fun p => (E p.1 : ℤ) - p.2
  have hM : 0 < M := by obtain ⟨n, hn⟩ := hA; exact lt_of_le_of_lt (Nat.zero_le _) (hE n hn)
  have maps : ∀ p ∈ s, f p ∈ Finset.Ioo (-(M : ℤ)) M := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have a := hE _ h1; have b := hY _ h2
    simp only [Finset.mem_Ioo, f]; constructor <;> omega
  have tne : (Finset.Ioo (-(M : ℤ)) M).Nonempty := ⟨0, by simp [hM]⟩
  have tcard : ((Finset.Ioo (-(M : ℤ)) M).card : ℝ) ≤ 2 * M := by
    rw [Int.card_Ioo]
    have : ((M : ℤ) - -(M : ℤ) - 1).toNat ≤ 2 * M := by omega
    exact_mod_cast this
  have hb : (Finset.Ioo (-(M : ℤ)) M).card • ((s.card : ℝ) / (2 * M)) ≤ (s.card : ℝ) := by
    rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left tcard (Nat.cast_nonneg (α := ℝ) s.card)
    linarith
  obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps tne hb
  refine ⟨c, ?_⟩
  have hinj : ((s.filter (fun p => f p = c)).card) ≤ (A.filter (fun n => ∃ m ∈ Y, (E n : ℤ) - c = m)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    · obtain ⟨hps, hpc⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hps
      refine Finset.mem_filter.2 ⟨h1, p.2, h2, ?_⟩
      simp only [f] at hpc; omega
    · obtain ⟨-, hpc⟩ := Finset.mem_filter.1 hp
      obtain ⟨-, hpc'⟩ := Finset.mem_filter.1 hp'
      simp only [f] at hpc hpc'
      have : p.2 = p'.2 := by rw [h] at hpc; omega
      exact Prod.ext h this
  have hc' : ((A.card * Y.card : ℕ) : ℝ) / (2 * M) ≤ ((s.filter (fun p => f p = c)).card : ℝ) := by
    have hs : s.card = A.card * Y.card := Finset.card_product _ _
    rw [← hs]; exact hc
  rw [div_le_iff₀ (by positivity)] at hc'
  have : ((s.filter (fun p => f p = c)).card : ℝ) ≤ (A.filter (fun n => ∃ m ∈ Y, (E n : ℤ) - c = m)).card := by
    exact_mod_cast hinj
  nlinarith
end LeanProofs.E142.FiveTerms
