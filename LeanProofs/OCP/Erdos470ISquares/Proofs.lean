import LeanProofs.OCP.Erdos470ISquares.Statements
import LeanProofs.OCP.Erdos470ISquares.Bridge

/-! Proofs for `erdos470-i/squares`: Proposition 3 in full, and the sufficiency half of Corollary 2. -/

namespace LeanProofs.OCP.Erdos470ISquares

open ArithmeticFunction

theorem proposition_3 : Proposition_3 := by
  intro c t q hc _ hs he hq ht htc
  have hs' : WeirdSquares.σ c + 1 = 2 * c := by rw [σ_eq]; omega
  have key : ∀ a : ℕ, 0 < a → ((c * q ^ a).Weird ↔ t ∉ subsetSums c) := by
    intro a ha
    rw [← weird_iff, mul_comm, ← rep_iff]
    exact WeirdSquares.deficiency_one hc hs' ht (by omega) he hq ha
  have k1 := key 1 one_pos
  rw [pow_one] at k1
  refine ⟨k1.symm, ⟨fun h a ha => (key a ha).mpr (k1.mp h), fun h => by simpa using h 1 le_rfl⟩⟩

theorem twoSmallest_dvd {N a b : ℕ} (h : TwoSmallest N a b) : a ∣ N ∧ b ∣ N ∧
    ∀ p ∈ N.primeFactors, p < b → p = a := by
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := h
  refine ⟨Nat.dvd_of_mem_primeFactors ha, Nat.dvd_of_mem_primeFactors hb, fun p hp hpb => ?_⟩
  have hcard : (N.primeFactors.filter (· < b)).card = 1 := by omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hpa : a ∈ N.primeFactors.filter (· < b) := by
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    by_contra hab
    have h0 : (N.primeFactors.filter (· < a)).card = 0 := by omega
    have : b ∈ N.primeFactors.filter (· < a) := Finset.mem_filter.mpr ⟨hb, by
      rcases lt_or_eq_of_le (not_lt.mp hab) with h | h
      · exact h
      · exfalso; subst h; omega⟩
    rw [Finset.card_eq_zero] at h0; simp [h0] at this
  have hpp : p ∈ N.primeFactors.filter (· < b) := Finset.mem_filter.mpr ⟨hp, hpb⟩
  rw [hx] at hpa hpp
  simp only [Finset.mem_singleton] at hpa hpp
  rw [hpp, hpa]

theorem rows_to_ported (N : ℕ) (hN : Odd N) (h : Rows N) : WeirdSquares.Rows N := by
  have p5 : ∀ {b}, TwoSmallest N 3 b → 5 < b → ¬ 5 ∣ N := by
    intro b hb h5b h5
    have := (twoSmallest_dvd hb).2.2 5 (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, by
      rintro rfl; exact absurd hN (by decide)⟩) h5b
    omega
  have cv : ∀ e : ℕ, excess N = e → WeirdSquares.σ N = 2 * N + e := fun e he =>
    (sigma_eq_iff_excess N e).mpr he
  rcases h with ⟨he, h37⟩ | ⟨he, h37, h11⟩ | ⟨he, h35, h7⟩ | ⟨he, h35, h7, h11⟩
  · exact Or.inl ⟨(twoSmallest_dvd h37).1, (twoSmallest_dvd h37).2.1, p5 h37 (by norm_num), Or.inl (cv 5 he)⟩
  · exact Or.inl ⟨(twoSmallest_dvd h37).1, (twoSmallest_dvd h37).2.1, p5 h37 (by norm_num),
      Or.inr ⟨cv 15 he, h11⟩⟩
  · exact Or.inr ⟨(twoSmallest_dvd h35).1, (twoSmallest_dvd h35).2.1, Or.inl ⟨cv 7 he, h7⟩⟩
  · exact Or.inr ⟨(twoSmallest_dvd h35).1, (twoSmallest_dvd h35).2.1, Or.inr ⟨cv 11 he, h7, h11⟩⟩

/-- The "if" half of Corollary 2 (each row gives a primitive weird square). -/
theorem corollary_2_sufficiency (N : ℕ) (hN : Odd N) (h8 : cardDistinctFactors N = 8) (h : Rows N) :
    PrimitiveWeird N ∧ IsSquare N := by
  rw [cardDistinctFactors_eq_card_primeFactors] at h8
  have := WeirdSquares.rows_primitive_square hN (by omega) (rows_to_ported N hN h)
  rwa [primitive_iff] at this

end LeanProofs.OCP.Erdos470ISquares
