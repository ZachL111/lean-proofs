import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
# Shared definitions for the odd weird number papers (Erdős 470(i))

Built on Mathlib's `Nat.Abundant`, `Nat.Deficient`, `Nat.Pseudoperfect`, `Nat.Weird`, `Nat.abundancyIndex`
and `ArithmeticFunction.sigma`. Statement writers should use these directly:

* `σ(n)` is `ArithmeticFunction.sigma 1 n`;
* `I(n) = σ(n)/n` is `Nat.abundancyIndex n` (a rational);
* weird, abundant, deficient are `Nat.Weird`, `Nat.Abundant`, `Nat.Deficient`;
* `ω(n)` is `ArithmeticFunction.cardDistinctFactors n`.
* the `k`-th smallest / largest prime factor: `IsKthPrimeFactor n k p`, `IsKthLargestPrimeFactor n k p`.

New here: the excess `E(n) = σ(n) - 2n` (an integer), the subset-sum sets `𝒫(n)` (distinct proper divisors,
including the empty sum 0) and `𝒜(n)` (distinct divisors, `n` allowed), primitive weird numbers (no weird
proper divisor; equivalently, for a weird number, all proper divisors deficient), and `B`-rough integers.
The sanity lemmas are in `LeanProofs/Common/WeirdSanity.lean`.
-/

namespace LeanProofs

open Finset ArithmeticFunction

/-- `𝒫(n)`: the subset sums of distinct proper positive divisors of `n`, including zero. -/
def subsetSums (n : ℕ) : Set ℕ := {t | ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t}

/-- `𝒜(n)`: the subset sums of distinct positive divisors of `n` (`n` itself allowed), including zero. -/
def divisorSubsetSums (n : ℕ) : Set ℕ := {t | ∃ s ⊆ n.divisors, ∑ i ∈ s, i = t}

/-- The excess `E(n) = σ(n) - 2n`, an integer. -/
def excess (n : ℕ) : ℤ := (sigma 1 n : ℤ) - 2 * n

/-- A primitive weird number: weird, with no weird proper divisor. -/
def PrimitiveWeird (n : ℕ) : Prop := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird

/-- `n` is `B`-rough: every prime factor of `n` is at least `B`. -/
def IsRough (B n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → B ≤ p

/-- `p` is the `k`-th smallest prime factor of `n` (`k = 1` is the least prime factor). -/
def IsKthPrimeFactor (n k p : ℕ) : Prop :=
  p ∈ n.primeFactors ∧ (n.primeFactors.filter (· < p)).card + 1 = k

/-- `p` is the `k`-th largest prime factor of `n` (`k = 1` is the largest prime factor, the paper's `P_1`). -/
def IsKthLargestPrimeFactor (n k p : ℕ) : Prop :=
  p ∈ n.primeFactors ∧ (n.primeFactors.filter (p < ·)).card + 1 = k

/-- `ω(n)` is the number of prime factors as a finset. -/
theorem cardDistinctFactors_eq_card_primeFactors (n : ℕ) :
    cardDistinctFactors n = n.primeFactors.card := by
  rw [cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]

theorem sigma_one_eq_sum_properDivisors_add (n : ℕ) (hn : n ≠ 0) :
    sigma 1 n = ∑ i ∈ n.properDivisors, i + n := by
  rw [sigma_one_apply, ← Nat.sum_divisors_eq_sum_properDivisors_add_self]

theorem excess_eq (n : ℕ) (hn : n ≠ 0) :
    excess n = ((∑ i ∈ n.properDivisors, i : ℕ) : ℤ) - n := by
  rw [excess, sigma_one_eq_sum_properDivisors_add n hn]; push_cast; ring

theorem abundant_iff_excess_pos (n : ℕ) : n.Abundant ↔ 0 < excess n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [excess, Nat.Abundant]
  · rw [excess_eq n hn.ne', Nat.Abundant]; omega

theorem deficient_iff_excess_neg (n : ℕ) (hn : n ≠ 0) : n.Deficient ↔ excess n < 0 := by
  rw [excess_eq n hn, Nat.Deficient]; omega

theorem mem_subsetSums_self_iff (n : ℕ) (hn : 0 < n) : n ∈ subsetSums n ↔ n.Pseudoperfect := by
  simp [subsetSums, Nat.Pseudoperfect, hn]

/-- The papers' definition: `n` is weird iff `E(n) > 0` and `n ∉ 𝒫(n)`. -/
theorem weird_iff (n : ℕ) : n.Weird ↔ 0 < excess n ∧ n ∉ subsetSums n := by
  rw [Nat.Weird, abundant_iff_excess_pos]
  constructor
  · rintro ⟨h, h'⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [excess] at h
      · exact hn
    exact ⟨h, by rwa [mem_subsetSums_self_iff n hn]⟩
  · rintro ⟨h, h'⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [excess] at h
      · exact hn
    exact ⟨h, by rwa [← mem_subsetSums_self_iff n hn]⟩

/-- Complementation: `t ∈ 𝒫(n)` iff `(∑ proper divisors) - t ∈ 𝒫(n)`, for `t` at most that sum. -/
theorem mem_subsetSums_compl {n t : ℕ} (ht : t ≤ ∑ i ∈ n.properDivisors, i) :
    t ∈ subsetSums n ↔ (∑ i ∈ n.properDivisors, i) - t ∈ subsetSums n := by
  have key : ∀ s ⊆ n.properDivisors,
      ∑ i ∈ n.properDivisors \ s, i = (∑ i ∈ n.properDivisors, i) - ∑ i ∈ s, i := by
    intro s hs
    rw [← Finset.sum_sdiff hs]; omega
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨n.properDivisors \ s, Finset.sdiff_subset, key s hs⟩
  · rintro ⟨s, hs, hsum⟩
    refine ⟨n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
    rw [key s hs, hsum]
    have : ∑ i ∈ s, i ≤ ∑ i ∈ n.properDivisors, i := Finset.sum_le_sum_of_subset hs
    omega

/-- By complementation, an abundant `n` lies in `𝒫(n)` iff its excess does. -/
theorem weird_iff_excess_not_mem (n : ℕ) :
    n.Weird ↔ 0 < excess n ∧ (excess n).toNat ∉ subsetSums n := by
  rw [weird_iff]
  refine and_congr_right fun h => ?_
  have hn : n ≠ 0 := by rintro rfl; simp [excess] at h
  have he := excess_eq n hn
  have hle : n ≤ ∑ i ∈ n.properDivisors, i := by omega
  have hE : (excess n).toNat = (∑ i ∈ n.properDivisors, i) - n := by omega
  rw [hE, mem_subsetSums_compl hle]

/-- A multiple of a pseudoperfect number is pseudoperfect. -/
theorem Pseudoperfect.of_dvd {d n : ℕ} (h : d.Pseudoperfect) (hdn : d ∣ n) (hn : 0 < n) :
    n.Pseudoperfect := by
  obtain ⟨hd, s, hs, hsum⟩ := h
  obtain ⟨c, rfl⟩ := hdn
  have hc : 0 < c := Nat.pos_of_mul_pos_left hn
  refine ⟨hn, s.image (· * c), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have := hs ha
    rw [Nat.mem_properDivisors] at this ⊢
    exact ⟨Nat.mul_dvd_mul_right this.1 c, Nat.mul_lt_mul_of_pos_right this.2 hc⟩
  · rw [Finset.sum_image (fun a _ b _ (h : a * c = b * c) => Nat.eq_of_mul_eq_mul_right hc h)]
    rw [← Finset.sum_mul, hsum]

/-- Every proper divisor of a weird number is deficient or weird. -/
theorem weird_properDivisor {n d : ℕ} (h : n.Weird) (hd : d ∈ n.properDivisors) :
    d.Deficient ∨ d.Weird := by
  have hn := h.pos
  have hd0 : 0 < d := Nat.pos_of_mem_properDivisors hd
  have hdn : d ∣ n := (Nat.mem_properDivisors.mp hd).1
  rcases Nat.deficient_or_perfect_or_abundant hd0.ne with hdef | hab | hper
  · exact Or.inl hdef
  · by_cases hp : d.Pseudoperfect
    · exact absurd (Pseudoperfect.of_dvd hp hdn hn) h.2
    · exact Or.inr ⟨hab, hp⟩
  · exact absurd (Pseudoperfect.of_dvd hper.pseudoperfect hdn hn) h.2

/-- For a weird number the two usual definitions of primitivity agree: no weird proper divisor iff all
proper divisors are deficient. -/
theorem primitiveWeird_iff_deficient (n : ℕ) :
    PrimitiveWeird n ↔ n.Weird ∧ ∀ d ∈ n.properDivisors, d.Deficient := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, fun d hd => ?_⟩
    rcases weird_properDivisor h hd with h1 | h1
    · exact h1
    · exact absurd h1 (h' d hd)
  · rintro ⟨h, h'⟩
    refine ⟨h, fun d hd hw => ?_⟩
    have := h' d hd
    have hab := hw.1
    rw [Nat.Deficient] at this; rw [Nat.Abundant] at hab; omega

instance (n : ℕ) : Decidable (PrimitiveWeird n) := by
  unfold PrimitiveWeird; infer_instance

instance (n k p : ℕ) : Decidable (IsKthPrimeFactor n k p) := by
  unfold IsKthPrimeFactor; infer_instance

instance (n k p : ℕ) : Decidable (IsKthLargestPrimeFactor n k p) := by
  unfold IsKthLargestPrimeFactor; infer_instance

end LeanProofs
