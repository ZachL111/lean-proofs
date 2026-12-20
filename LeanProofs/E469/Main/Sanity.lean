import LeanProofs.E469.Main.Statements
import Mathlib.NumberTheory.FactorisationProperties

/-! Sanity checks for the definitions in `Statements.lean`.

* `IsSemiperfect` is Mathlib's `Nat.Pseudoperfect`.
* `IsPrimitiveSemiperfect` is "pseudoperfect with no pseudoperfect proper divisor", and it is the membership
  predicate of the set in `formal-conjectures`' `Erdos469.erdos_469`
  (`{n | 0 < n ∧ n.IsSumDivisors ∧ ∀ m < n, m ∣ n → ¬ m.IsSumDivisors}`, written out here).
* Small cases, evaluated by `decide` in the kernel: 6, 12, 18, 20, 24, 28, 40, 88, 104 are semiperfect; 1, 2, 8,
  70 are not (70 is weird); 6, 20, 28, 88, 104 are primitive semiperfect; 12, 18, 24, 40 are semiperfect but not
  primitive.
* The index set of the main theorem is nonempty (and contains 6). -/

namespace LeanProofs.E469.Main

/-- `IsSemiperfect` agrees with Mathlib's `Nat.Pseudoperfect`. -/
theorem isSemiperfect_iff_pseudoperfect (n : ℕ) : IsSemiperfect n ↔ n.Pseudoperfect := by
  unfold IsSemiperfect Nat.Pseudoperfect
  constructor
  · rintro ⟨hn, D, hD, hsum⟩
    exact ⟨hn, D, fun d hd => Nat.mem_properDivisors.mpr (hD d hd), hsum⟩
  · rintro ⟨hn, D, hD, hsum⟩
    exact ⟨hn, D, fun d hd => Nat.mem_properDivisors.mp (hD hd), hsum⟩

/-- `IsPrimitiveSemiperfect` in terms of Mathlib's notions; the right side is decidable. -/
theorem isPrimitiveSemiperfect_iff (n : ℕ) :
    IsPrimitiveSemiperfect n ↔ n.Pseudoperfect ∧ ∀ m ∈ n.properDivisors, ¬m.Pseudoperfect := by
  unfold IsPrimitiveSemiperfect
  simp only [isSemiperfect_iff_pseudoperfect, Nat.mem_properDivisors, and_imp]

/-- `IsPrimitiveSemiperfect` is the membership predicate of the set `A` in `formal-conjectures`'
`Erdos469.erdos_469`, where `n.IsSumDivisors` is `∃ S ⊆ n.properDivisors, ∑ d ∈ S, d = n`. -/
theorem isPrimitiveSemiperfect_iff_formalConjectures (n : ℕ) :
    IsPrimitiveSemiperfect n ↔
      0 < n ∧ (∃ S ⊆ n.properDivisors, ∑ d ∈ S, d = n) ∧
        ∀ m < n, m ∣ n → ¬∃ S ⊆ m.properDivisors, ∑ d ∈ S, d = m := by
  rw [isPrimitiveSemiperfect_iff]
  unfold Nat.Pseudoperfect
  constructor
  · rintro ⟨⟨hn, hS⟩, hmin⟩
    refine ⟨hn, hS, fun m hmn hmd hm => hmin m (Nat.mem_properDivisors.mpr ⟨hmd, hmn⟩) ⟨?_, hm⟩⟩
    exact Nat.pos_of_dvd_of_pos hmd hn
  · rintro ⟨hn, hS, hmin⟩
    refine ⟨⟨hn, hS⟩, fun m hm hpm => ?_⟩
    obtain ⟨hmd, hmn⟩ := Nat.mem_properDivisors.mp hm
    exact hmin m hmn hmd hpm.2

/-! ## Small cases -/

theorem isSemiperfect_6 : IsSemiperfect 6 := (isSemiperfect_iff_pseudoperfect 6).mpr (by decide +kernel)
theorem isSemiperfect_12 : IsSemiperfect 12 := (isSemiperfect_iff_pseudoperfect 12).mpr (by decide +kernel)
theorem isSemiperfect_18 : IsSemiperfect 18 := (isSemiperfect_iff_pseudoperfect 18).mpr (by decide +kernel)
theorem isSemiperfect_20 : IsSemiperfect 20 := (isSemiperfect_iff_pseudoperfect 20).mpr (by decide +kernel)
theorem isSemiperfect_24 : IsSemiperfect 24 := (isSemiperfect_iff_pseudoperfect 24).mpr (by decide +kernel)
theorem isSemiperfect_28 : IsSemiperfect 28 := (isSemiperfect_iff_pseudoperfect 28).mpr (by decide +kernel)
theorem isSemiperfect_40 : IsSemiperfect 40 := (isSemiperfect_iff_pseudoperfect 40).mpr (by decide +kernel)
theorem isSemiperfect_88 : IsSemiperfect 88 := (isSemiperfect_iff_pseudoperfect 88).mpr (by decide +kernel)
theorem isSemiperfect_104 : IsSemiperfect 104 := (isSemiperfect_iff_pseudoperfect 104).mpr (by decide +kernel)

theorem not_isSemiperfect_0 : ¬IsSemiperfect 0 := fun h => (Nat.lt_irrefl 0 h.1)
theorem not_isSemiperfect_1 : ¬IsSemiperfect 1 := by rw [isSemiperfect_iff_pseudoperfect]; decide +kernel
theorem not_isSemiperfect_2 : ¬IsSemiperfect 2 := by rw [isSemiperfect_iff_pseudoperfect]; decide +kernel
theorem not_isSemiperfect_8 : ¬IsSemiperfect 8 := by rw [isSemiperfect_iff_pseudoperfect]; decide +kernel
/-- 70 is abundant (its proper divisors sum to 74) but not semiperfect: the smallest weird number. -/
theorem not_isSemiperfect_70 : ¬IsSemiperfect 70 := by
  rw [isSemiperfect_iff_pseudoperfect]; decide +kernel
theorem weird_70 : Nat.Weird 70 := Nat.weird_seventy

theorem isPrimitiveSemiperfect_6 : IsPrimitiveSemiperfect 6 := by
  rw [isPrimitiveSemiperfect_iff]; decide +kernel
theorem isPrimitiveSemiperfect_20 : IsPrimitiveSemiperfect 20 := by
  rw [isPrimitiveSemiperfect_iff]; decide +kernel
theorem isPrimitiveSemiperfect_28 : IsPrimitiveSemiperfect 28 := by
  rw [isPrimitiveSemiperfect_iff]; decide +kernel
theorem isPrimitiveSemiperfect_88 : IsPrimitiveSemiperfect 88 := by
  rw [isPrimitiveSemiperfect_iff]; decide +kernel
theorem isPrimitiveSemiperfect_104 : IsPrimitiveSemiperfect 104 := by
  rw [isPrimitiveSemiperfect_iff]; decide +kernel

theorem not_isPrimitiveSemiperfect_12 : ¬IsPrimitiveSemiperfect 12 :=
  fun h => h.2 6 (by decide) (by decide) isSemiperfect_6
theorem not_isPrimitiveSemiperfect_18 : ¬IsPrimitiveSemiperfect 18 :=
  fun h => h.2 6 (by decide) (by decide) isSemiperfect_6
theorem not_isPrimitiveSemiperfect_24 : ¬IsPrimitiveSemiperfect 24 :=
  fun h => h.2 6 (by decide) (by decide) isSemiperfect_6
theorem not_isPrimitiveSemiperfect_40 : ¬IsPrimitiveSemiperfect 40 :=
  fun h => h.2 20 (by decide) (by decide) isSemiperfect_20
theorem not_isPrimitiveSemiperfect_70 : ¬IsPrimitiveSemiperfect 70 :=
  fun h => not_isSemiperfect_70 h.1

/-- The index set of `MainTheorem` is nonempty: 6 is primitive semiperfect. -/
theorem primitiveSemiperfect_nonempty : Nonempty {n : ℕ // IsPrimitiveSemiperfect n} :=
  ⟨⟨6, isPrimitiveSemiperfect_6⟩⟩

end LeanProofs.E469.Main
