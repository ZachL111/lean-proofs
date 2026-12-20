import LeanProofs.OCP.Erdos470IStructure.SeedTable

/-!
# Lemma 3 of `erdos470-i/structure`, base `h = 315`: data

The divisors of `315`, `σ(315) = 624`, the nine holes of `𝒟(315)` in `[0, 624]` (`seed_D315`), the gaps of `𝒫(315)`
(`seed_gap315`), and the complete lists of primes in `[311, 519]` and `[311, 627]`. All by kernel evaluation.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

/-- The divisors of `315`. -/
def seedDs315 : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

/-- Its proper divisors, in decreasing order. -/
def seedPd315 : List ℕ := [105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]

/-- The holes of `𝒟(315)` in `[0, σ(315)]`. -/
def seedHolesL315 : List ℕ := [2, 307, 310, 311, 312, 313, 314, 317, 622]

/-- The holes, as a finite set. -/
def seedHoles315 : Finset ℕ := seedHolesL315.toFinset

/-- Rows 0 of the table of pairs. -/
def seedPp315_0 : List ℕ := [311, 313]

/-- Rows 1 of the table of pairs. -/
def seedPp315_1 : List ℕ := [317, 331]

/-- Rows 2 of the table of pairs. -/
def seedPp315_2 : List ℕ := [337, 347]

/-- Rows 3 of the table of pairs. -/
def seedPp315_3 : List ℕ := [349, 353]

/-- Rows 4 of the table of pairs. -/
def seedPp315_4 : List ℕ := [359, 367]

/-- Rows 5 of the table of pairs. -/
def seedPp315_5 : List ℕ := [373, 379]

/-- Rows 6 of the table of pairs. -/
def seedPp315_6 : List ℕ := [383, 389]

/-- Rows 7 of the table of pairs. -/
def seedPp315_7 : List ℕ := [397, 401]

/-- Rows 8 of the table of pairs. -/
def seedPp315_8 : List ℕ := [409, 419, 421]

/-- Rows 9 of the table of pairs. -/
def seedPp315_9 : List ℕ := [431, 433, 439]

/-- Rows 10 of the table of pairs. -/
def seedPp315_10 : List ℕ := [443, 449, 457]

/-- Rows 11 of the table of pairs. -/
def seedPp315_11 : List ℕ := [461, 463, 467, 479]

/-- Rows 12 of the table of pairs. -/
def seedPp315_12 : List ℕ := [487, 491, 499, 503, 509]

/-- The primes of `[311, 519]`. -/
def seedPp315 : List ℕ := seedPp315_0 ++ seedPp315_1 ++ seedPp315_2 ++ seedPp315_3 ++ seedPp315_4 ++ seedPp315_5 ++ seedPp315_6 ++ seedPp315_7 ++ seedPp315_8 ++ seedPp315_9 ++ seedPp315_10 ++ seedPp315_11 ++ seedPp315_12

/-- The primes of `[311, 627]`. -/
def seedPq315 : List ℕ := [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619]

theorem seed_ds315 : seedDs315.toFinset = Nat.divisors 315 := by decide +kernel

theorem seed_ds315_nodup : seedDs315.Nodup := by decide +kernel

theorem seed_ds315_sum : seedDs315.sum = 624 := by decide +kernel

theorem seed_properSum315 : properSum 315 + 6 = 315 := by
  have h1 : Nat.properDivisors 315 = seedPd315.toFinset := by decide +kernel
  have h2 : seedPd315.Nodup := by decide +kernel
  unfold properSum; rw [h1, List.sum_toFinset _ h2]; decide +kernel

theorem seed_holes315_card : seedHoles315.card ≤ 9 := by decide +kernel

theorem seed_D315_k0 : rangeAllK (fun y => anyK (Nat.beq y) seedHolesL315 || (bitsOf seedDs315).testBit y) 0 625 = true := by
  decide +kernel

theorem seed_D315 : ∀ y, y ≤ seedDs315.sum → y ∉ seedHoles315 → y ∈ sums (Nat.divisors 315) := by
  intro y hy hyH
  rw [seed_ds315_sum] at hy
  rw [← seed_ds315, ← testBit_bitsOf _ seed_ds315_nodup]
  have key : y ∈ seedHoles315 ∨ (bitsOf seedDs315).testBit y = true := by
    exact seed_D_of_k seed_D315_k0 (by omega) (by omega)
  rcases key with h | h
  · exact absurd h hyH
  · exact h

theorem seed_small315 : ∀ b, b ≤ 28 → b ≠ 2 → b ∈ sums (Nat.divisors 315) := by
  have key : ∀ b < 29, b ≠ 2 → b ∉ seedHoles315 := by decide +kernel
  intro b hb hb2
  exact seed_D315 b (by rw [seed_ds315_sum]; omega) (key b (by omega) hb2)

theorem seed_gap315 : GapAll (ppSums 315) (properSum 315) 2 := by
  have h1 : Nat.properDivisors 315 = seedPd315.toFinset := by decide +kernel
  have h2 : seedPd315.Nodup := by decide +kernel
  have h3 : gapRec seedPd315 = 2 := by decide +kernel
  have := gapAll_gapRec seedPd315 h2
  rw [h3] at this
  unfold ppSums properSum
  rw [h1, List.sum_toFinset _ h2, List.map_id']
  exact this

theorem seed_Pp315_complete : primesComplete seedPp315 311 209 = true := by decide +kernel

theorem seed_Pq315_complete : primesComplete seedPq315 311 317 = true := by decide +kernel

end LeanProofs.OCP.Erdos470IStructure
