import LeanProofs.OCP.Erdos470IStructure.SeedTable

/-!
# Lemma 3 of `erdos470-i/structure`, base `h = 1155`: data

The divisors of `1155`, `σ(1155) = 2304`, the nine holes of `𝒟(1155)` in `[0, 2304]` (`seed_D1155`), the gaps of `𝒫(1155)`
(`seed_gap1155`), and the complete lists of primes in `[1151, 1536]` and `[1151, 1731]`. All by kernel evaluation.
-/

namespace LeanProofs.OCP.Erdos470IStructure

open Finset LeanProofs.OddWeird

/-- The divisors of `1155`. -/
def seedDs1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

/-- Its proper divisors, in decreasing order. -/
def seedPd1155 : List ℕ := [385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1]

/-- The holes of `𝒟(1155)` in `[0, σ(1155)]`. -/
def seedHolesL1155 : List ℕ := [2, 1147, 1150, 1151, 1152, 1153, 1154, 1157, 2302]

/-- The holes, as a finite set. -/
def seedHoles1155 : Finset ℕ := seedHolesL1155.toFinset

/-- Rows 0 of the table of pairs. -/
def seedPp1155_0 : List ℕ := [1151]

/-- Rows 1 of the table of pairs. -/
def seedPp1155_1 : List ℕ := [1153]

/-- Rows 2 of the table of pairs. -/
def seedPp1155_2 : List ℕ := [1163]

/-- Rows 3 of the table of pairs. -/
def seedPp1155_3 : List ℕ := [1171]

/-- Rows 4 of the table of pairs. -/
def seedPp1155_4 : List ℕ := [1181]

/-- Rows 5 of the table of pairs. -/
def seedPp1155_5 : List ℕ := [1187]

/-- Rows 6 of the table of pairs. -/
def seedPp1155_6 : List ℕ := [1193]

/-- Rows 7 of the table of pairs. -/
def seedPp1155_7 : List ℕ := [1201]

/-- Rows 8 of the table of pairs. -/
def seedPp1155_8 : List ℕ := [1213]

/-- Rows 9 of the table of pairs. -/
def seedPp1155_9 : List ℕ := [1217]

/-- Rows 10 of the table of pairs. -/
def seedPp1155_10 : List ℕ := [1223]

/-- Rows 11 of the table of pairs. -/
def seedPp1155_11 : List ℕ := [1229]

/-- Rows 12 of the table of pairs. -/
def seedPp1155_12 : List ℕ := [1231]

/-- Rows 13 of the table of pairs. -/
def seedPp1155_13 : List ℕ := [1237]

/-- Rows 14 of the table of pairs. -/
def seedPp1155_14 : List ℕ := [1249]

/-- Rows 15 of the table of pairs. -/
def seedPp1155_15 : List ℕ := [1259]

/-- Rows 16 of the table of pairs. -/
def seedPp1155_16 : List ℕ := [1277]

/-- Rows 17 of the table of pairs. -/
def seedPp1155_17 : List ℕ := [1279]

/-- Rows 18 of the table of pairs. -/
def seedPp1155_18 : List ℕ := [1283]

/-- Rows 19 of the table of pairs. -/
def seedPp1155_19 : List ℕ := [1289]

/-- Rows 20 of the table of pairs. -/
def seedPp1155_20 : List ℕ := [1291]

/-- Rows 21 of the table of pairs. -/
def seedPp1155_21 : List ℕ := [1297]

/-- Rows 22 of the table of pairs. -/
def seedPp1155_22 : List ℕ := [1301]

/-- Rows 23 of the table of pairs. -/
def seedPp1155_23 : List ℕ := [1303]

/-- Rows 24 of the table of pairs. -/
def seedPp1155_24 : List ℕ := [1307]

/-- Rows 25 of the table of pairs. -/
def seedPp1155_25 : List ℕ := [1319]

/-- Rows 26 of the table of pairs. -/
def seedPp1155_26 : List ℕ := [1321]

/-- Rows 27 of the table of pairs. -/
def seedPp1155_27 : List ℕ := [1327]

/-- Rows 28 of the table of pairs. -/
def seedPp1155_28 : List ℕ := [1361]

/-- Rows 29 of the table of pairs. -/
def seedPp1155_29 : List ℕ := [1367, 1373]

/-- Rows 30 of the table of pairs. -/
def seedPp1155_30 : List ℕ := [1381, 1399]

/-- Rows 31 of the table of pairs. -/
def seedPp1155_31 : List ℕ := [1409, 1423]

/-- Rows 32 of the table of pairs. -/
def seedPp1155_32 : List ℕ := [1427, 1429]

/-- Rows 33 of the table of pairs. -/
def seedPp1155_33 : List ℕ := [1433, 1439]

/-- Rows 34 of the table of pairs. -/
def seedPp1155_34 : List ℕ := [1447, 1451]

/-- Rows 35 of the table of pairs. -/
def seedPp1155_35 : List ℕ := [1453, 1459]

/-- Rows 36 of the table of pairs. -/
def seedPp1155_36 : List ℕ := [1471, 1481]

/-- Rows 37 of the table of pairs. -/
def seedPp1155_37 : List ℕ := [1483, 1487, 1489]

/-- Rows 38 of the table of pairs. -/
def seedPp1155_38 : List ℕ := [1493, 1499, 1511]

/-- Rows 39 of the table of pairs. -/
def seedPp1155_39 : List ℕ := [1523, 1531]

/-- The primes of `[1151, 1536]`. -/
def seedPp1155 : List ℕ := seedPp1155_0 ++ seedPp1155_1 ++ seedPp1155_2 ++ seedPp1155_3 ++ seedPp1155_4 ++ seedPp1155_5 ++ seedPp1155_6 ++ seedPp1155_7 ++ seedPp1155_8 ++ seedPp1155_9 ++ seedPp1155_10 ++ seedPp1155_11 ++ seedPp1155_12 ++ seedPp1155_13 ++ seedPp1155_14 ++ seedPp1155_15 ++ seedPp1155_16 ++ seedPp1155_17 ++ seedPp1155_18 ++ seedPp1155_19 ++ seedPp1155_20 ++ seedPp1155_21 ++ seedPp1155_22 ++ seedPp1155_23 ++ seedPp1155_24 ++ seedPp1155_25 ++ seedPp1155_26 ++ seedPp1155_27 ++ seedPp1155_28 ++ seedPp1155_29 ++ seedPp1155_30 ++ seedPp1155_31 ++ seedPp1155_32 ++ seedPp1155_33 ++ seedPp1155_34 ++ seedPp1155_35 ++ seedPp1155_36 ++ seedPp1155_37 ++ seedPp1155_38 ++ seedPp1155_39

/-- The primes of `[1151, 1731]`. -/
def seedPq1155 : List ℕ := [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723]

theorem seed_ds1155 : seedDs1155.toFinset = Nat.divisors 1155 := by decide +kernel

theorem seed_ds1155_nodup : seedDs1155.Nodup := by decide +kernel

theorem seed_ds1155_sum : seedDs1155.sum = 2304 := by decide +kernel

theorem seed_properSum1155 : properSum 1155 + 6 = 1155 := by
  have h1 : Nat.properDivisors 1155 = seedPd1155.toFinset := by decide +kernel
  have h2 : seedPd1155.Nodup := by decide +kernel
  unfold properSum; rw [h1, List.sum_toFinset _ h2]; decide +kernel

theorem seed_holes1155_card : seedHoles1155.card ≤ 9 := by decide +kernel

theorem seed_D1155_k0 : rangeAllK (fun y => anyK (Nat.beq y) seedHolesL1155 || (bitsOf seedDs1155).testBit y) 0 400 = true := by
  decide +kernel

theorem seed_D1155_k1 : rangeAllK (fun y => anyK (Nat.beq y) seedHolesL1155 || (bitsOf seedDs1155).testBit y) 400 400 = true := by
  decide +kernel

theorem seed_D1155_k2 : rangeAllK (fun y => anyK (Nat.beq y) seedHolesL1155 || (bitsOf seedDs1155).testBit y) 800 400 = true := by
  decide +kernel

theorem seed_D1155_k3 : rangeAllK (fun y => anyK (Nat.beq y) seedHolesL1155 || (bitsOf seedDs1155).testBit y) 1200 400 = true := by
  decide +kernel

theorem seed_D1155_k4 : rangeAllK (fun y => anyK (Nat.beq y) seedHolesL1155 || (bitsOf seedDs1155).testBit y) 1600 400 = true := by
  decide +kernel

theorem seed_D1155_k5 : rangeAllK (fun y => anyK (Nat.beq y) seedHolesL1155 || (bitsOf seedDs1155).testBit y) 2000 305 = true := by
  decide +kernel

theorem seed_D1155 : ∀ y, y ≤ seedDs1155.sum → y ∉ seedHoles1155 → y ∈ sums (Nat.divisors 1155) := by
  intro y hy hyH
  rw [seed_ds1155_sum] at hy
  rw [← seed_ds1155, ← testBit_bitsOf _ seed_ds1155_nodup]
  have key : y ∈ seedHoles1155 ∨ (bitsOf seedDs1155).testBit y = true := by
    by_cases c0 : y < 400
    · exact seed_D_of_k seed_D1155_k0 (by omega) (by omega)
    by_cases c1 : y < 800
    · exact seed_D_of_k seed_D1155_k1 (by omega) (by omega)
    by_cases c2 : y < 1200
    · exact seed_D_of_k seed_D1155_k2 (by omega) (by omega)
    by_cases c3 : y < 1600
    · exact seed_D_of_k seed_D1155_k3 (by omega) (by omega)
    by_cases c4 : y < 2000
    · exact seed_D_of_k seed_D1155_k4 (by omega) (by omega)
    exact seed_D_of_k seed_D1155_k5 (by omega) (by omega)
  rcases key with h | h
  · exact absurd h hyH
  · exact h

theorem seed_small1155 : ∀ b, b ≤ 28 → b ≠ 2 → b ∈ sums (Nat.divisors 1155) := by
  have key : ∀ b < 29, b ≠ 2 → b ∉ seedHoles1155 := by decide +kernel
  intro b hb hb2
  exact seed_D1155 b (by rw [seed_ds1155_sum]; omega) (key b (by omega) hb2)

theorem seed_gap1155 : GapAll (ppSums 1155) (properSum 1155) 2 := by
  have h1 : Nat.properDivisors 1155 = seedPd1155.toFinset := by decide +kernel
  have h2 : seedPd1155.Nodup := by decide +kernel
  have h3 : gapRec seedPd1155 = 2 := by decide +kernel
  have := gapAll_gapRec seedPd1155 h2
  rw [h3] at this
  unfold ppSums properSum
  rw [h1, List.sum_toFinset _ h2, List.map_id']
  exact this

theorem seed_Pp1155_complete : primesComplete seedPp1155 1151 386 = true := by decide +kernel

theorem seed_Pq1155_complete : primesComplete seedPq1155 1151 581 = true := by decide +kernel

end LeanProofs.OCP.Erdos470IStructure
