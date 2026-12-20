import LeanProofs.OCP.DavenportCodes.Lemma4DP
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic


namespace LeanProofs.OCP.DavenportCodes.L4

open Finset Matrix

/-- The matrix with base-3 digits `c` (entry `(i, j)` is digit `3i + j`). -/
def matOf (c : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j => ((c / 3 ^ (3 * (i : ℕ) + j) % 3 : ℕ) : ZMod 3)

/-- Its code. -/
def matCode (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) : ℕ :=
  ∑ x ∈ range 9, (A ⟨x / 3 % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩).val * 3 ^ x

theorem sum_digits3 (c : ℕ) : ∀ n, ∑ x ∈ range n, c / 3 ^ x % 3 * 3 ^ x = c % 3 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by rw [sum_range_succ, sum_digits3 c n, Nat.mod_pow_succ]; ring

theorem matOf_matCode (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) : matOf (matCode A) = A := by
  ext i j
  have hc : ∀ x, (fun x => (A ⟨x / 3 % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩).val) x
      < 3 := fun x => ZMod.val_lt _
  have h := digit_pack 3 _ hc 9 (3 * (i : ℕ) + j) (by omega)
  have key : ∀ x, x = 3 * (i : ℕ) + j →
      A ⟨x / 3 % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩ = A i j := by
    rintro x rfl
    congr 1 <;> ext <;> simp <;> omega
  simp only [matOf, Matrix.of_apply, matCode]
  rw [h, key _ rfl, ZMod.natCast_zmod_val]

theorem matCode_matOf {c : ℕ} (hc : c < 3 ^ 9) : matCode (matOf c) = c := by
  have h := sum_digits3 c 9
  rw [Nat.mod_eq_of_lt hc] at h
  rw [matCode]
  conv_rhs => rw [← h]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  simp only [matOf, Matrix.of_apply]
  rw [show 3 * (x / 3 % 3) + x % 3 = x by omega, ZMod.val_natCast, Nat.mod_mod]

theorem matCode_lt (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) : matCode A < 3 ^ 9 :=
  pack_lt 3 _ (fun x => ZMod.val_lt _) 9

/-- The determinant of `matOf c`, as an integer. -/
def detZ (c : ℕ) : ℤ :=
  ((c / 3 ^ 0 % 3 : ℕ) : ℤ) * ((c / 3 ^ 4 % 3 : ℕ) : ℤ) * ((c / 3 ^ 8 % 3 : ℕ) : ℤ)
    - ((c / 3 ^ 0 % 3 : ℕ) : ℤ) * ((c / 3 ^ 5 % 3 : ℕ) : ℤ) * ((c / 3 ^ 7 % 3 : ℕ) : ℤ)
    - ((c / 3 ^ 1 % 3 : ℕ) : ℤ) * ((c / 3 ^ 3 % 3 : ℕ) : ℤ) * ((c / 3 ^ 8 % 3 : ℕ) : ℤ)
    + ((c / 3 ^ 1 % 3 : ℕ) : ℤ) * ((c / 3 ^ 5 % 3 : ℕ) : ℤ) * ((c / 3 ^ 6 % 3 : ℕ) : ℤ)
    + ((c / 3 ^ 2 % 3 : ℕ) : ℤ) * ((c / 3 ^ 3 % 3 : ℕ) : ℤ) * ((c / 3 ^ 7 % 3 : ℕ) : ℤ)
    - ((c / 3 ^ 2 % 3 : ℕ) : ℤ) * ((c / 3 ^ 4 % 3 : ℕ) : ℤ) * ((c / 3 ^ 6 % 3 : ℕ) : ℤ)

theorem det_matOf (c : ℕ) : (matOf c).det = ((detZ c : ℤ) : ZMod 3) := by
  rw [Matrix.det_fin_three]
  simp only [matOf, Matrix.of_apply, detZ, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero,
    mul_one, zero_add, add_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

theorem isUnit_zmod3 (x : ZMod 3) : IsUnit x ↔ x ≠ 0 := by
  rcases zmod3_cases x with rfl | rfl | rfl
  · exact ⟨fun h => absurd (isUnit_zero_iff.mp h) (by decide), fun h => absurd rfl h⟩
  · exact ⟨fun _ => by decide, fun _ => isUnit_one⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨⟨2, 2, by decide, by decide⟩, rfl⟩⟩

/-- Digit `x` (base 3) of `c`. -/
def dd (c x : ℕ) : ℕ := c / 3 ^ x % 3

/-- The positive and negative parts of the determinant of `matOf c`. -/
def detP (c : ℕ) : ℕ := dd c 0 * dd c 4 * dd c 8 + dd c 1 * dd c 5 * dd c 6 + dd c 2 * dd c 3 * dd c 7
def detN (c : ℕ) : ℕ := dd c 0 * dd c 5 * dd c 7 + dd c 1 * dd c 3 * dd c 8 + dd c 2 * dd c 4 * dd c 6

theorem detZ_eq (c : ℕ) : detZ c = (detP c : ℤ) - detN c := by
  simp only [detZ, detP, detN, dd]; push_cast; ring

/-- `1` if `matOf c` is invertible. -/
def fG (c : ℕ) : ℕ := if (detP c + 2 * detN c) % 3 = 0 then 0 else 1

theorem fG_eq (c : ℕ) : fG c = if detZ c % 3 = 0 then 0 else 1 := by
  have : (detZ c % 3 = 0) ↔ ((detP c + 2 * detN c) % 3 = 0) := by rw [detZ_eq]; omega
  simp only [fG, this]

theorem count_G0 : rsum (fun c => fG (6561 * 0 + c)) 6561 = 3456 := by decide +kernel
theorem count_G1 : rsum (fun c => fG (6561 * 1 + c)) 6561 = 3888 := by decide +kernel
theorem count_G2 : rsum (fun c => fG (6561 * 2 + c)) 6561 = 3888 := by decide +kernel

theorem count_G : ∑ c ∈ range (3 ^ 9), fG c = 11232 := by
  rw [show 3 ^ 9 = 3 * 6561 by norm_num, sum_range_three_mul, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero, zero_add, ← rsum_eq, ← rsum_eq, ← rsum_eq, count_G0, count_G1, count_G2]
  all_goals norm_num

end LeanProofs.OCP.DavenportCodes.L4
