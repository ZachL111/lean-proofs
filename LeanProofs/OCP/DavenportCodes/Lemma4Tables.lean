import LeanProofs.OCP.DavenportCodes.Lemma4DP
import LeanProofs.OCP.DavenportCodes.Statements


namespace LeanProofs.OCP.DavenportCodes.L4

open Finset Matrix

/-- The vector of `𝔽_3^3` with code `c` (digits of `c` in base 3). -/
def vec3 (c : ℕ) : Fin 3 → ZMod 3 := ![((c % 3 : ℕ) : ZMod 3), ((c / 3 % 3 : ℕ) : ZMod 3), ((c / 9 % 3 : ℕ) : ZMod 3)]

/-- The code of a vector of `𝔽_3^3`. -/
def code (x : Fin 3 → ZMod 3) : ℕ := (x 0).val + 3 * (x 1).val + 9 * (x 2).val

theorem vec3_code : ∀ x : Fin 3 → ZMod 3, vec3 (code x) = x := by decide

theorem code_vec3 : ∀ c : Fin 27, code (vec3 c) = c := by decide

theorem code_lt (x : Fin 3 → ZMod 3) : code x < 27 := by
  unfold code
  have := (x 0).val_lt; have := (x 1).val_lt; have := (x 2).val_lt
  omega

theorem code_eq_zero (x : Fin 3 → ZMod 3) : code x = 0 ↔ x = 0 := by
  constructor
  · intro h; rw [← vec3_code x, h]; decide
  · rintro rfl; rfl

/-- Coefficient `j` of the form `l`, from the table `FD`. -/
def fN (l j : ℕ) : ℕ := dg3 FD (3 * l + j)

theorem formL_val : ∀ (l : Fin 13) (j : Fin 3), (formL l j).val = fN l j := by decide

/-- `l(x)` for the form `l` and the vector with code `x`, from the table `DT`. -/
def dotN (l x : ℕ) : ℕ := dg3 DT (27 * l + x)

theorem dot_val : ∀ (l : Fin 13) (x : Fin 27), (formL l ⬝ᵥ vec3 x).val = dotN l x := by decide

/-- `h(x)` for the vectors with codes `h`, `x`, from the table `HT`. -/
def hdN (h x : ℕ) : ℕ := dg3 HT (27 * h + x)

theorem hdot_val : ∀ (h x : Fin 27), (vec3 h ⬝ᵥ vec3 x).val = hdN h x := by decide

theorem wl_table : ∀ (l : Fin 13) (u : Fin 3), wl l u = rsum (fun x => w u (dotN l x) * 32 ^ x) 27 := by
  decide +kernel

theorem fl_table : ∀ (l : Fin 10) (u : Fin 3), fl l u = rsum (fun j => u * fN l j * 32 ^ j) 3 := by
  decide +kernel

theorem km_table_b : rall (fun x => rall (fun m => rall (fun h =>
    Nat.testBit (km x m) h == !((hdN h x + (m + 14) / 3 % 3) % 3 == 0)) 27) 27) 27 = true := by
  decide +kernel

theorem km_table (x m h : ℕ) (hx : x < 27) (hm : m < 27) (hh : h < 27) :
    Nat.testBit (km x m) h = !((hdN h x + (m + 14) / 3 % 3) % 3 == 0) := by
  have := km_table_b
  rw [rall_iff] at this
  have := this x hx
  rw [rall_iff] at this
  have := this m hm
  rw [rall_iff] at this
  simpa using this h hh

theorem bal_mul : ∀ u v : ZMod 3, bal3 u * bal3 v = (w u.val v.val : ℤ) - 1 := by decide

theorem w_le (u v : ℕ) : w u v ≤ 2 := by
  unfold w; cases Nat.beq u 0 <;> cases Nat.beq v 0 <;> cases Nat.beq u v <;> simp

end LeanProofs.OCP.DavenportCodes.L4
