import LeanProofs.OCP.CatalanTriangleParity.Conjectures
import LeanProofs.OCP.CatalanTriangleParity.Statements

/-! # Bridges from the paper's Lean (catalan-triangle-parity) to the statements -/

namespace LeanProofs.OCP.CatalanTriangleParity

open Finset

theorem S_eq (m p n : ℕ) : Paper.S m p n = catSum m p n := rfl
theorem D_eq' (n : ℕ) : Paper.D n = D n := rfl
theorem Hc_eq (n : ℕ) : Paper.Hc n = H n := rfl

theorem e_eq : ∀ R u, Paper.e R u = ecoef R u
  | 0, u => rfl
  | R + 1, u => by simp only [Paper.e, ecoef, e_eq R u, e_eq R (u - 1)]

theorem G_eq (R n : ℕ) : ∀ t z, Paper.G R n t z = Gch R n t z
  | 0, z => by simp [Paper.G, Gch, e_eq]
  | t + 1, z => by simp [Paper.G, Gch, G_eq R n t]

theorem theorem_7 : Paper.Theorem_7 := by
  intro R n _
  refine ⟨fun t => ?_, fun m p hmp hp => ?_⟩
  · rw [G_eq]; exact Tsum_eq R n t
  · have h := chain_catalan m p n hp (by omega)
    rw [show (m + p - 1) / 2 = R by omega] at h
    rw [G_eq, S_eq]; exact h

theorem theorem_3 : Paper.Theorem_3 := by
  intro r n hn
  have h := corrected73_s1 r n hn
  unfold Corrected73 at h
  norm_num at h
  rw [S_eq, D_eq', Hc_eq, mul_comm 2 (D n)]
  have e : ∀ (c : Prop) [Decidable c], (if c then 2 * H n else 0) = (if c then H n * 2 else 0) :=
    fun c _ => by split_ifs <;> ring
  rw [e]
  convert h using 2
  norm_num

theorem theorem_3_nonvacuous : ∃ n : ℕ, 3 ≤ n := ⟨3, le_rfl⟩
theorem theorem_7_nonvacuous : ∃ R n m p : ℕ, 1 ≤ n ∧ m + p = 2 * R + 1 ∧ 2 ≤ p :=
  ⟨1, 1, 1, 2, le_rfl, rfl, le_rfl⟩

end LeanProofs.OCP.CatalanTriangleParity
