import LeanProofs.Common.IterScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Repeated reduction of the cap: the state machine of the increment proofs, over real numbers

Scalar model of the proofs of Proposition 6 of `repeated-smoothing` (erdos-142 commit 1d79401,
`repeated-smoothing/main.tex` l.663-863) and of Theorem 2.6 of `replica-permutation`
(`replica-permutation/main.tex` l.727-795). The two proofs have the same transition table; they differ in the
initial budget, in the threshold `v_*`, and in how the rank of the winning Bohr set is bounded, which is
done in the papers' own directories.

A state is an ordinary state (eq. (19) of RS, (2.x "ord-state") of RP) at cap index `k` with log energy `v`
and budget `m`; or a stage `i` of a Case 2 string (eq. (24)) entered at cap index `k` with frozen shell
height `b`, energy `v` and budget `m`; or `done`: a successful cap test. The relation `CStep` has one
constructor for each transition the texts allow; each constructor carries exactly the guarantees the text
states for that transition.
-/

namespace LeanProofs.CapReduction

open LeanProofs.IterScalar

/-- The constants: `τ`; the large parameter `U` (`L` in RS); `J = ⌊1/τ⌋ + 1`; `v_*`; `δ0 = 2|log(1-2η₀)|`;
`ζ`, `s₀`, `K`, `B₀` of "Choice of fixed constants"; `C9` from `v ≤ b + O_{η₀}(1)` in eq. (9); `Cs = C_{s₀}`,
`Cζ = C_ζ`; and `vA`, an upper bound for `v` whenever the bounded branch is taken (RP l.756; `vA = U` in RS,
where no such bound is stated). -/
structure CapPar where
  τ : ℝ
  U : ℝ
  J : ℕ
  vstar : ℝ
  δ0 : ℝ
  ζ : ℝ
  s0 : ℝ
  K : ℝ
  B0 : ℝ
  C9 : ℝ
  Cs : ℝ
  Cζ : ℝ
  vA : ℝ

namespace CapPar

variable (P : CapPar)

/-- The caps `a_k = max(v_*/4, U^{1-kτ})`. -/
noncomputable def cap (k : ℕ) : ℝ := max (P.vstar / 4) (P.U ^ (1 - (k : ℝ) * P.τ))

/-- `d_i = 1 - 4ζ(2^i - 1)` (eq. (24)). -/
def d (i : ℕ) : ℝ := 1 - 4 * P.ζ * (2 ^ i - 1)

/-- The factor by which `m/v^τ` can grow at a cap reduction. -/
noncomputable def F : ℝ := max 2 (P.Cs * (8 / P.s0) ^ P.τ)

/-- The factor by which `v` can drop at a cap reduction. -/
noncomputable def φ : ℝ := P.s0 / 8

end CapPar

/-- The inequalities between the constants that the proofs ask for in "Choice of fixed constants" and
around it. -/
structure CapCond (P : CapPar) : Prop where
  τ_pos : 0 < P.τ
  τ_le : P.τ ≤ 1
  U_ge : 1 ≤ P.U
  J_pos : 1 ≤ P.J
  vstar_pos : 0 < P.vstar
  vstar_le : P.vstar ≤ 1
  capJ : P.U ^ (1 - (P.J : ℝ) * P.τ) ≤ P.vstar / 4
  δ0_nonneg : 0 ≤ P.δ0
  δ0_le : P.J * P.δ0 ≤ P.vstar / 4
  ζ_pos : 0 < P.ζ
  ζ_le : 4 * P.ζ * (2 ^ P.J - 1) ≤ 1 / 10
  s0_pos : 0 < P.s0
  s0_le : 2 * P.s0 ≤ P.ζ
  Cζ_le : P.Cζ ≤ (P.ζ / P.s0) ^ P.τ
  K_ge : 4 ≤ P.K
  Cs_ge : 1 ≤ P.Cs
  Cs_le : P.Cs ≤ (P.K / 2) ^ P.τ
  B0_ge : 1 ≤ P.B0
  C9_le : P.C9 ≤ P.B0
  B0_s0 : P.vstar ≤ P.s0 * P.B0 / 4
  B0_ζ : P.vstar ≤ P.ζ * P.B0

/-- The branch in which a candidate Bohr set was built: `A` bounded part (Lemma 5), `C` Case 1 (Lemma 4 on
`h/D` or `F`), `D` Case 2 (Lemma 4 on `(h, X)`). -/
inductive Branch
  | A | C | D

/-- States of the proof. -/
inductive CState
  | ord (k : ℕ) (v m : ℝ) (idx : ℕ)
  | str (k i : ℕ) (b v m : ℝ) (idx : ℕ)
  | done (k : ℕ) (v m b : ℝ) (br : Branch)

/-- The transition table. `b` is the shell height of eq. (9) (`B₀ ≤ b ≤ a_k`, `v ≤ b + C9`).
* `A_succ`, `A_fail`: bounded branch; on a failed test `f' = f*μ_C`, `q' = q`, `v` drops by at most `δ0`.
* `B_same`: Case 1 with `v_Y ≥ K b`: same cap, `q' = Y`, `m' = max(m, m_Y)`, `m_Y ≤ C_{s₀} m`.
* `C_succ`, `C_fail`: Case 1 otherwise; after a failed test the new energy is at least `s₀ b/4` and the
  budget is `m` or `max(m, m_Y)`.
* `D_enter`: Case 2 (`v < s₀ b`), stage 0 of the string.
* `D_return`: `v_Y ≥ ζ b`, back to an ordinary state at cap `k+i` with `(f_i°, Y, max(m, m_Y))`, `m_Y ≤ C_ζ m`.
* `D_succ`, `D_next`: Lemma 4 on `(h, X)` and the cap test; on failure (24) holds at stage `i+1`. -/
inductive CStep (P : CapPar) : CState → CState → Prop
  | A_succ (k : ℕ) (v m : ℝ) (idx : ℕ) (hA : v ≤ P.vA) : CStep P (.ord k v m idx) (.done k v m 0 .A)
  | A_fail (k : ℕ) (v m : ℝ) (idx : ℕ) (v' : ℝ) (hA : v ≤ P.vA) (h1 : v - P.δ0 ≤ v')
      (h2 : v' ≤ P.cap (k + 1)) : CStep P (.ord k v m idx) (.ord (k + 1) v' m idx)
  | B_same (k : ℕ) (v m : ℝ) (idx : ℕ) (b v' m' : ℝ) (hb : P.B0 ≤ b) (hba : b ≤ P.cap k)
      (hvb : v ≤ b + P.C9) (hs : P.s0 * b ≤ v) (h1 : P.K * b ≤ v') (h2 : v' ≤ P.cap k) (h3 : m ≤ m')
      (h4 : m' ≤ P.Cs * m) : CStep P (.ord k v m idx) (.ord k v' m' (idx + 1))
  | C_succ (k : ℕ) (v m : ℝ) (idx : ℕ) (b : ℝ) (hb : P.B0 ≤ b) (hba : b ≤ P.cap k)
      (hvb : v ≤ b + P.C9) (hs : P.s0 * b ≤ v) : CStep P (.ord k v m idx) (.done k v m b .C)
  | C_fail (k : ℕ) (v m : ℝ) (idx : ℕ) (b v' m' : ℝ) (idx' : ℕ) (hb : P.B0 ≤ b) (hba : b ≤ P.cap k)
      (hvb : v ≤ b + P.C9) (hs : P.s0 * b ≤ v) (h1 : P.s0 * b / 4 ≤ v') (h2 : v' ≤ P.cap (k + 1))
      (h3 : m ≤ m') (h4 : m' ≤ P.Cs * m) (h5 : idx' ≤ idx + 1) :
      CStep P (.ord k v m idx) (.ord (k + 1) v' m' idx')
  | D_enter (k : ℕ) (v m : ℝ) (idx : ℕ) (b : ℝ) (hb : P.B0 ≤ b) (hba : b ≤ P.cap k)
      (hvb : v ≤ b + P.C9) (hs : v < P.s0 * b) : CStep P (.ord k v m idx) (.str k 0 b v m idx)
  | D_return (k i : ℕ) (b v m : ℝ) (idx : ℕ) (v' m' : ℝ) (h1 : P.ζ * b ≤ v') (h2 : v' ≤ P.cap (k + i))
      (h3 : m ≤ m') (h4 : m' ≤ P.Cζ * m) : CStep P (.str k i b v m idx) (.ord (k + i) v' m' (idx + 1))
  | D_succ (k i : ℕ) (b v m : ℝ) (idx : ℕ) : CStep P (.str k i b v m idx) (.done (k + i) v m b .D)
  | D_next (k i : ℕ) (b v m : ℝ) (idx : ℕ) (h : P.d (i + 1) * b ≤ P.cap (k + i + 1)) :
      CStep P (.str k i b v m idx) (.str k (i + 1) b v m idx)

section cap

variable {P : CapPar}

theorem cap_ge (P : CapPar) (k : ℕ) : P.vstar / 4 ≤ P.cap k := le_max_left _ _

theorem cap_anti (hC : CapCond P) {k k' : ℕ} (h : k ≤ k') : P.cap k' ≤ P.cap k := by
  unfold CapPar.cap
  apply max_le_max le_rfl
  apply Real.rpow_le_rpow_of_exponent_le hC.U_ge
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  nlinarith [hC.τ_pos]

theorem cap_of_ge_J (hC : CapCond P) {k : ℕ} (h : P.J ≤ k) : P.cap k = P.vstar / 4 := by
  apply le_antisymm _ (cap_ge P k)
  have h1 := cap_anti hC h
  have h2 : P.cap P.J = P.vstar / 4 := by
    unfold CapPar.cap; exact max_eq_left hC.capJ
  linarith

/-- `a_k ≤ U^τ a_{k+1}` (RS l.689; RP has the weaker `(4/v_*) U^τ`). -/
theorem cap_ratio (hC : CapCond P) (k : ℕ) : P.cap k ≤ P.U ^ P.τ * P.cap (k + 1) := by
  have hU0 : 0 < P.U := by linarith [hC.U_ge]
  have hUτ : 1 ≤ P.U ^ P.τ := Real.one_le_rpow hC.U_ge hC.τ_pos.le
  have hv := hC.vstar_pos
  unfold CapPar.cap
  apply max_le
  · calc P.vstar / 4 ≤ 1 * (P.vstar / 4) := by linarith
      _ ≤ P.U ^ P.τ * (P.vstar / 4) := by apply mul_le_mul_of_nonneg_right hUτ; positivity
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have e : P.U ^ (1 - (k : ℝ) * P.τ) = P.U ^ P.τ * P.U ^ (1 - ((k + 1 : ℕ) : ℝ) * P.τ) := by
      rw [← Real.rpow_add hU0]; congr 1; push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem cap_zero_eq (hC : CapCond P) : P.cap 0 = P.U := by
  unfold CapPar.cap
  simp only [Nat.cast_zero, zero_mul, sub_zero, Real.rpow_one]
  apply max_eq_right
  linarith [hC.vstar_le, hC.U_ge]

theorem d_ge (hC : CapCond P) {i : ℕ} (h : i ≤ P.J) : 9 / 10 ≤ P.d i := by
  unfold CapPar.d
  have h1 : (2 : ℝ) ^ i ≤ 2 ^ P.J := pow_le_pow_right₀ (by norm_num) h
  have h2 := hC.ζ_le
  have h3 := hC.ζ_pos
  nlinarith

theorem d_le_one (hC : CapCond P) (i : ℕ) : P.d i ≤ 1 := by
  unfold CapPar.d
  have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  nlinarith [hC.ζ_pos]

theorem F_ge (P : CapPar) : 2 ≤ P.F := le_max_left _ _

end cap

end LeanProofs.CapReduction
