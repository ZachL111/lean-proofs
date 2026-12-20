import LeanProofs.Common.CapReductionInv

/-!
# Repeated reduction of the cap: termination

`pot` is a potential that is nonnegative on the invariant and drops by at least `log 2` at every transition
(this is the text's "during a string of transitions with no cap reduction the log energy at least doubles
each time, and it is bounded by `L`; there are at most `J` reductions", RS l.847-851, made into one number).
`cap_run`: every run from an admissible start keeps the invariant, has at most
`(J(2D + 3 log 2) + 2 log(U/v₀) + log 2)/log 2` transitions with `D = log(2U/v_*)`, and raises the support
index by at most one per transition. `done_terminal`: a successful cap test has no successor.
-/

namespace LeanProofs.CapReduction

open LeanProofs.IterScalar

variable {P : CapPar} {v0 m0 : ℝ}

/-- `D = log(U/(v_*/2))`: the largest possible value of `log(U/v)` at a state satisfying the invariant. -/
noncomputable def CapPar.D (P : CapPar) : ℝ := Real.log P.U - Real.log (P.vstar / 2)

/-- The potential. -/
noncomputable def pot (P : CapPar) : CState → ℝ
  | .ord k v _ _ => ((P.J : ℝ) - k) * (2 * P.D + 3 * Real.log 2) + 2 * (Real.log P.U - Real.log v)
      + Real.log 2
  | .str k i _ v _ _ => ((P.J : ℝ) - (k + i)) * (2 * P.D + 3 * Real.log 2)
      + 2 * (Real.log P.U - Real.log v)
  | .done _ _ _ _ _ => 0

/-- The support index carried by a state (`0` after a successful test). -/
def idxOf : CState → ℕ
  | .ord _ _ _ idx => idx
  | .str _ _ _ _ _ idx => idx
  | .done _ _ _ _ _ => 0

theorem done_terminal {k : ℕ} {v m b : ℝ} {br : Branch} {s : CState} :
    ¬ CStep P (.done k v m b br) s := by
  intro h; cases h

theorem CStep.idx_le {s s' : CState} (h : CStep P s s') : idxOf s' ≤ idxOf s + 1 := by
  cases h <;> simp only [idxOf] <;> omega

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- What the invariant gives about `log v` at an ordinary state. -/
theorem OrdInv.logs (hC : CapCond P) {k : ℕ} {v m : ℝ} (h : OrdInv P v0 m0 k v m) :
    0 < v ∧ Real.log (P.vstar / 2) ≤ Real.log v ∧ Real.log v ≤ Real.log P.U ∧ (k : ℝ) + 1 ≤ P.J := by
  have hvge := h.v_ge hC
  have hvs := hC.vstar_pos
  have hvpos : 0 < v := by linarith
  have hvU : v ≤ P.U := by
    have := h.2.2.1.trans (cap_anti hC (Nat.zero_le k)); rwa [cap_zero_eq hC] at this
  refine ⟨hvpos, Real.log_le_log (by positivity) (by linarith), Real.log_le_log hvpos hvU, ?_⟩
  have := h.1
  exact_mod_cast this

theorem log_two_mul_le {v v' : ℝ} (hv : 0 < v) (h : 2 * v ≤ v') : Real.log v + Real.log 2 ≤ Real.log v' := by
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_mul (by norm_num) hv.ne', add_comm] at this

theorem D_nonneg (hC : CapCond P) : 0 ≤ P.D := by
  unfold CapPar.D
  have := Real.log_le_log (by have := hC.vstar_pos; positivity : (0 : ℝ) < P.vstar / 2)
    (by linarith [hC.vstar_le, hC.U_ge] : P.vstar / 2 ≤ P.U)
  linarith

/-- **Every transition lowers the potential by at least `log 2`.** -/
theorem CStep.pot_dec (hC : CapCond P) (hv0 : 0 < v0) (hm0 : 0 < m0) {s s' : CState}
    (hI : CInv P v0 m0 s) (h : CStep P s s') : pot P s' + Real.log 2 ≤ pot P s := by
  have hI' := h.inv hC hv0 hm0 hI
  have hD := D_nonneg hC
  have h2 := log2_pos
  have hW : 0 ≤ 2 * P.D + 3 * Real.log 2 := by linarith
  cases h with
  | A_succ k v m idx hA =>
    simp only [CInv] at hI
    obtain ⟨l1, l2, l3, l4⟩ := hI.logs hC
    simp only [pot]
    have : 0 ≤ ((P.J : ℝ) - k) * (2 * P.D + 3 * Real.log 2) := mul_nonneg (by linarith) hW
    linarith
  | A_fail k v m idx v' hA h1 h2' =>
    simp only [CInv] at hI hI'
    obtain ⟨l1, l2, l3, l4⟩ := hI.logs hC
    obtain ⟨l1', l2', l3', l4'⟩ := hI'.logs hC
    simp only [pot, CapPar.D] at *
    push_cast
    nlinarith
  | B_same k v m idx b v' m' hb hba hvb hs h1 h2' h3 h4 =>
    simp only [CInv] at hI hI'
    obtain ⟨l1, l2, l3, l4⟩ := hI.logs hC
    have hv2 : 2 * v ≤ v' := by
      have hb0 : 0 < b := by linarith [hC.B0_ge]
      have : 4 * b ≤ P.K * b := mul_le_mul_of_nonneg_right hC.K_ge hb0.le
      linarith [hC.C9_le]
    have := log_two_mul_le l1 hv2
    simp only [pot]
    linarith
  | C_succ k v m idx b hb hba hvb hs =>
    simp only [CInv] at hI
    obtain ⟨l1, l2, l3, l4⟩ := hI.logs hC
    simp only [pot]
    have : 0 ≤ ((P.J : ℝ) - k) * (2 * P.D + 3 * Real.log 2) := mul_nonneg (by linarith) hW
    linarith
  | C_fail k v m idx b v' m' idx' hb hba hvb hs h1 h2' h3 h4 h5 =>
    simp only [CInv] at hI hI'
    obtain ⟨l1, l2, l3, l4⟩ := hI.logs hC
    obtain ⟨l1', l2', l3', l4'⟩ := hI'.logs hC
    simp only [pot, CapPar.D] at *
    push_cast
    nlinarith
  | D_enter k v m idx b hb hba hvb hs =>
    simp only [pot]
    push_cast
    linarith
  | D_return k i b v m idx v' m' h1 h2' h3 h4 =>
    simp only [CInv] at hI hI'
    obtain ⟨hO, hki, hb, hba, hd, hs⟩ := hI
    obtain ⟨l1, l2, l3, l4⟩ := hO.logs hC
    have hv2 : 2 * v ≤ v' := by
      have hb0 : 0 < b := by linarith [hC.B0_ge]
      have : 2 * P.s0 * b ≤ P.ζ * b := mul_le_mul_of_nonneg_right hC.s0_le hb0.le
      linarith
    have := log_two_mul_le l1 hv2
    simp only [pot]
    push_cast
    linarith
  | D_succ k i b v m idx =>
    simp only [CInv] at hI
    obtain ⟨hO, hki, hb, hba, hd, hs⟩ := hI
    obtain ⟨l1, l2, l3, l4⟩ := hO.logs hC
    have hk : ((k : ℝ) + i) + 1 ≤ P.J := by exact_mod_cast hki
    simp only [pot]
    have : 1 * (2 * P.D + 3 * Real.log 2) ≤ ((P.J : ℝ) - (k + i)) * (2 * P.D + 3 * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hW
    linarith
  | D_next k i b v m idx h =>
    simp only [pot]
    push_cast
    linarith

theorem pot_nonneg (hC : CapCond P) {s : CState} (hI : CInv P v0 m0 s) : 0 ≤ pot P s := by
  have hD := D_nonneg hC
  have h2 := log2_pos
  have hW : 0 ≤ 2 * P.D + 3 * Real.log 2 := by linarith
  cases s with
  | ord k v m idx =>
    simp only [CInv] at hI
    obtain ⟨l1, l2, l3, l4⟩ := hI.logs hC
    simp only [pot]
    have : 0 ≤ ((P.J : ℝ) - k) * (2 * P.D + 3 * Real.log 2) := mul_nonneg (by linarith) hW
    linarith
  | str k i b v m idx =>
    simp only [CInv] at hI
    obtain ⟨hO, hki, hb, hba, hd, hs⟩ := hI
    obtain ⟨l1, l2, l3, l4⟩ := hO.logs hC
    have hk : ((k : ℝ) + i) + 1 ≤ P.J := by exact_mod_cast hki
    simp only [pot]
    have : 0 ≤ ((P.J : ℝ) - (k + i)) * (2 * P.D + 3 * Real.log 2) := mul_nonneg (by linarith) hW
    linarith
  | done k v m b br => simp [pot]

/-- **Invariants and termination of the cap reduction**: along every run from the initial ordinary state
`(k = 0, v₀, m₀)` with `v_* ≤ v₀ ≤ a₀`, the invariant holds, the number of transitions is bounded, and the
support index is at most the number of transitions. -/
theorem cap_run (hC : CapCond P) (hv0 : P.vstar ≤ v0) (hv0U : v0 ≤ P.cap 0) (hm0 : 0 < m0) {n : ℕ}
    {s : CState} (hrun : Run (CStep P) n (.ord 0 v0 m0 0) s) :
    CInv P v0 m0 s ∧
    (n : ℝ) * Real.log 2 ≤ P.J * (2 * P.D + 3 * Real.log 2) + 2 * (Real.log P.U - Real.log v0)
      + Real.log 2 ∧
    idxOf s ≤ n := by
  have hv0pos : 0 < v0 := lt_of_lt_of_le hC.vstar_pos hv0
  have hI0 : CInv P v0 m0 (.ord 0 v0 m0 0) := by
    simp only [CInv, OrdInv]
    refine ⟨by have := hC.J_pos; omega, by simp; exact hv0, hv0U, le_rfl, by simp, by simp⟩
  have g1 := Run.linear (I := CInv P v0 m0) (φ := pot P) (δ := Real.log 2)
    (fun s s' hI hR => ⟨hR.inv hC hv0pos hm0 hI, hR.pot_dec hC hv0pos hm0 hI⟩)
    (fun s hI => pot_nonneg hC hI) hrun hI0
  have g2 := Run.nat_le (I := CInv P v0 m0) (f := idxOf)
    (fun s s' hI hR => ⟨hR.inv hC hv0pos hm0 hI, hR.idx_le⟩) hrun hI0
  refine ⟨g1.1, ?_, by simpa [idxOf] using g2.2⟩
  have h1 := g1.2
  have h2 := pot_nonneg hC g1.1
  have e : pot P (CState.ord 0 v0 m0 0) = P.J * (2 * P.D + 3 * Real.log 2)
      + 2 * (Real.log P.U - Real.log v0) + Real.log 2 := by simp [pot]
  rw [e] at h1
  linarith

/-- Eq. (20) from the invariant `m v₀^τ ≤ F^J m₀ v^τ` with `v_* ≤ v₀` and `v ≤ U`. -/
theorem budget_of_inv (hC : CapCond P) (hv0 : P.vstar ≤ v0) (hm0 : 0 < m0) {v m : ℝ} (hv : 0 < v)
    (hvU : v ≤ P.U) (h : m * v0 ^ P.τ ≤ P.F ^ P.J * m0 * v ^ P.τ) :
    m ≤ P.F ^ P.J * m0 * (P.U / P.vstar) ^ P.τ := by
  have hvs := hC.vstar_pos
  have hτ := hC.τ_pos
  have hF : 0 ≤ P.F ^ P.J * m0 := by have := F_ge P; positivity
  have h1 : P.vstar ^ P.τ ≤ v0 ^ P.τ := Real.rpow_le_rpow hvs.le hv0 hτ.le
  have h2 : v ^ P.τ ≤ P.U ^ P.τ := Real.rpow_le_rpow hv.le hvU hτ.le
  have hvsτ : 0 < P.vstar ^ P.τ := Real.rpow_pos_of_pos hvs _
  have hmpos_or : m * P.vstar ^ P.τ ≤ P.F ^ P.J * m0 * P.U ^ P.τ := by
    by_cases hm : 0 ≤ m
    · calc m * P.vstar ^ P.τ ≤ m * v0 ^ P.τ := mul_le_mul_of_nonneg_left h1 hm
        _ ≤ P.F ^ P.J * m0 * v ^ P.τ := h
        _ ≤ P.F ^ P.J * m0 * P.U ^ P.τ := mul_le_mul_of_nonneg_left h2 hF
    · push_neg at hm
      have : m * P.vstar ^ P.τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm.le hvsτ.le
      have : 0 ≤ P.F ^ P.J * m0 * P.U ^ P.τ := mul_nonneg hF (Real.rpow_nonneg (by linarith [hC.U_ge]) _)
      linarith
  rw [Real.div_rpow (by linarith [hC.U_ge]) hvs.le, ← mul_div_assoc, le_div_iff₀ hvsτ]
  exact hmpos_or

/-- **Eq. (20)** at every state reached by the iteration: `m ≤ F^J m₀ (U/v_*)^τ`; with `m₀ = C₀U²` this is
`m ≪ L^{2+τ}`. Stated for the three kinds of states. -/
theorem budget_le (hC : CapCond P) (hv0 : P.vstar ≤ v0) (hm0 : 0 < m0) {s : CState}
    (hI : CInv P v0 m0 s) :
    match s with
    | .ord _ _ m _ => m ≤ P.F ^ P.J * m0 * (P.U / P.vstar) ^ P.τ
    | .str _ _ _ _ m _ => m ≤ P.F ^ P.J * m0 * (P.U / P.vstar) ^ P.τ
    | .done _ _ m _ _ => m ≤ P.F ^ P.J * m0 * (P.U / P.vstar) ^ P.τ := by
  have hv0pos : 0 < v0 := lt_of_lt_of_le hC.vstar_pos hv0
  have hvs := hC.vstar_pos
  cases s with
  | ord k v m idx =>
    simp only [CInv] at hI
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hI.toDone hC hv0pos hm0
    exact budget_of_inv hC hv0 hm0 (by linarith) (by rw [← cap_zero_eq hC]; exact d3) d5
  | str k i b v m idx =>
    simp only [CInv] at hI
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hI.1.toDone hC hv0pos hm0
    exact budget_of_inv hC hv0 hm0 (by linarith) (by rw [← cap_zero_eq hC]; exact d3) d5
  | done k v m b br =>
    simp only [CInv] at hI
    obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := hI
    exact budget_of_inv hC hv0 hm0 (by linarith) (by rw [← cap_zero_eq hC]; exact d3) d5

theorem cap_le_U (hC : CapCond P) (k : ℕ) : P.cap k ≤ P.U := by
  rw [← cap_zero_eq hC]; exact cap_anti hC (Nat.zero_le k)

theorem cap_pos (hC : CapCond P) (k : ℕ) : 0 < P.cap k :=
  lt_of_lt_of_le (by have := hC.vstar_pos; positivity) (cap_ge P k)

end LeanProofs.CapReduction
