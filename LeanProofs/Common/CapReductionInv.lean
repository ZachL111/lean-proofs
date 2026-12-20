import LeanProofs.Common.CapReduction

/-!
# Repeated reduction of the cap: the invariants

`CInv` collects eq. (19) (`v_min ≤ v ≤ a_k`, in the sharper form `v ≥ v_* - k δ0`), eq. (20) in the form
`m v₀^τ ≤ F^k m₀ v^τ` (so `m/v^τ` grows by at most the factor `F` per cap reduction), `v ≥ φ^k v₀` (RP eq.
"ord-invariants"), `k < J`, and for the strings eq. (24). `CStep.inv`: every transition preserves it.
-/

namespace LeanProofs.CapReduction

variable {P : CapPar} {v0 m0 : ℝ}

/-- The invariant of an ordinary state at cap index `k`. -/
def OrdInv (P : CapPar) (v0 m0 : ℝ) (k : ℕ) (v m : ℝ) : Prop :=
  k < P.J ∧ P.vstar - k * P.δ0 ≤ v ∧ v ≤ P.cap k ∧ m0 ≤ m ∧
  m * v0 ^ P.τ ≤ P.F ^ k * m0 * v ^ P.τ ∧ P.φ ^ k * v0 ≤ v

/-- The invariant of all states. For `done k v m b br` it records what the rank bounds need. -/
def CInv (P : CapPar) (v0 m0 : ℝ) : CState → Prop
  | .ord k v m _ => OrdInv P v0 m0 k v m
  | .str k i b v m _ => OrdInv P v0 m0 k v m ∧ k + i < P.J ∧ P.B0 ≤ b ∧ b ≤ P.cap k ∧
      P.d i * b ≤ P.cap (k + i) ∧ v < P.s0 * b
  | .done k v m b br => k < P.J ∧ 3 * P.vstar / 4 ≤ v ∧ v ≤ P.cap 0 ∧ m0 ≤ m ∧
      m * v0 ^ P.τ ≤ P.F ^ P.J * m0 * v ^ P.τ ∧ P.φ ^ P.J * v0 ≤ v ∧
      (match br with
        | .A => v ≤ P.vA ∧ v ≤ P.cap k
        | .C => P.B0 ≤ b ∧ b ≤ P.cap k ∧ v ≤ 2 * b ∧ P.s0 * b ≤ v
        | .D => P.B0 ≤ b ∧ 9 / 10 * b ≤ P.cap k ∧ v ≤ b)

theorem OrdInv.v_ge (hC : CapCond P) {k : ℕ} {v m : ℝ} (h : OrdInv P v0 m0 k v m) :
    3 * P.vstar / 4 ≤ v := by
  obtain ⟨hk, hv, -⟩ := h
  have h1 : (k : ℝ) ≤ P.J := by exact_mod_cast hk.le
  have := mul_le_mul_of_nonneg_right h1 hC.δ0_nonneg
  linarith [hC.δ0_le]

theorem lt_J_of_cap (hC : CapCond P) {k : ℕ} {v : ℝ} (h1 : v ≤ P.cap k) (h2 : P.vstar / 4 < v) :
    k < P.J := by
  by_contra h; push_neg at h
  rw [cap_of_ge_J hC h] at h1; linarith

theorem m_update {m m' a Fk x x' c1 c2 f : ℝ} (h : m * a ≤ Fk * x) (h1 : m' ≤ c1 * m)
    (h2 : x ≤ c2 * x') (h3 : c1 * c2 ≤ f) (hc1 : 0 ≤ c1) (ha : 0 ≤ a) (hFk : 0 ≤ Fk) (hx' : 0 ≤ x') :
    m' * a ≤ f * Fk * x' := by
  calc m' * a ≤ c1 * m * a := mul_le_mul_of_nonneg_right h1 ha
    _ = c1 * (m * a) := by ring
    _ ≤ c1 * (Fk * x) := mul_le_mul_of_nonneg_left h hc1
    _ ≤ c1 * (Fk * (c2 * x')) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hFk) hc1
    _ = (c1 * c2) * (Fk * x') := by ring
    _ ≤ f * (Fk * x') := mul_le_mul_of_nonneg_right h3 (mul_nonneg hFk hx')
    _ = f * Fk * x' := by ring

theorem rpow_le_of_le_mul {v v' c τ : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (hv' : 0 ≤ v') (hτ : 0 ≤ τ)
    (h : v ≤ c * v') : v ^ τ ≤ c ^ τ * v' ^ τ := by
  rw [← Real.mul_rpow hc hv']; exact Real.rpow_le_rpow hv h hτ

theorem φ_bounds (hC : CapCond P) : 0 < P.φ ∧ P.φ ≤ 1 / 2 := by
  have h1 := hC.s0_pos; have h2 := hC.s0_le; have h3 := hC.ζ_le; have h4 := hC.ζ_pos
  have h5 : (2 : ℝ) ≤ 2 ^ P.J := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ P.J := pow_le_pow_right₀ (by norm_num) hC.J_pos
  unfold CapPar.φ
  constructor
  · positivity
  · nlinarith

theorem s0_le_aux (hC : CapCond P) : P.ζ ≤ 1 / 40 := by
  have h3 := hC.ζ_le; have h4 := hC.ζ_pos
  have h5 : (2 : ℝ) ≤ 2 ^ P.J := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ P.J := pow_le_pow_right₀ (by norm_num) hC.J_pos
  nlinarith

theorem OrdInv.toDone (hC : CapCond P) (hv0 : 0 < v0) (hm0 : 0 < m0) {k : ℕ} {v m : ℝ}
    (h : OrdInv P v0 m0 k v m) :
    k < P.J ∧ 3 * P.vstar / 4 ≤ v ∧ v ≤ P.cap 0 ∧ m0 ≤ m ∧
      m * v0 ^ P.τ ≤ P.F ^ P.J * m0 * v ^ P.τ ∧ P.φ ^ P.J * v0 ≤ v := by
  have hvge := h.v_ge hC
  obtain ⟨hk, hv, hcap, hm, hmv, hφ⟩ := h
  obtain ⟨hφ0, hφ1⟩ := φ_bounds hC
  have hF : 1 ≤ P.F := by linarith [F_ge P]
  have hvpos : 0 < v := by linarith [hC.vstar_pos]
  refine ⟨hk, hvge, hcap.trans (cap_anti hC (Nat.zero_le k)), hm, ?_, ?_⟩
  · have h1 : P.F ^ k ≤ P.F ^ P.J := pow_le_pow_right₀ hF hk.le
    have h2 : 0 ≤ m0 * v ^ P.τ := by positivity
    calc m * v0 ^ P.τ ≤ P.F ^ k * m0 * v ^ P.τ := hmv
      _ = P.F ^ k * (m0 * v ^ P.τ) := by ring
      _ ≤ P.F ^ P.J * (m0 * v ^ P.τ) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  · have h1 : P.φ ^ P.J ≤ P.φ ^ k := pow_le_pow_of_le_one hφ0.le (by linarith) hk.le
    have := mul_le_mul_of_nonneg_right h1 hv0.le
    linarith

/-- **Every transition preserves the invariant.** -/
theorem CStep.inv (hC : CapCond P) (hv0 : 0 < v0) (hm0 : 0 < m0) {s s' : CState}
    (hI : CInv P v0 m0 s) (h : CStep P s s') : CInv P v0 m0 s' := by
  obtain ⟨hφ0, hφ1⟩ := φ_bounds hC
  have hF2 := F_ge P
  have hF0 : 0 ≤ P.F := by linarith
  have hF1 : 1 ≤ P.F := by linarith
  have hτ := hC.τ_pos
  have hvs := hC.vstar_pos
  have hvs1 := hC.vstar_le
  have hs0 := hC.s0_pos
  have hζ := hC.ζ_pos
  have hB := hC.B0_ge
  have hδ1 : P.δ0 ≤ P.vstar / 4 := by
    have h1 : (1 : ℝ) ≤ P.J := by exact_mod_cast hC.J_pos
    have := mul_le_mul_of_nonneg_right h1 hC.δ0_nonneg
    linarith [hC.δ0_le]
  have h0τ : 0 ≤ v0 ^ P.τ := by positivity
  cases h with
  | A_succ k v m idx hA =>
    simp only [CInv] at hI ⊢
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hI.toDone hC hv0 hm0
    exact ⟨d1, d2, d3, d4, d5, d6, hA, hI.2.2.1⟩
  | A_fail k v m idx v' hA h1 h2 =>
    simp only [CInv] at hI ⊢
    have hvge := hI.v_ge hC
    obtain ⟨hk, hv, hcap, hm, hmv, hφ⟩ := hI
    have hvpos : 0 < v := by linarith
    have hv'pos : 0 < v' := by linarith
    have hFk : 0 ≤ P.F ^ k * m0 := by positivity
    refine ⟨lt_J_of_cap hC h2 (by linarith), by push_cast; linarith, h2, hm, ?_, ?_⟩
    · have hx : v ^ P.τ ≤ 2 * v' ^ P.τ := by
        have e1 := rpow_le_of_le_mul (τ := P.τ) hvpos.le (by norm_num : (0 : ℝ) ≤ 2) hv'pos.le hτ.le
          (by linarith)
        have e2 : (2 : ℝ) ^ P.τ ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hC.τ_le
          rwa [Real.rpow_one] at this
        have e3 : (2 : ℝ) ^ P.τ * v' ^ P.τ ≤ 2 * v' ^ P.τ :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
        linarith
      have := m_update (Fk := P.F ^ k * m0) (x := v ^ P.τ) (c1 := 1) (c2 := 2) (f := P.F) hmv
        (by linarith : m ≤ 1 * m) hx (by linarith) (by norm_num) h0τ (by positivity)
        (by positivity : (0 : ℝ) ≤ v' ^ P.τ)
      calc m * v0 ^ P.τ ≤ P.F * (P.F ^ k * m0) * v' ^ P.τ := this
        _ = P.F ^ (k + 1) * m0 * v' ^ P.τ := by ring
    · have e1 : P.φ * (P.φ ^ k * v0) ≤ P.φ * v := mul_le_mul_of_nonneg_left hφ hφ0.le
      have e2 : P.φ * v ≤ 1 / 2 * v := mul_le_mul_of_nonneg_right hφ1 hvpos.le
      have e3 : P.φ ^ (k + 1) * v0 = P.φ * (P.φ ^ k * v0) := by ring
      linarith
  | B_same k v m idx b v' m' hb hba hvb hs h1 h2 h3 h4 =>
    simp only [CInv] at hI ⊢
    have hvge := hI.v_ge hC
    obtain ⟨hk, hv, hcap, hm, hmv, hφ⟩ := hI
    have hvpos : 0 < v := by linarith
    have hK := hC.K_ge
    have hbpos : 0 < b := by linarith
    have hv2b : v ≤ 2 * b := by linarith [hC.C9_le]
    have hKv : P.K / 2 * v ≤ v' := by
      have : P.K / 2 * v ≤ P.K / 2 * (2 * b) := mul_le_mul_of_nonneg_left hv2b (by linarith)
      linarith
    have hvv' : v ≤ v' := by nlinarith
    have hv'pos : 0 < v' := by linarith
    have hK2 : 0 < P.K / 2 := by linarith
    have hKτ : 0 < (P.K / 2) ^ P.τ := Real.rpow_pos_of_pos hK2 _
    refine ⟨hk, by linarith, h2, hm.trans h3, ?_, by linarith⟩
    have hx : v ^ P.τ ≤ ((P.K / 2) ^ P.τ)⁻¹ * v' ^ P.τ := by
      have e1 : (P.K / 2) ^ P.τ * v ^ P.τ ≤ v' ^ P.τ := by
        rw [← Real.mul_rpow hK2.le hvpos.le]
        exact Real.rpow_le_rpow (by positivity) hKv hτ.le
      rw [inv_mul_eq_div, le_div_iff₀ hKτ]; linarith
    have hcc : P.Cs * ((P.K / 2) ^ P.τ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hKτ]; linarith [hC.Cs_le]
    have := m_update (Fk := P.F ^ k * m0) (x := v ^ P.τ) (c1 := P.Cs)
      (c2 := ((P.K / 2) ^ P.τ)⁻¹) (f := 1) hmv h4 hx hcc (by linarith [hC.Cs_ge]) h0τ
      (by positivity) (by positivity : (0 : ℝ) ≤ v' ^ P.τ)
    calc m' * v0 ^ P.τ ≤ 1 * (P.F ^ k * m0) * v' ^ P.τ := this
      _ = P.F ^ k * m0 * v' ^ P.τ := by ring
  | C_succ k v m idx b hb hba hvb hs =>
    simp only [CInv] at hI ⊢
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hI.toDone hC hv0 hm0
    exact ⟨d1, d2, d3, d4, d5, d6, hb, hba, by linarith [hC.C9_le], hs⟩
  | C_fail k v m idx b v' m' idx' hb hba hvb hs h1 h2 h3 h4 h5 =>
    simp only [CInv] at hI ⊢
    have hvge := hI.v_ge hC
    obtain ⟨hk, hv, hcap, hm, hmv, hφ⟩ := hI
    have hvpos : 0 < v := by linarith
    have hbpos : 0 < b := by linarith
    have hv2b : v ≤ 2 * b := by linarith [hC.C9_le]
    have hsb : P.s0 * P.B0 / 4 ≤ P.s0 * b / 4 := by
      have := mul_le_mul_of_nonneg_left hb hs0.le; linarith
    have hv'ge : P.vstar ≤ v' := by linarith [hC.B0_s0]
    have hv'pos : 0 < v' := by linarith
    have hδk : 0 ≤ ((k : ℝ) + 1) * P.δ0 := by have := hC.δ0_nonneg; positivity
    refine ⟨lt_J_of_cap hC h2 (by linarith), by push_cast; linarith, h2, hm.trans h3, ?_, ?_⟩
    · have hx : v ^ P.τ ≤ (8 / P.s0) ^ P.τ * v' ^ P.τ := by
        apply rpow_le_of_le_mul hvpos.le (by positivity) hv'pos.le hτ.le
        have e1 : 8 / P.s0 * (P.s0 * b / 4) ≤ 8 / P.s0 * v' :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have e2 : 8 / P.s0 * (P.s0 * b / 4) = 2 * b := by field_simp; ring
        linarith
      have := m_update (Fk := P.F ^ k * m0) (x := v ^ P.τ) (c1 := P.Cs) (c2 := (8 / P.s0) ^ P.τ)
        (f := P.F) hmv h4 hx (le_max_right _ _) (by linarith [hC.Cs_ge]) h0τ
        (by positivity) (by positivity : (0 : ℝ) ≤ v' ^ P.τ)
      calc m' * v0 ^ P.τ ≤ P.F * (P.F ^ k * m0) * v' ^ P.τ := this
        _ = P.F ^ (k + 1) * m0 * v' ^ P.τ := by ring
    · have e1 : P.φ * (P.φ ^ k * v0) ≤ P.φ * v := mul_le_mul_of_nonneg_left hφ hφ0.le
      have e2 : P.φ * v ≤ P.φ * (2 * b) := mul_le_mul_of_nonneg_left hv2b hφ0.le
      have e3 : P.φ ^ (k + 1) * v0 = P.φ * (P.φ ^ k * v0) := by ring
      have e4 : P.φ * (2 * b) = P.s0 * b / 4 := by unfold CapPar.φ; ring
      linarith
  | D_enter k v m idx b hb hba hvb hs =>
    simp only [CInv] at hI ⊢
    refine ⟨hI, by have := hI.1; omega, hb, hba, ?_, hs⟩
    simp only [CapPar.d, pow_zero, sub_self, mul_zero, sub_zero, one_mul, Nat.add_zero]
    exact hba
  | D_return k i b v m idx v' m' h1 h2 h3 h4 =>
    simp only [CInv] at hI ⊢
    obtain ⟨hO, hki, hb, hba, hd, hs⟩ := hI
    have hvge := hO.v_ge hC
    obtain ⟨hk, hv, hcap, hm, hmv, hφ⟩ := hO
    have hvpos : 0 < v := by linarith
    have hbpos : 0 < b := by linarith
    have hmpos : 0 < m := by linarith
    have hCζ1 : 1 ≤ P.Cζ := by
      by_contra hneg; push_neg at hneg
      have := mul_lt_mul_of_pos_right hneg hmpos
      linarith
    have hζb : P.ζ * P.B0 ≤ P.ζ * b := mul_le_mul_of_nonneg_left hb hζ.le
    have hv'ge : P.vstar ≤ v' := by linarith [hC.B0_ζ]
    have hv'pos : 0 < v' := by linarith
    have hδk : 0 ≤ ((k : ℝ) + i) * P.δ0 := by have := hC.δ0_nonneg; positivity
    have hsb : P.s0 * b ≤ P.ζ * b := by
      have := mul_le_mul_of_nonneg_right hC.s0_le hbpos.le
      nlinarith [mul_pos hs0 hbpos]
    have hr : 0 < P.ζ / P.s0 := by positivity
    have hrτ : 0 < (P.ζ / P.s0) ^ P.τ := Real.rpow_pos_of_pos hr _
    have hrv : P.ζ / P.s0 * v ≤ v' := by
      have e1 : P.ζ / P.s0 * v ≤ P.ζ / P.s0 * (P.s0 * b) := mul_le_mul_of_nonneg_left hs.le hr.le
      have e2 : P.ζ / P.s0 * (P.s0 * b) = P.ζ * b := by field_simp
      linarith
    refine ⟨hki, by push_cast; linarith, h2, hm.trans h3, ?_, ?_⟩
    · have hx : v ^ P.τ ≤ ((P.ζ / P.s0) ^ P.τ)⁻¹ * v' ^ P.τ := by
        have e1 : (P.ζ / P.s0) ^ P.τ * v ^ P.τ ≤ v' ^ P.τ := by
          rw [← Real.mul_rpow hr.le hvpos.le]
          exact Real.rpow_le_rpow (by positivity) hrv hτ.le
        rw [inv_mul_eq_div, le_div_iff₀ hrτ]; linarith
      have hcc : P.Cζ * ((P.ζ / P.s0) ^ P.τ)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hrτ]; linarith [hC.Cζ_le]
      have hup := m_update (Fk := P.F ^ k * m0) (x := v ^ P.τ) (c1 := P.Cζ)
        (c2 := ((P.ζ / P.s0) ^ P.τ)⁻¹) (f := 1) hmv h4 hx hcc (by linarith) h0τ
        (by positivity) (by positivity : (0 : ℝ) ≤ v' ^ P.τ)
      have hpow : P.F ^ k ≤ P.F ^ (k + i) := pow_le_pow_right₀ hF1 (Nat.le_add_right k i)
      have hnn : 0 ≤ m0 * v' ^ P.τ := by positivity
      have hmono := mul_le_mul_of_nonneg_right hpow hnn
      have hup' : m' * v0 ^ P.τ ≤ P.F ^ k * (m0 * v' ^ P.τ) := by
        calc m' * v0 ^ P.τ ≤ 1 * (P.F ^ k * m0) * v' ^ P.τ := hup
          _ = _ := by ring
      calc m' * v0 ^ P.τ ≤ P.F ^ k * (m0 * v' ^ P.τ) := hup'
        _ ≤ P.F ^ (k + i) * (m0 * v' ^ P.τ) := hmono
        _ = _ := by ring
    · have h1' : P.φ ^ (k + i) ≤ P.φ ^ k :=
        pow_le_pow_of_le_one hφ0.le (by linarith) (Nat.le_add_right k i)
      have := mul_le_mul_of_nonneg_right h1' hv0.le
      linarith
  | D_succ k i b v m idx =>
    simp only [CInv] at hI ⊢
    obtain ⟨hO, hki, hb, hba, hd, hs⟩ := hI
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hO.toDone hC hv0 hm0
    have hbpos : 0 < b := by linarith
    have hdi := d_ge hC (by omega : i ≤ P.J)
    have e1 : 9 / 10 * b ≤ P.d i * b := mul_le_mul_of_nonneg_right hdi hbpos.le
    have hs01 : P.s0 ≤ 1 := by
      have := φ_bounds hC; unfold CapPar.φ at this; linarith [this.2, hC.s0_le, hC.ζ_le, s0_le_aux hC]
    have e2 : P.s0 * b ≤ 1 * b := mul_le_mul_of_nonneg_right hs01 hbpos.le
    exact ⟨hki, d2, d3, d4, d5, d6, hb, by linarith, by linarith⟩
  | D_next k i b v m idx h =>
    simp only [CInv] at hI ⊢
    obtain ⟨hO, hki, hb, hba, hd, hs⟩ := hI
    have hbpos : 0 < b := by linarith
    have hdi := d_ge hC (by omega : i + 1 ≤ P.J)
    have e1 : 9 / 10 * b ≤ P.d (i + 1) * b := mul_le_mul_of_nonneg_right hdi hbpos.le
    have hlt : k + i + 1 < P.J := lt_J_of_cap hC h (by linarith)
    exact ⟨hO, by omega, hb, hba, by rw [← add_assoc]; exact h, hs⟩

end LeanProofs.CapReduction
