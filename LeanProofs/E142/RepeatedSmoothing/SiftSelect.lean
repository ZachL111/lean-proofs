import LeanProofs.E142.RepeatedSmoothing.SiftShifts

/-!
# repeated-smoothing, proof of Lemma 3: the tilted law of the shifts and the selection (lines 289-313)

Nodes S3 and S4. The unnormalised masses `s_1(ζ) = ∑_{x∈V_*} W_1(x)`, `s_2(ζ) = ∑_{y∈V_+} W_2(y)` are
`|V_*| u_1`, `|V_+| u_2` in the paper's letters; the tilt is `s_1 s_2 / ∑_ζ s_1 s_2`. The three tilted
expectations are bounded by `1` after normalisation (`hsU1`, `hsU2`, `hsU3` in the proof) and
`select_three` picks the shift tuple.
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- S3 and S4 (lines 289-313): there is a shift tuple `ζ` with `u_1, u_2 > 0` at which the three tilted
quantities are at most four times their bounds:
`|S| M_p e^{-pa} ≤ 4 ∑_{x∈S} W_1(x)` (i.e. `1/u_1 ≤ 4e^{pa}/M_p`), the same for `W_2` on `T`, and
`∑_{x∈S, y∈T} W_1(x)W_2(y)/(u_1 u_2 |S||T| J(y-x)) ≤ 4 M_{p-1}/M_p`. Here `S = V_*`, `T = V_+`,
`W_1(x) = ∏ β f(x+ζ_i) e^{-a}`, `W_2(y) = ∏ β h(y+ζ_i) e^{-a_h}`. -/
theorem exists_good_shift {S T : Finset G} (hS : S.Nonempty) (hT : T.Nonempty) {β a aₕ : ℝ}
    {f h : G → ℝ} (hβ : 0 < β) (hf : IsSubdensity f) (hh : IsSubdensity h)
    (hfa : ∀ x, β * f x ≤ Real.exp a) (hha : ∀ x, β * h x ≤ Real.exp aₕ) {p : ℕ} (hp : 1 ≤ p)
    (hMp : 0 < siftMoment (corr (mu S) (mu T)) (siftJ β f h) p)
    (hMq : 0 < siftMoment (corr (mu S) (mu T)) (siftJ β f h) (p - 1)) :
    ∃ ζ : Fin p → G, 0 < ∑ x ∈ S, shiftWeight β a f ζ x ∧ 0 < ∑ y ∈ T, shiftWeight β aₕ h ζ y ∧
      (S.card : ℝ) * siftMoment (corr (mu S) (mu T)) (siftJ β f h) p * Real.exp (-a) ^ p ≤
        4 * ∑ x ∈ S, shiftWeight β a f ζ x ∧
      (T.card : ℝ) * siftMoment (corr (mu S) (mu T)) (siftJ β f h) p * Real.exp (-aₕ) ^ p ≤
        4 * ∑ y ∈ T, shiftWeight β aₕ h ζ y ∧
      ∑ x ∈ S, ∑ y ∈ T, shiftWeight β a f ζ x * shiftWeight β aₕ h ζ y /
          ((∑ x ∈ S, shiftWeight β a f ζ x) * (∑ y ∈ T, shiftWeight β aₕ h ζ y) * siftJ β f h (y - x))
        ≤ 4 * siftMoment (corr (mu S) (mu T)) (siftJ β f h) (p - 1) /
          siftMoment (corr (mu S) (mu T)) (siftJ β f h) p := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hNdef
  set J := siftJ β f h with hJdef
  set Mp := siftMoment (corr (mu S) (mu T)) J p with hMpdef
  set Mq := siftMoment (corr (mu S) (mu T)) J (p - 1) with hMqdef
  set E1 := Real.exp (-a) with hE1
  set E2 := Real.exp (-aₕ) with hE2
  set κ := N * β * E1 * E2 with hκ
  set W1 : (Fin p → G) → G → ℝ := fun ζ x => shiftWeight β a f ζ x with hW1def
  set W2 : (Fin p → G) → G → ℝ := fun ζ y => shiftWeight β aₕ h ζ y with hW2def
  set s1 : (Fin p → G) → ℝ := fun ζ => ∑ x ∈ S, W1 ζ x with hs1def
  set s2 : (Fin p → G) → ℝ := fun ζ => ∑ y ∈ T, W2 ζ y with hs2def
  have hN : 0 < N := card_pos_real
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hJ0 : ∀ z, 0 ≤ J z := siftJ_nonneg hβ.le hf.1 hh.1
  have hW1 : ∀ ζ x, 0 ≤ W1 ζ x := fun ζ x => shiftWeight_nonneg hβ.le hf.1 ζ x
  have hW2 : ∀ ζ y, 0 ≤ W2 ζ y := fun ζ y => shiftWeight_nonneg hβ.le hh.1 ζ y
  have hs1 : ∀ ζ, 0 ≤ s1 ζ := fun ζ => Finset.sum_nonneg fun x _ => hW1 ζ x
  have hs2 : ∀ ζ, 0 ≤ s2 ζ := fun ζ => Finset.sum_nonneg fun y _ => hW2 ζ y
  have hE1p : 0 < E1 := Real.exp_pos _
  have hE2p : 0 < E2 := Real.exp_pos _
  have hκpos : 0 < κ := by positivity
  have hpair : ∀ x y, ∑ ζ, W1 ζ x * W2 ζ y = (κ * J (y - x)) ^ p :=
    fun x y => sum_shiftWeight_mul β a aₕ f h p x y
  have hM : ∀ k, siftMoment (corr (mu S) (mu T)) J k =
      (∑ x ∈ S, ∑ y ∈ T, J (y - x) ^ k) / ((S.card : ℝ) * T.card) :=
    fun k => expect_corr_mu_mul S T _
  have hMsum : ∀ k, ∑ x ∈ S, ∑ y ∈ T, J (y - x) ^ k =
      (S.card : ℝ) * T.card * siftMoment (corr (mu S) (mu T)) J k := by
    intro k; rw [hM k]; field_simp
  -- the normalising constant `Z = 𝔼 u_1 u_2` (unnormalised)
  set Z := ∑ ζ, s1 ζ * s2 ζ with hZdef
  have hZ' : Z = ∑ x ∈ S, ∑ y ∈ T, ∑ ζ, W1 ζ x * W2 ζ y := by
    simp only [hZdef, hs1def, hs2def, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have hZ : Z = κ ^ p * ((S.card : ℝ) * T.card * Mp) := by
    rw [hZ', ← hMsum p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hpair, mul_pow]
  have hZpos : 0 < Z := by rw [hZ]; positivity
  -- the tilted law of the shifts
  set wt : (Fin p → G) → ℝ := fun ζ => s1 ζ * s2 ζ / Z with hwtdef
  have hwt0 : ∀ ζ, 0 ≤ wt ζ := fun ζ => div_nonneg (mul_nonneg (hs1 ζ) (hs2 ζ)) hZpos.le
  have hwt1 : ∑ ζ, wt ζ = 1 := by
    simp only [hwtdef]; rw [← Finset.sum_div, ← hZdef, div_self hZpos.ne']
  -- the three tests
  set U1 : (Fin p → G) → ℝ := fun ζ => (S.card : ℝ) * Mp * E1 ^ p / s1 ζ with hU1def
  set U2 : (Fin p → G) → ℝ := fun ζ => (T.card : ℝ) * Mp * E2 ^ p / s2 ζ with hU2def
  set R : (Fin p → G) → ℝ := fun ζ =>
    ∑ x ∈ S, ∑ y ∈ T, W1 ζ x * W2 ζ y / (s1 ζ * s2 ζ * J (y - x)) with hRdef
  set U3 : (Fin p → G) → ℝ := fun ζ => Mp / Mq * R ζ with hU3def
  have hR0 : ∀ ζ, 0 ≤ R ζ := fun ζ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (hW1 ζ x) (hW2 ζ y)) (mul_nonneg (mul_nonneg (hs1 ζ) (hs2 ζ)) (hJ0 _))
  have hU1n : ∀ ζ, 0 ≤ U1 ζ := fun ζ => div_nonneg (by positivity) (hs1 ζ)
  have hU2n : ∀ ζ, 0 ≤ U2 ζ := fun ζ => div_nonneg (by positivity) (hs2 ζ)
  have hU3n : ∀ ζ, 0 ≤ U3 ζ := fun ζ => mul_nonneg (by positivity) (hR0 ζ)
  -- `E_*[1/u_1] ≤ e^{pa}/M_p`
  have hsU1 : ∑ ζ, wt ζ * U1 ζ ≤ 1 := by
    calc ∑ ζ, wt ζ * U1 ζ ≤ ∑ ζ, (S.card : ℝ) * Mp * E1 ^ p / Z * s2 ζ := by
          refine Finset.sum_le_sum fun ζ _ => ?_
          by_cases h0 : s1 ζ = 0
          · simp only [hwtdef, hU1def, h0, zero_mul, zero_div, div_zero, mul_zero]
            exact mul_nonneg (by positivity) (hs2 ζ)
          · simp only [hwtdef, hU1def]
            exact le_of_eq (by field_simp)
      _ = (S.card : ℝ) * Mp * E1 ^ p / Z * ∑ y ∈ T, ∑ ζ, W2 ζ y := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (S.card : ℝ) * Mp * E1 ^ p / Z * ((T.card : ℝ) * (N * β * E2) ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ y ∈ T, ∑ ζ, W2 ζ y ≤ ∑ y ∈ T, (N * β * E2) ^ p :=
                Finset.sum_le_sum fun y _ => sum_shiftWeight_le hβ.le hh p y
            _ = (T.card : ℝ) * (N * β * E2) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          rw [hZ, hκ]
          have : Mp ≠ 0 := hMp.ne'
          field_simp
          ring
  -- `E_*[1/u_2] ≤ e^{pa_h}/M_p`
  have hsU2 : ∑ ζ, wt ζ * U2 ζ ≤ 1 := by
    calc ∑ ζ, wt ζ * U2 ζ ≤ ∑ ζ, (T.card : ℝ) * Mp * E2 ^ p / Z * s1 ζ := by
          refine Finset.sum_le_sum fun ζ _ => ?_
          by_cases h0 : s2 ζ = 0
          · simp only [hwtdef, hU2def, h0, mul_zero, zero_div, div_zero, zero_mul]
            exact mul_nonneg (by positivity) (hs1 ζ)
          · simp only [hwtdef, hU2def]
            exact le_of_eq (by field_simp)
      _ = (T.card : ℝ) * Mp * E2 ^ p / Z * ∑ x ∈ S, ∑ ζ, W1 ζ x := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (T.card : ℝ) * Mp * E2 ^ p / Z * ((S.card : ℝ) * (N * β * E1) ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ x ∈ S, ∑ ζ, W1 ζ x ≤ ∑ x ∈ S, (N * β * E1) ^ p :=
                Finset.sum_le_sum fun x _ => sum_shiftWeight_le hβ.le hf p x
            _ = (S.card : ℝ) * (N * β * E1) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          rw [hZ, hκ]
          have : Mp ≠ 0 := hMp.ne'
          field_simp
          ring
  -- `E_*[E_{x∼X,y∼Y} 1/J(y-x)] ≤ M_{p-1}/M_p`
  have hsU3 : ∑ ζ, wt ζ * U3 ζ ≤ 1 := by
    have step : ∀ ζ, wt ζ * U3 ζ ≤
        Mp / (Mq * Z) * ∑ x ∈ S, ∑ y ∈ T, W1 ζ x * W2 ζ y / J (y - x) := by
      intro ζ
      have hrhs : 0 ≤ Mp / (Mq * Z) * ∑ x ∈ S, ∑ y ∈ T, W1 ζ x * W2 ζ y / J (y - x) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          div_nonneg (mul_nonneg (hW1 ζ x) (hW2 ζ y)) (hJ0 _))
      by_cases h0 : s1 ζ * s2 ζ = 0
      · have : wt ζ = 0 := by simp only [hwtdef, h0, zero_div]
        rw [this, zero_mul]; exact hrhs
      · refine le_of_eq ?_
        have hRq : R ζ = (∑ x ∈ S, ∑ y ∈ T, W1 ζ x * W2 ζ y / J (y - x)) / (s1 ζ * s2 ζ) := by
          simp only [hRdef]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [div_div, mul_comm (J (y - x))]
        simp only [hwtdef, hU3def]
        rw [hRq]
        have : Mq ≠ 0 := hMq.ne'
        field_simp
        exact mul_div_cancel_left₀ _ h0
    have hterm : ∀ x y, (∑ ζ, W1 ζ x * W2 ζ y) / J (y - x) ≤ κ ^ p * J (y - x) ^ (p - 1) := by
      intro x y
      rw [hpair]
      rcases (hJ0 (y - x)).eq_or_lt with h0 | h0
      · rw [← h0, div_zero]; positivity
      · obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact le_of_eq (by rw [div_eq_iff h0.ne']; ring)
    calc ∑ ζ, wt ζ * U3 ζ ≤ ∑ ζ, Mp / (Mq * Z) * ∑ x ∈ S, ∑ y ∈ T, W1 ζ x * W2 ζ y / J (y - x) :=
          Finset.sum_le_sum fun ζ _ => step ζ
      _ = Mp / (Mq * Z) * ∑ x ∈ S, ∑ y ∈ T, (∑ ζ, W1 ζ x * W2 ζ y) / J (y - x) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_div]
      _ ≤ Mp / (Mq * Z) * ∑ x ∈ S, ∑ y ∈ T, κ ^ p * J (y - x) ^ (p - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
      _ = 1 := by
          rw [show ∑ x ∈ S, ∑ y ∈ T, κ ^ p * J (y - x) ^ (p - 1) =
              κ ^ p * ∑ x ∈ S, ∑ y ∈ T, J (y - x) ^ (p - 1) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]]
          rw [hMsum (p - 1), ← hMqdef, hZ]
          have : Mq ≠ 0 := hMq.ne'
          have : Mp ≠ 0 := hMp.ne'
          field_simp
  -- selection
  obtain ⟨ζ, hwζ, h1, h2, h3⟩ := select_three wt U1 U2 U3 hwt0 hwt1 hU1n hU2n hU3n hsU1 hsU2 hsU3
  have hprod : 0 < s1 ζ * s2 ζ := by
    have := hwζ; simp only [hwtdef] at this
    exact (div_pos_iff_of_pos_right hZpos).1 this
  have hs1p : 0 < s1 ζ := lt_of_le_of_ne (hs1 ζ) fun h => by rw [← h, zero_mul] at hprod; exact lt_irrefl _ hprod
  have hs2p : 0 < s2 ζ := lt_of_le_of_ne (hs2 ζ) fun h => by rw [← h, mul_zero] at hprod; exact lt_irrefl _ hprod
  refine ⟨ζ, hs1p, hs2p, ?_, ?_, ?_⟩
  · have := h1; simp only [hU1def] at this; rwa [div_le_iff₀ hs1p] at this
  · have := h2; simp only [hU2def] at this; rwa [div_le_iff₀ hs2p] at this
  · have := h3; simp only [hU3def] at this
    rw [le_div_iff₀ hMp]
    have h4 : Mp / Mq * R ζ * Mq ≤ 4 * Mq := mul_le_mul_of_nonneg_right this hMq.le
    have h5 : Mp / Mq * R ζ * Mq = R ζ * Mp := by field_simp
    rw [h5] at h4
    exact h4

end LeanProofs.E142.RepeatedSmoothing
