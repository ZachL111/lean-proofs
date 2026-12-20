import LeanProofs.Common.LiftsComposeAsymp

/-!
# Composition of steps (periodic-lifts, Proposition 3): assembly

`compose_main`: step inequalities at degrees `2^j`, `j ≤ n-2` (constants `C_j > 0`, `e_j`, thresholds `d₀ j`,
moduli `M_j`), densities `ρ_j ∈ (0,1)`, `γ > 0` and `r_{k,2^{n-1}}(H) ≥ H^{1-γ-o(1)}` give
`r_{k,1}(N) ≥ N 2^{-(C+ε) L^{1/n}}` for all large `N`, `C = n (2^{n-1} γ ∏_j lg(1/ρ_j))^{1/n}`.
-/

namespace LeanProofs

open Finset Filter

set_option maxHeartbeats 1000000 in
theorem compose_main {k n : ℕ} (hn : 2 ≤ n) {ρ : ℕ → ℝ} {γ : ℝ} {M : ℕ → ℕ} {Cs e : ℕ → ℝ} {d₀ : ℕ → ℕ}
    (hρ : ∀ j, j < n - 1 → 0 < ρ j ∧ ρ j < 1) (hM : ∀ j, 0 < M j) (hCs : ∀ j, 0 < Cs j) (hγ : 0 < γ)
    (hstep : ∀ j, j < n - 1 → ∀ d H q : ℕ, d₀ j ≤ d → q ≡ 1 [MOD M j] →
      (q : ℝ) ≤ (H : ℝ) ^ (1 / (d : ℝ)) → (H : ℝ) ^ (1 / (d : ℝ)) < q + M j → d ^ 2 ≤ q →
      Cs j * ρ j ^ d * (d : ℝ) ^ (-e j) * ((rkD k (2 * 2 ^ j) (d * q ^ 2) : ℝ) / ((d * q ^ 2 : ℕ) : ℝ))
        ≤ (rkD k (2 ^ j) H : ℝ) / H)
    (hterm : TerminalBound k (2 ^ (n - 1)) γ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(rankinCoeff n γ ρ + ε) * (Real.logb 2 N) ^ (1 / (n : ℝ))) ≤ (rkD k 1 N : ℝ) := by
  intro ε hε
  set m := n - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  set a : ℕ → ℝ := fun i => Real.logb 2 (1 / ρ i) with ha_def
  have ha : ∀ i, i < m → 0 < a i := by
    intro i hi
    obtain ⟨h0, h1⟩ := hρ i hi
    exact Real.logb_pos (by norm_num) (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨h0, h1⟩)
  set A := ∏ i ∈ range m, a i
  have hA : 0 < A := Finset.prod_pos fun i hi => ha i (Finset.mem_range.1 hi)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set κ := ((2 : ℝ) ^ (n - 1) * γ * A) ^ (1 / (n : ℝ))
  have hbase : (0 : ℝ) < (2 : ℝ) ^ (n - 1) * γ * A := by positivity
  have hκ : 0 < κ := Real.rpow_pos_of_pos hbase _
  have hκn : κ ^ n = (2 : ℝ) ^ (n - 1) * γ * A := by
    simp only [κ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le, one_div_mul_cancel hn0.ne', Real.rpow_one]
  have hC : rankinCoeff n γ ρ = n * κ := rfl
  set ε' := ε * γ / (2 * κ)
  have hε' : 0 < ε' := by positivity
  obtain ⟨H₀, hH₀⟩ := hterm ε' hε'
  set dT : ℝ → ℕ → ℕ := fun T i => ⌈T / a i⌉₊
  set R : ℝ → ℝ := fun T => ∑ i ∈ range m,
    (a i + |Real.logb 2 (Cs i)| + (|e i| + γ + ε') * Real.logb 2 (dT T i))
  -- basic eventual facts
  have hT0 : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ ∀ i, i < m → a i ≤ T := by
    filter_upwards [eventually_ge_atTop (1 + ∑ i ∈ range m, a i)] with T hT
    have hs : 0 ≤ ∑ i ∈ range m, a i := Finset.sum_nonneg fun i hi => (ha i (Finset.mem_range.1 hi)).le
    refine ⟨by linarith, fun i hi => ?_⟩
    have := Finset.single_le_sum (f := a) (fun j hj => (ha j (Finset.mem_range.1 hj)).le)
      (Finset.mem_range.2 hi)
    linarith
  -- facts on `d` for `T` large
  have hd_lo : ∀ T, ∀ i, T / a i ≤ dT T i := fun T i => Nat.le_ceil _
  have hd_hi : ∀ T, 1 ≤ T → ∀ i, i < m → a i ≤ T → (dT T i : ℝ) ≤ 2 * T / a i := by
    intro T hT i hi hai
    have hai0 := ha i hi
    have h1 : 1 ≤ T / a i := by rw [le_div_iff₀ hai0]; linarith
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ T / a i by positivity)
    have : 2 * T / a i = T / a i + T / a i := by ring
    linarith
  have hd_pos : ∀ T, 1 ≤ T → ∀ i, i < m → a i ≤ T → (1 : ℝ) ≤ dT T i := by
    intro T hT i hi hai
    have := hd_lo T i
    have : 1 ≤ T / a i := by rw [le_div_iff₀ (ha i hi)]; linarith
    linarith
  -- lower bound for `P_j`
  have hP_lo : ∀ T, 1 ≤ T → (∀ i, i < m → a i ≤ T) → ∀ j, j ≤ m →
      (∏ i ∈ range j, a i) / T ^ j ≤ Pd (dT T) j := by
    intro T hT hai j hj
    rw [show T ^ j = ∏ _i ∈ range j, T by simp, ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod (fun i hi => by have := ha i (by have := Finset.mem_range.1 hi; omega); positivity)
    intro i hi
    have hi' : i < m := by have := Finset.mem_range.1 hi; omega
    have h1 := hd_hi T hT i hi' (hai i hi')
    have h2 := hd_pos T hT i hi' (hai i hi')
    have hai0 := ha i hi'
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : 2 * T / a i * a i = 2 * T := by field_simp
    nlinarith
  -- G1
  have hG1 : ∀ᶠ T : ℝ in atTop, ∀ i ∈ range m, d₀ i ≤ dT T i ∧ 2 ≤ dT T i := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi' := Finset.mem_range.1 hi
    filter_upwards [eventually_ge_atTop (a i * (d₀ i + 2))] with T hT
    have h1 : (d₀ i + 2 : ℝ) ≤ dT T i := by
      refine le_trans ?_ (hd_lo T i)
      rw [le_div_iff₀ (ha i hi')]; linarith
    constructor
    · exact_mod_cast (show (d₀ i : ℝ) ≤ dT T i by linarith)
    · exact_mod_cast (show (2 : ℝ) ≤ dT T i by linarith)
  -- G2
  have hG2 : ∀ᶠ T : ℝ in atTop, ∀ j ∈ range m,
      (dT T j : ℝ) * Real.logb 2 ((dT T j : ℝ) ^ 2 + 2 * M j) ≤ (T / κ) ^ n * Pd (dT T) j - 2 * j := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have haj := ha j hj'
    set β := (∏ i ∈ range j, a i) / κ ^ n
    have hβ : 0 < β := by
      have : 0 < ∏ i ∈ range j, a i := Finset.prod_pos fun i hi => ha i (by have := Finset.mem_range.1 hi; omega)
      positivity
    have hMj : (1 : ℝ) ≤ 2 * M j := by
      have h := (show (1 : ℝ) ≤ M j by exact_mod_cast hM j); linarith
    filter_upwards [hT0, eventually_mul_logb_le (4 / (a j * β)) (4 / a j ^ 2) (2 * M j) (by positivity) hMj,
      eventually_ge_atTop (4 * n / β + 1)] with T hT hlog hT3
    obtain ⟨hT1, hai⟩ := hT
    have hdj := hd_hi T hT1 j hj' (hai j hj')
    have hdj1 := hd_pos T hT1 j hj' (hai j hj')
    -- lower bound of the right side
    have hPj := hP_lo T hT1 hai j hj'.le
    have hR1 : β * T ^ 2 ≤ (T / κ) ^ n * Pd (dT T) j := by
      have e1 : (T / κ) ^ n * ((∏ i ∈ range j, a i) / T ^ j) = β * T ^ (n - j) := by
        simp only [β]
        rw [div_pow, pow_sub₀ T (by linarith) (by omega)]
        field_simp
      have h2 : β * T ^ 2 ≤ β * T ^ (n - j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by omega)) hβ.le
      calc β * T ^ 2 ≤ β * T ^ (n - j) := h2
        _ = (T / κ) ^ n * ((∏ i ∈ range j, a i) / T ^ j) := e1.symm
        _ ≤ (T / κ) ^ n * Pd (dT T) j := mul_le_mul_of_nonneg_left hPj (by positivity)
    -- upper bound of the left side
    have hlgpos : 0 ≤ Real.logb 2 ((dT T j : ℝ) ^ 2 + 2 * M j) :=
      Real.logb_nonneg (by norm_num) (by nlinarith)
    have hL1 : (dT T j : ℝ) * Real.logb 2 ((dT T j : ℝ) ^ 2 + 2 * M j) ≤
        (2 * T / a j) * Real.logb 2 (4 / a j ^ 2 * T ^ 2 + 2 * M j) := by
      have hsq : (dT T j : ℝ) ^ 2 ≤ 4 / a j ^ 2 * T ^ 2 := by
        have : (2 * T / a j) ^ 2 = 4 / a j ^ 2 * T ^ 2 := by ring
        rw [← this]; exact pow_le_pow_left₀ (by linarith) hdj 2
      have hlg : Real.logb 2 ((dT T j : ℝ) ^ 2 + 2 * M j) ≤ Real.logb 2 (4 / a j ^ 2 * T ^ 2 + 2 * M j) :=
        Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by linarith)
      exact mul_le_mul hdj hlg hlgpos (by positivity)
    have hL2 : (2 * T / a j) * Real.logb 2 (4 / a j ^ 2 * T ^ 2 + 2 * M j) ≤ β * T ^ 2 / 2 := by
      have : Real.logb 2 (4 / a j ^ 2 * T ^ 2 + 2 * M j) ≤ a j * β * T / 4 := by
        have h := hlog
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
        linarith
      calc (2 * T / a j) * Real.logb 2 (4 / a j ^ 2 * T ^ 2 + 2 * M j) ≤ (2 * T / a j) * (a j * β * T / 4) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = β * T ^ 2 / 2 := by field_simp; ring
    have hL3 : 2 * (j : ℝ) ≤ β * T ^ 2 / 2 := by
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
      have h1 : 4 * n / β ≤ T := by linarith
      have h2 : T ≤ T ^ 2 := by nlinarith
      rw [div_le_iff₀ hβ] at h1
      nlinarith
    linarith
  -- G3
  have hG3 : ∀ᶠ T : ℝ in atTop, Real.logb 2 H₀ ≤ (T / κ) ^ n * Pd (dT T) m - 2 * (m : ℕ) := by
    set β := A / κ ^ n
    have hβ : 0 < β := by positivity
    filter_upwards [hT0, eventually_ge_atTop ((|Real.logb 2 H₀| + 2 * n) / β)] with T hT hT2
    obtain ⟨hT1, hai⟩ := hT
    have hPm := hP_lo T hT1 hai m le_rfl
    have hR1 : β * T ≤ (T / κ) ^ n * Pd (dT T) m := by
      have e1 : (T / κ) ^ n * (A / T ^ m) = β * T := by
        simp only [β]
        rw [div_pow, hnm, pow_succ]
        field_simp
      calc β * T = (T / κ) ^ n * (A / T ^ m) := e1.symm
        _ ≤ (T / κ) ^ n * Pd (dT T) m := mul_le_mul_of_nonneg_left hPm (by positivity)
    rw [div_le_iff₀ hβ] at hT2
    have : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    have := le_abs_self (Real.logb 2 H₀)
    push_cast
    nlinarith
  -- G4
  have hG4 : ∀ᶠ T : ℝ in atTop, R T ≤ ε / 2 * (T / κ) := by
    set K₀ := ∑ i ∈ range m, (a i + |Real.logb 2 (Cs i)|)
    have hlogs : ∀ᶠ T : ℝ in atTop, ∀ i ∈ range m,
        (|e i| + γ + ε') * Real.logb 2 (dT T i) ≤ ε * T / (4 * κ * m) := by
      rw [Filter.eventually_all_finset]
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      filter_upwards [hT0, eventually_mul_logb_le (4 * κ * m * (|e i| + γ + ε') / ε) (2 / a i) 1
        (by have := ha i hi'; positivity) le_rfl] with T hT hlog
      obtain ⟨hT1, hai⟩ := hT
      have hd1 := hd_hi T hT1 i hi' (hai i hi')
      have hd2 := hd_pos T hT1 i hi' (hai i hi')
      have hlg : Real.logb 2 (dT T i) ≤ Real.logb 2 (2 / a i * T ^ 2 + 1) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
        have : 2 * T / a i ≤ 2 / a i * T ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (ha i hi')]; nlinarith
        linarith
      have hw : 0 ≤ |e i| + γ + ε' := by positivity
      have hlg0 : 0 ≤ Real.logb 2 (2 / a i * T ^ 2 + 1) :=
        Real.logb_nonneg (by norm_num) (by have := ha i hi'; nlinarith [sq_nonneg T, div_pos two_pos this])
      calc (|e i| + γ + ε') * Real.logb 2 (dT T i) ≤ (|e i| + γ + ε') * Real.logb 2 (2 / a i * T ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hlg hw
        _ ≤ ε * T / (4 * κ * m) := by
            rw [le_div_iff₀ (by positivity)]
            have h := hlog
            rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h
            linarith
    filter_upwards [hlogs, eventually_ge_atTop (4 * κ * |K₀| / ε)] with T hT hT2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hsplit : R T = K₀ + ∑ i ∈ range m, (|e i| + γ + ε') * Real.logb 2 (dT T i) := by
      simp only [R, K₀, ← Finset.sum_add_distrib]
    have hsum : ∑ i ∈ range m, (|e i| + γ + ε') * Real.logb 2 (dT T i) ≤ ε * T / (4 * κ) := by
      calc ∑ i ∈ range m, (|e i| + γ + ε') * Real.logb 2 (dT T i) ≤ ∑ _i ∈ range m, ε * T / (4 * κ * m) :=
            Finset.sum_le_sum hT
        _ = ε * T / (4 * κ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    have hK : K₀ ≤ ε * T / (4 * κ) := by
      rw [div_le_iff₀ hε] at hT2
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right (le_abs_self K₀) (by positivity : (0 : ℝ) ≤ 4 * κ)
      linarith
    have : ε / 2 * (T / κ) = ε * T / (4 * κ) + ε * T / (4 * κ) := by ring
    rw [hsplit, this]; exact add_le_add hK hsum
  -- all together, transferred to `N`
  have hall := (hT0.and (hG1.and (hG2.and (hG3.and hG4))))
  have hN := (tendsto_T κ hκ n (by omega)).eventually hall
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hN.and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨⟨hT1, hai⟩, hg1, hg2, hg3, hg4⟩, hN1⟩ := hN₀ N hN
  set L := Real.logb 2 N
  set T := κ * L ^ (1 / (n : ℝ))
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN1)
  have hTL : (T / κ) ^ n = L := by
    simp only [T]
    rw [mul_div_cancel_left₀ _ hκ.ne', ← Real.rpow_natCast, ← Real.rpow_mul hL0, one_div_mul_cancel hn0.ne',
      Real.rpow_one]
  have hTκ : T / κ = L ^ (1 / (n : ℝ)) := by simp only [T]; field_simp
  rw [hTL] at hg2 hg3
  have hdet := compose_det (ε' := ε') (H₀ := H₀) (fun j hj => (hρ j hj).1) hM hCs (by positivity) hstep
    hH₀ hN1 (dT T) (fun j hj => hg1 j (Finset.mem_range.2 hj)) (fun j hj => hg2 j (Finset.mem_range.2 hj)) hg3
  refine le_trans ?_ hdet
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  -- the exponent
  have hu : ∑ i ∈ range m, (a i * dT T i + |e i| * Real.logb 2 (dT T i) + |Real.logb 2 (Cs i)|) ≤
      m * T + ∑ i ∈ range m, (a i + |Real.logb 2 (Cs i)| + |e i| * Real.logb 2 (dT T i)) := by
    have : ∀ i ∈ range m, a i * dT T i + |e i| * Real.logb 2 (dT T i) + |Real.logb 2 (Cs i)| ≤
        T + (a i + |Real.logb 2 (Cs i)| + |e i| * Real.logb 2 (dT T i)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ T / a i by have := ha i hi'; positivity)
      have h2 : a i * dT T i ≤ T + a i := by
        have : a i * (dT T i : ℝ) ≤ a i * (T / a i + 1) := mul_le_mul_of_nonneg_left h1.le (ha i hi').le
        rw [mul_add, mul_div_cancel₀ _ (ha i hi').ne', mul_one] at this
        exact this
      linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hPm : L * Pd (dT T) m ≤ T / γ := by
    have hP : Pd (dT T) m ≤ (2 : ℝ) ^ m * A / T ^ m := by
      have : (2 : ℝ) ^ m * A / T ^ m = ∏ i ∈ range m, (2 * a i / T) := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_range]
      rw [this]
      apply Finset.prod_le_prod (fun i hi => by positivity)
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have h1 := hd_lo T i
      have hai0 := ha i hi'
      have hT0' : 0 < T := by linarith
      rw [div_le_div_iff₀ (by have := hd_pos T hT1 i hi' (hai i hi'); linarith) hT0']
      rw [div_le_iff₀ hai0] at h1
      nlinarith
    calc L * Pd (dT T) m ≤ L * ((2 : ℝ) ^ m * A / T ^ m) := mul_le_mul_of_nonneg_left hP hL0
      _ = T / γ := by
        rw [← hTL, div_pow, hκn, hnm, pow_succ]
        have hT0' : 0 < T := by linarith
        simp only [Nat.add_sub_cancel]
        field_simp
  have hlgd0 : 0 ≤ ∑ i ∈ range m, Real.logb 2 (dT T i) := Finset.sum_nonneg fun i hi =>
    Real.logb_nonneg (by norm_num) (hd_pos T hT1 i (Finset.mem_range.1 hi) (hai i (Finset.mem_range.1 hi)))
  have hRsplit : R T = ∑ i ∈ range m, (a i + |Real.logb 2 (Cs i)| + |e i| * Real.logb 2 (dT T i)) +
      (γ + ε') * ∑ i ∈ range m, Real.logb 2 (dT T i) := by
    simp only [R, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hγε : (γ + ε') * (L * Pd (dT T) m) ≤ T + ε' * T / γ := by
    calc (γ + ε') * (L * Pd (dT T) m) ≤ (γ + ε') * (T / γ) := mul_le_mul_of_nonneg_left hPm (by positivity)
      _ = T + ε' * T / γ := by field_simp
  have hε'T : ε' * T / γ = ε / 2 * (T / κ) := by simp only [ε']; field_simp
  have hmT : (m : ℝ) * T + T = n * T := by rw [hnm]; push_cast; ring
  rw [hC, ← hTκ]
  -- assemble: E ≤ n T + ε T/κ
  have hE : ∑ i ∈ range m, (Real.logb 2 (1 / ρ i) * dT T i + |e i| * Real.logb 2 (dT T i) +
      |Real.logb 2 (Cs i)|) + (γ + ε') * (L * Pd (dT T) m + ∑ i ∈ range m, Real.logb 2 (dT T i)) ≤
      (n * κ + ε) * (T / κ) := by
    have e1 : (n * κ + ε) * (T / κ) = n * T + ε / 2 * (T / κ) + ε / 2 * (T / κ) := by field_simp; ring
    rw [e1, mul_add]
    have hu' := hu
    simp only [a] at hu'
    linarith
  linarith

end LeanProofs
