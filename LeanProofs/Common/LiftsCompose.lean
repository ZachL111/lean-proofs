import LeanProofs.Common.LiftsStep

/-!
# Composition of steps (periodic-lifts, Proposition 3): the deterministic part

`compose_det`: given step inequalities at degrees `1, 2, …, 2^{n-2}` (as `step_of_admissible` provides), a
terminal bound at degree `2^{n-1}` and dimensions `d_0, …, d_{n-2}` satisfying explicit size conditions, the
iteration `H_0 = N`, `H_{j+1} = d_j q_j²` (`q_j` the largest integer `≤ H_j^{1/d_j}` congruent to `1 mod M_j`)
gives `r_{k,1}(N) ≥ N 2^{-E}` with an explicit `E`. With `s_j = lg H_j` and `P_j = ∏_{i<j} 2/d_i` the invariant
is `L P_j - 2j ≤ s_j ≤ L P_j + ∑_{i<j} lg d_i` (the paper's "lg H_j = 2^j L/∏ d_i + O(log T)").
-/

namespace LeanProofs

open Finset

/-- The largest `q ≤ H^{1/d}` with `q ≡ 1 (mod M)` (`0` if there is none). -/
noncomputable def stepBase (M d H : ℕ) : ℕ :=
  Nat.findGreatest (fun q => q ≡ 1 [MOD M]) ⌊(H : ℝ) ^ (1 / (d : ℝ))⌋₊

theorem stepBase_spec {M d H : ℕ} (hM : 0 < M) (hy : 1 ≤ (H : ℝ) ^ (1 / (d : ℝ))) :
    stepBase M d H ≡ 1 [MOD M] ∧ 1 ≤ stepBase M d H ∧ (stepBase M d H : ℝ) ≤ (H : ℝ) ^ (1 / (d : ℝ)) ∧
      (H : ℝ) ^ (1 / (d : ℝ)) < stepBase M d H + M := by
  set y := (H : ℝ) ^ (1 / (d : ℝ))
  have hF : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have h1 : (1 : ℕ) ≡ 1 [MOD M] := Nat.ModEq.refl 1
  refine ⟨Nat.findGreatest_spec (P := fun q => q ≡ 1 [MOD M]) hF h1,
    Nat.le_findGreatest (P := fun q => q ≡ 1 [MOD M]) hF h1, ?_, ?_⟩
  · exact (Nat.cast_le.2 (Nat.findGreatest_le _)).trans (Nat.floor_le (by positivity))
  · by_contra hc
    push_neg at hc
    have hmod : stepBase M d H + M ≡ 1 [MOD M] := by
      have : stepBase M d H + M ≡ stepBase M d H [MOD M] := by simp [Nat.ModEq, Nat.add_mod_right]
      exact this.trans (Nat.findGreatest_spec (P := fun q => q ≡ 1 [MOD M]) hF h1)
    have hle : stepBase M d H + M ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; exact hc)
    have := Nat.le_findGreatest (P := fun q => q ≡ 1 [MOD M]) hle hmod
    change _ ≤ stepBase M d H at this
    omega

/-- The heights `H_0 = N`, `H_{j+1} = d_j q_j²`. -/
noncomputable def iterH (M d : ℕ → ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => N
  | j + 1 => d j * stepBase (M j) (d j) (iterH M d N j) ^ 2

/-- `P_j = ∏_{i<j} 2/d_i`. -/
noncomputable def Pd (d : ℕ → ℕ) (j : ℕ) : ℝ := ∏ i ∈ range j, (2 / (d i : ℝ))

theorem lg_rpow_one_div {H d : ℕ} (hH : 0 < H) :
    Real.logb 2 ((H : ℝ) ^ (1 / (d : ℝ))) = Real.logb 2 H / d := by
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by exact_mod_cast hH)]; ring

/-- The deterministic composition. -/
theorem compose_det {k n : ℕ} {ρ : ℕ → ℝ} {γ ε' : ℝ} {M : ℕ → ℕ} {Cs e : ℕ → ℝ} {d₀ : ℕ → ℕ} {H₀ : ℕ}
    (hρ : ∀ j, j < n - 1 → 0 < ρ j) (hM : ∀ j, 0 < M j) (hCs : ∀ j, 0 < Cs j) (hγε : 0 < γ + ε')
    (hstep : ∀ j, j < n - 1 → ∀ d H q : ℕ, d₀ j ≤ d → q ≡ 1 [MOD M j] →
      (q : ℝ) ≤ (H : ℝ) ^ (1 / (d : ℝ)) → (H : ℝ) ^ (1 / (d : ℝ)) < q + M j → d ^ 2 ≤ q →
      Cs j * ρ j ^ d * (d : ℝ) ^ (-e j) * ((rkD k (2 * 2 ^ j) (d * q ^ 2) : ℝ) / ((d * q ^ 2 : ℕ) : ℝ))
        ≤ (rkD k (2 ^ j) H : ℝ) / H)
    (hterm : ∀ H : ℕ, H₀ ≤ H → (H : ℝ) ^ (1 - γ - ε') ≤ (rkD k (2 ^ (n - 1)) H : ℝ))
    {N : ℕ} (hN : 1 ≤ N) (d : ℕ → ℕ)
    (G1 : ∀ j, j < n - 1 → d₀ j ≤ d j ∧ 2 ≤ d j)
    (G2 : ∀ j, j < n - 1 →
      (d j : ℝ) * Real.logb 2 ((d j : ℝ) ^ 2 + 2 * M j) ≤ Real.logb 2 N * Pd d j - 2 * j)
    (G3 : Real.logb 2 H₀ ≤ Real.logb 2 N * Pd d (n - 1) - 2 * (n - 1 : ℕ)) :
    (2 : ℝ) ^ (-(∑ i ∈ range (n - 1), (Real.logb 2 (1 / ρ i) * d i + |e i| * Real.logb 2 (d i) +
        |Real.logb 2 (Cs i)|) + (γ + ε') * (Real.logb 2 N * Pd d (n - 1) +
        ∑ i ∈ range (n - 1), Real.logb 2 (d i)))) * N ≤ (rkD k 1 N : ℝ) := by
  set L := Real.logb 2 N
  set H := iterH M d N
  set u : ℕ → ℝ := fun i => Real.logb 2 (1 / ρ i) * d i + |e i| * Real.logb 2 (d i) + |Real.logb 2 (Cs i)|
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- the invariant
  have inv : ∀ j, j ≤ n - 1 → 1 ≤ H j ∧ L * Pd d j - 2 * j ≤ Real.logb 2 (H j) ∧
      Real.logb 2 (H j) ≤ L * Pd d j + ∑ i ∈ range j, Real.logb 2 (d i) ∧
      (2 : ℝ) ^ (-(∑ i ∈ range j, u i)) * ((rkD k (2 ^ j) (H j) : ℝ) / H j) ≤ (rkD k 1 N : ℝ) / N := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [H, iterH, Pd, Finset.range_zero, Finset.prod_empty, Finset.sum_empty, mul_one,
        CharP.cast_eq_zero, mul_zero, sub_zero, add_zero, neg_zero, Real.rpow_zero, one_mul, pow_zero]
      exact ⟨hN, le_refl _, le_refl _, le_refl _⟩
    | succ j ih =>
      intro hj
      obtain ⟨hH1, hlo, hhi, hchain⟩ := ih (by omega)
      have hjn : j < n - 1 := by omega
      obtain ⟨hd₀, hd2⟩ := G1 j hjn
      have hd' : (0 : ℝ) < d j := by exact_mod_cast (show 0 < d j by omega)
      have hd2' : (2 : ℝ) ≤ d j := by exact_mod_cast hd2
      have hHpos : (0 : ℝ) < H j := by exact_mod_cast hH1
      set y := ((H j : ℕ) : ℝ) ^ (1 / (d j : ℝ))
      have hy0 : 0 < y := Real.rpow_pos_of_pos hHpos _
      have hlgy : Real.logb 2 y = Real.logb 2 (H j) / d j := lg_rpow_one_div hH1
      -- validity: `y ≥ d_j² + 2 M_j`
      have hval : (d j : ℝ) ^ 2 + 2 * M j ≤ y := by
        have h1 := (G2 j hjn).trans hlo
        have h2 : Real.logb 2 ((d j : ℝ) ^ 2 + 2 * M j) ≤ Real.logb 2 y := by
          rw [hlgy, le_div_iff₀ hd']; linarith
        have hpos : (0 : ℝ) < (d j : ℝ) ^ 2 + 2 * M j := by positivity
        exact (Real.logb_le_logb (by norm_num) hpos hy0).1 h2
      have hy1 : 1 ≤ y := by
        have : (1 : ℝ) ≤ (d j : ℝ) ^ 2 := by nlinarith
        have hM0 : (0 : ℝ) ≤ M j := Nat.cast_nonneg _
        linarith
      obtain ⟨hqM, hq1, hqy, hyq⟩ := stepBase_spec (hM j) hy1
      set q := stepBase (M j) (d j) (H j)
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
      have hqd : (d j : ℝ) ^ 2 + M j ≤ q := by linarith
      have hqd' : d j ^ 2 ≤ q := by
        have : ((d j ^ 2 : ℕ) : ℝ) ≤ q := by push_cast; have := (Nat.cast_nonneg (α := ℝ) (M j)); linarith
        exact_mod_cast this
      have hqhalf : y / 2 ≤ q := by
        have hM0 : (0 : ℝ) ≤ M j := Nat.cast_nonneg _
        have : (2 : ℝ) * M j ≤ y := by nlinarith
        linarith
      have hHs : H (j + 1) = d j * q ^ 2 := rfl
      have hH1' : 1 ≤ H (j + 1) := by rw [hHs]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
      have hlgH : Real.logb 2 (H (j + 1)) = Real.logb 2 (d j) + 2 * Real.logb 2 q := by
        rw [hHs]; push_cast
        rw [Real.logb_mul hd'.ne' (by positivity), Real.logb_pow]; ring
      have hlq_hi : Real.logb 2 q ≤ Real.logb 2 (H j) / d j := by
        rw [← hlgy]; exact Real.logb_le_logb_of_le (by norm_num) hq' hqy
      have hlq_lo : Real.logb 2 (H j) / d j - 1 ≤ Real.logb 2 q := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hqhalf
        rw [Real.logb_div hy0.ne' (by norm_num), Real.logb_self_eq_one (by norm_num), hlgy] at this
        linarith
      have hlgd : 0 ≤ Real.logb 2 (d j) := Real.logb_nonneg (by norm_num) (by linarith)
      have hPs : Pd d (j + 1) = Pd d j * (2 / d j) := by unfold Pd; rw [Finset.prod_range_succ]
      have hP0 : 0 ≤ Pd d j := Finset.prod_nonneg fun i _ => by positivity
      have hsum0 : 0 ≤ ∑ i ∈ range j, Real.logb 2 (d i) := by
        refine Finset.sum_nonneg fun i hi => Real.logb_nonneg (by norm_num) ?_
        have := (G1 i (by have := Finset.mem_range.1 hi; omega)).2
        exact_mod_cast (show 1 ≤ d i by omega)
      refine ⟨hH1', ?_, ?_, ?_⟩
      · -- lower bound
        rw [hlgH, hPs]
        have e1 : 2 * (Real.logb 2 (H j) / d j - 1) ≥ 2 * ((L * Pd d j - 2 * j) / d j) - 2 := by
          have : (L * Pd d j - 2 * j) / d j ≤ Real.logb 2 (H j) / d j :=
            div_le_div_of_nonneg_right hlo hd'.le
          linarith
        have e2 : 2 * ((L * Pd d j - 2 * j) / d j) - 2 ≥ L * (Pd d j * (2 / d j)) - 2 * j - 2 := by
          have : (4 * j : ℝ) / d j ≤ 2 * j := by
            rw [div_le_iff₀ hd']; have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; nlinarith
          have : 2 * ((L * Pd d j - 2 * j) / d j) = L * (Pd d j * (2 / d j)) - 4 * j / d j := by
            field_simp; ring
          linarith
        push_cast; linarith
      · -- upper bound
        rw [hlgH, hPs, Finset.sum_range_succ]
        have e1 : 2 * Real.logb 2 q ≤ 2 * ((L * Pd d j + ∑ i ∈ range j, Real.logb 2 (d i)) / d j) := by
          have : Real.logb 2 (H j) / d j ≤ (L * Pd d j + ∑ i ∈ range j, Real.logb 2 (d i)) / d j :=
            div_le_div_of_nonneg_right hhi hd'.le
          linarith
        have e2 : 2 * ((L * Pd d j + ∑ i ∈ range j, Real.logb 2 (d i)) / d j) ≤
            L * (Pd d j * (2 / d j)) + ∑ i ∈ range j, Real.logb 2 (d i) := by
          have : 2 * (∑ i ∈ range j, Real.logb 2 (d i)) / d j ≤ ∑ i ∈ range j, Real.logb 2 (d i) := by
            rw [div_le_iff₀ hd']; nlinarith
          have : 2 * ((L * Pd d j + ∑ i ∈ range j, Real.logb 2 (d i)) / d j) =
              L * (Pd d j * (2 / d j)) + 2 * (∑ i ∈ range j, Real.logb 2 (d i)) / d j := by
            field_simp
          linarith
        linarith
      · -- the chain
        have hs := hstep j hjn (d j) (H j) q hd₀ hqM hqy hyq hqd'
        rw [← pow_succ'] at hs
        have hX : (2 : ℝ) ^ (-u j) ≤ Cs j * ρ j ^ d j * (d j : ℝ) ^ (-e j) := by
          have hρ0 := hρ j hjn
          have e1 : (2 : ℝ) ^ (-|Real.logb 2 (Cs j)|) ≤ Cs j := by
            calc (2 : ℝ) ^ (-|Real.logb 2 (Cs j)|) ≤ 2 ^ (Real.logb 2 (Cs j)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [neg_abs_le (Real.logb 2 (Cs j))])
              _ = Cs j := Real.rpow_logb (by norm_num) (by norm_num) (hCs j)
          have e2 : (2 : ℝ) ^ (-(Real.logb 2 (1 / ρ j) * d j)) = ρ j ^ d j := by
            rw [one_div, Real.logb_inv, neg_mul, neg_neg, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hρ0, Real.rpow_natCast]
          have e3 : (2 : ℝ) ^ (-(|e j| * Real.logb 2 (d j))) ≤ (d j : ℝ) ^ (-e j) := by
            calc (2 : ℝ) ^ (-(|e j| * Real.logb 2 (d j))) ≤ 2 ^ (-(e j * Real.logb 2 (d j))) := by
                  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  have := mul_le_mul_of_nonneg_right (le_abs_self (e j)) hlgd
                  linarith
              _ = (d j : ℝ) ^ (-e j) := by
                  rw [show -(e j * Real.logb 2 (d j)) = Real.logb 2 (d j) * (-e j) by ring,
                    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd']
          have : (2 : ℝ) ^ (-u j) = 2 ^ (-|Real.logb 2 (Cs j)|) * 2 ^ (-(Real.logb 2 (1 / ρ j) * d j)) *
              2 ^ (-(|e j| * Real.logb 2 (d j))) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; simp only [u]; ring_nf
          rw [this, e2]
          have h0 : (0 : ℝ) ≤ 2 ^ (-|Real.logb 2 (Cs j)|) := by positivity
          have h0' : (0 : ℝ) ≤ ρ j ^ d j := by positivity
          have h0'' : (0 : ℝ) ≤ 2 ^ (-(|e j| * Real.logb 2 (d j))) := by positivity
          calc 2 ^ (-|Real.logb 2 (Cs j)|) * ρ j ^ d j * 2 ^ (-(|e j| * Real.logb 2 (d j)))
              ≤ Cs j * ρ j ^ d j * 2 ^ (-(|e j| * Real.logb 2 (d j))) := by gcongr
            _ ≤ Cs j * ρ j ^ d j * (d j : ℝ) ^ (-e j) := by
                apply mul_le_mul_of_nonneg_left e3; have := hCs j; positivity
        have hr0 : (0 : ℝ) ≤ (rkD k (2 ^ (j + 1)) (d j * q ^ 2) : ℝ) / ((d j * q ^ 2 : ℕ) : ℝ) := by
          positivity
        calc (2 : ℝ) ^ (-(∑ i ∈ range (j + 1), u i)) * ((rkD k (2 ^ (j + 1)) (H (j + 1)) : ℝ) / H (j + 1))
            = (2 : ℝ) ^ (-(∑ i ∈ range j, u i)) * ((2 : ℝ) ^ (-u j) *
                ((rkD k (2 ^ (j + 1)) (d j * q ^ 2) : ℝ) / ((d j * q ^ 2 : ℕ) : ℝ))) := by
              rw [Finset.sum_range_succ, neg_add, Real.rpow_add (by norm_num), hHs]; ring
          _ ≤ (2 : ℝ) ^ (-(∑ i ∈ range j, u i)) * ((rkD k (2 ^ j) (H j) : ℝ) / H j) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact (mul_le_mul_of_nonneg_right hX hr0).trans hs
          _ ≤ (rkD k 1 N : ℝ) / N := hchain
  -- the terminal step
  obtain ⟨hH1, hlo, hhi, hchain⟩ := inv (n - 1) le_rfl
  set Hn := H (n - 1)
  have hHn : (0 : ℝ) < Hn := by exact_mod_cast hH1
  have hHn0 : H₀ ≤ Hn := by
    rcases Nat.eq_zero_or_pos H₀ with h0 | h0
    · omega
    · have : Real.logb 2 H₀ ≤ Real.logb 2 Hn := G3.trans (by push_cast at hlo ⊢; linarith)
      have := (Real.logb_le_logb (by norm_num) (by exact_mod_cast h0) hHn).1 this
      exact_mod_cast this
  have ht := hterm Hn hHn0
  -- `H^{-γ-ε'} ≥ 2^{-(γ+ε')(L P + ∑ lg d)}`
  have hpow : (2 : ℝ) ^ (-((γ + ε') * (L * Pd d (n - 1) + ∑ i ∈ range (n - 1), Real.logb 2 (d i))))
      ≤ (rkD k (2 ^ (n - 1)) Hn : ℝ) / Hn := by
    rw [le_div_iff₀ hHn]
    refine le_trans ?_ ht
    have e1 : (Hn : ℝ) ^ (1 - γ - ε') = Hn * (2 : ℝ) ^ (-((γ + ε') * Real.logb 2 Hn)) := by
      rw [show (1 - γ - ε') = (1 : ℝ) + (-(γ + ε')) by ring, Real.rpow_add hHn, Real.rpow_one,
        show -((γ + ε') * Real.logb 2 Hn) = Real.logb 2 Hn * (-(γ + ε')) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hHn]
    rw [e1, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hHn.le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_le_mul_of_nonneg_left hhi hγε.le
    linarith
  have hfinal := (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 ^ (-(∑ i ∈ range (n - 1), u i)))).trans hchain
  rw [← Real.rpow_add (by norm_num), le_div_iff₀ hN'] at hfinal
  convert hfinal using 3 <;> first | rfl | ring

end LeanProofs
