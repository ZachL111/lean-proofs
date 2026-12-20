import LeanProofs.E142.FiveTerms.Outer
import LeanProofs.E142.FiveTerms.Inner
import LeanProofs.E142.FiveTerms.Combine
import LeanProofs.E142.FiveTerms.Params

/-!
# five-terms, Theorem 1

`theorem_1 : Theorem_1`, from Lemma 3 (`lemma_3`), Lemma 4 (`lemma_4`) and the combining step (`combine`),
with the parameters of the paper: `T = (8aL)^{1/3} = 2 (aL)^{1/3}`, `d = ⌈T/a⌉`, `q` the largest odd integer
at most `N^{1/d}`, `M = d q² + 1`. Constant: `c = c₃ c₄ / 20480` where `c₃, c₄` are the constants of
Lemmas 3 and 4 (here `1/500` and `3/80000`). Threshold: `N₀ = 2^{K³}` with `K = 400 + d₀ + M₀`.
-/

namespace LeanProofs.E142.FiveTerms

/-- The final real estimate of the proof of Theorem 1. -/
theorem final_arith {c₃ c₄ Ac Yc r M N T Lm Qd P23 Dd St E : ℝ} (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hM : 0 < M) (hN : 0 < N) (hT : 0 < T) (hLm : 0 ≤ Lm)
    (hA : c₃ * Qd * P23 * Dd ≤ Ac) (hY : c₄ * M * St * E ≤ Yc) (hcomb : Ac * Yc ≤ 2 * M * r)
    (hQd : N / 2 ≤ Qd) (hP23 : (2 : ℝ) ^ (-(T + 1)) ≤ P23) (hDS : 1 / (20 * T) ≤ Dd * St)
    (hE : (2 : ℝ) ^ (-(2 * T + 6)) ≤ E) (hTL : Lm / 2 ≤ 1 / T)
    (hDd : 0 ≤ Dd) (hSt : 0 ≤ St) :
    c₃ * c₄ / 20480 * N * Lm * (2 : ℝ) ^ (-(3 * T)) ≤ r := by
  have hpow : (2 : ℝ) ^ (-(T + 1)) * (2 : ℝ) ^ (-(2 * T + 6)) = (2 : ℝ) ^ (-(3 * T)) / 128 := by
    rw [← Real.rpow_add (by norm_num), show -(T + 1) + -(2 * T + 6) = -(3 * T) + (-7 : ℤ) by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_intCast]
    norm_num; ring
  have h2p : 0 < (2 : ℝ) ^ (-(3 * T)) := by positivity
  have hP0 : 0 < (2 : ℝ) ^ (-(T + 1)) := by positivity
  have hE0 : 0 < (2 : ℝ) ^ (-(2 * T + 6)) := by positivity
  have hQd0 : 0 < Qd := by linarith
  have hP230 : 0 < P23 := by linarith
  have hE' : 0 < E := by linarith
  -- the product of the lower bounds
  have hW : N / 2 * (2 : ℝ) ^ (-(T + 1)) * (1 / (20 * T)) * (2 : ℝ) ^ (-(2 * T + 6)) ≤
      Qd * P23 * (Dd * St) * E := by
    have h1 : N / 2 * (2 : ℝ) ^ (-(T + 1)) ≤ Qd * P23 := mul_le_mul hQd hP23 hP0.le hQd0.le
    have h2 : N / 2 * (2 : ℝ) ^ (-(T + 1)) * (1 / (20 * T)) ≤ Qd * P23 * (Dd * St) :=
      mul_le_mul h1 hDS (by positivity) (by positivity)
    exact mul_le_mul h2 hE hE0.le (by positivity)
  have hW' : N / 2 * (2 : ℝ) ^ (-(T + 1)) * (1 / (20 * T)) * (2 : ℝ) ^ (-(2 * T + 6)) =
      N * (2 : ℝ) ^ (-(3 * T)) * (1 / T) / 5120 := by
    rw [show N / 2 * (2 : ℝ) ^ (-(T + 1)) * (1 / (20 * T)) * (2 : ℝ) ^ (-(2 * T + 6)) =
      N / 2 * ((2 : ℝ) ^ (-(T + 1)) * (2 : ℝ) ^ (-(2 * T + 6))) * (1 / (20 * T)) by ring, hpow]
    field_simp; ring
  have hLT : N * (2 : ℝ) ^ (-(3 * T)) * (Lm / 2) / 5120 ≤ N * (2 : ℝ) ^ (-(3 * T)) * (1 / T) / 5120 := by
    gcongr
  have hAY : c₃ * c₄ * M * (Qd * P23 * (Dd * St) * E) ≤ Ac * Yc := by
    have hA0 : 0 ≤ c₃ * Qd * P23 * Dd := by positivity
    have hY0 : 0 ≤ c₄ * M * St * E := by positivity
    calc c₃ * c₄ * M * (Qd * P23 * (Dd * St) * E) = (c₃ * Qd * P23 * Dd) * (c₄ * M * St * E) := by ring
      _ ≤ Ac * Yc := mul_le_mul hA hY hY0 (le_trans hA0 hA)
  have key : c₃ * c₄ * M * (N * (2 : ℝ) ^ (-(3 * T)) * (Lm / 2) / 5120) ≤ 2 * M * r := by
    have : c₃ * c₄ * M * (N * (2 : ℝ) ^ (-(3 * T)) * (Lm / 2) / 5120) ≤
        c₃ * c₄ * M * (Qd * P23 * (Dd * St) * E) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  have e : c₃ * c₄ * M * (N * (2 : ℝ) ^ (-(3 * T)) * (Lm / 2) / 5120) =
      2 * M * (c₃ * c₄ / 20480 * N * Lm * (2 : ℝ) ^ (-(3 * T))) := by ring
  rw [e] at key
  exact le_of_mul_le_mul_left key (by positivity)

/-- **Theorem 1** (thm:main, page 1). -/
theorem theorem_1 : Theorem_1 := by
  obtain ⟨c₃, hc₃, d₀, hL3⟩ := lemma_3
  obtain ⟨c₄, hc₄, M₀, hL4⟩ := lemma_4
  set K : ℕ := 400 + d₀ + M₀ with hK
  refine ⟨c₃ * c₄ / 20480, by positivity, 2 ^ (K ^ 3), fun N hN => ?_⟩
  intro L a
  refine ⟨r_le_r_of_length_le N (by norm_num) (by norm_num), ?_⟩
  have ha1 : 1 / 2 < a := a_bounds.1
  have ha2 : a < 1 := a_bounds.2
  have ha0 : 0 < a := by linarith
  -- N and L
  have hNK : ((2 ^ (K ^ 3) : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNK
  have hLK : (K : ℝ) ^ 3 ≤ L := by
    show (K : ℝ) ^ 3 ≤ Real.logb 2 N
    rw [Real.le_logb_iff_rpow_le (by norm_num) hNpos]
    calc (2 : ℝ) ^ ((K : ℝ) ^ 3) = (2 : ℝ) ^ (((K ^ 3 : ℕ) : ℝ)) := by push_cast; ring_nf
      _ = ((2 ^ (K ^ 3) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
      _ ≤ N := hNK
  have hK400 : (400 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg d₀ : (0 : ℝ) ≤ d₀),
    (Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLK
  -- T
  set T : ℝ := 2 * (a * L) ^ (1 / 3 : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hT3 : T ^ 3 = 8 * a * L := by
    rw [hT, mul_pow, ← Real.rpow_natCast ((a * L) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by positivity)]
    norm_num; ring
  have hTK : (K : ℝ) ≤ T := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hT0
    rw [hT3]; nlinarith
  have hT400 : (400 : ℝ) ≤ T := le_trans hK400 hTK
  have hTpos : 0 < T := by linarith
  have hLT : L = T ^ 3 / (8 * a) := by rw [hT3]; field_simp
  -- d, x, q
  set d : ℕ := ⌈T / a⌉₊ with hd
  set x : ℝ := (2 : ℝ) ^ (L / d) with hx
  set q : ℕ := 2 * ((⌊x⌋₊ - 1) / 2) + 1 with hq
  obtain ⟨hd1, hd2, had, hqd, hodd, hqN1, hqN2, hB1, hB2⟩ := params ha1 ha2 hT400 hLT hd hx hq
  have hN2L : (2 : ℝ) ^ L = N := Real.rpow_logb (by norm_num) (by norm_num) hNpos
  rw [hN2L] at hqN1 hqN2
  have hdpos : (0 : ℝ) < d := by linarith
  have hd0 : 0 < d := by exact_mod_cast hdpos
  have hqpos : 0 < q := hodd.pos
  -- Lemma 3
  have hdd₀ : d₀ ≤ d := by
    have : (d₀ : ℝ) ≤ d := by
      have : (d₀ : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
      linarith
    exact_mod_cast this
  obtain ⟨A, hA_sub, hA_card, hA_inj, hA_aff⟩ := hL3 d hdd₀ hd0 q hodd hqd
  -- Lemma 4 with M = d q² + 1
  set M : ℕ := d * q ^ 2 + 1 with hM
  have hMM₀ : M₀ ≤ M := by
    have h1 : (M₀ : ℝ) ≤ d := by
      have : (M₀ : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg d₀ : (0 : ℝ) ≤ d₀)]
      linarith
    have h2 : M₀ ≤ d := by exact_mod_cast h1
    have h3 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
    have h4 : q ≤ M := by
      rw [hM]; nlinarith
    omega
  obtain ⟨Y, hY_sub, hY_q, hY_card⟩ := hL4 M hMM₀
  set B : ℝ := Real.logb 2 M with hB
  set t : ℕ := ⌈Real.sqrt B⌉₊ with ht
  -- sizes
  have hB0 : 0 ≤ B := le_trans (by positivity) hB1
  have hsB1 : T / 6 ≤ Real.sqrt B := by
    rw [Real.le_sqrt (by positivity) hB0]; nlinarith
  have ht1 : Real.sqrt B ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < Real.sqrt B + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have htT : (4 / 25) * T ≤ t := by nlinarith
  have htpos : (1 : ℝ) ≤ t := by
    have : (0 : ℝ) < t := by linarith
    have h' : 0 < t := by exact_mod_cast this
    exact_mod_cast h'
  have hqN : q ^ d ≤ N := by exact_mod_cast hqN1
  have hAN : A ⊆ Finset.range N := hA_sub.trans (Finset.range_subset_range.2 hqN)
  have hApos : (0 : ℝ) < c₃ * (q : ℝ) ^ d * (2 / 3 : ℝ) ^ d * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  have hYpos : (0 : ℝ) < c₄ * M * Real.sqrt t * (2 : ℝ) ^ (-2 * (t : ℝ) - 2 * B / t) := by positivity
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast lt_of_lt_of_le hApos hA_card
  have hYne : Y.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast lt_of_lt_of_le hYpos hY_card
  have hcomb := combine A Y hqpos hM hAN hA_inj hA_aff hY_sub hY_q hAne hYne
  push_cast at hcomb
  -- the four lower bounds
  have hP23 : (2 : ℝ) ^ (-(T + 1)) ≤ (2 / 3 : ℝ) ^ d := by
    rw [two_thirds_pow d]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hDS : 1 / (20 * T) ≤ (d : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt t := by
    rw [rpow_neg_three_halves hdpos]
    have hsd : Real.sqrt d ≤ 2 * Real.sqrt T := by
      calc Real.sqrt d ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt hd2
        _ = 2 * Real.sqrt T := by
          rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num) T, show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hst : 2 / 5 * Real.sqrt T ≤ Real.sqrt t := by
      calc 2 / 5 * Real.sqrt T = Real.sqrt (4 / 25 * T) := by
            rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 / 25 by norm_num) T, show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt htT
    have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
    have hsdpos : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (d : ℝ) * Real.sqrt d ≤ 4 * T * (2 * Real.sqrt T) :=
      mul_le_mul hd2 hsd hsdpos.le (by positivity)
    have h2 : 2 / 5 * Real.sqrt T * (20 * T) ≤ Real.sqrt t * (20 * T) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    calc 1 * ((d : ℝ) * Real.sqrt d) ≤ 4 * T * (2 * Real.sqrt T) := by rw [one_mul]; exact h1
      _ = 2 / 5 * Real.sqrt T * (20 * T) := by ring
      _ ≤ Real.sqrt t * (20 * T) := h2
  have hE : (2 : ℝ) ^ (-(2 * T + 6)) ≤ (2 : ℝ) ^ (-2 * (t : ℝ) - 2 * B / t) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 := two_t_add_le hB0 ht1 ht2 htpos
    have h2 : Real.sqrt B ≤ T / 2 + 1 := by
      rw [Real.sqrt_le_left (by positivity)]; exact hB2
    linarith
  have hTL : L ^ (-(1 / 3 : ℝ)) / 2 ≤ 1 / T := by
    have h1 : (a * L) ^ (1 / 3 : ℝ) = a ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) :=
      Real.mul_rpow ha0.le hL0.le
    have h2 : a ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one ha0.le ha2.le (by norm_num)
    have h3 : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hT' : T ≤ 2 * L ^ (1 / 3 : ℝ) := by
      rw [hT, h1]
      have := mul_le_mul_of_nonneg_right h2 h3.le
      linarith
    rw [Real.rpow_neg hL0.le]
    calc (L ^ (1 / 3 : ℝ))⁻¹ / 2 = 1 / (2 * L ^ (1 / 3 : ℝ)) := by field_simp
      _ ≤ 1 / T := one_div_le_one_div_of_le hTpos hT'
  have hgoal := final_arith hc₃ hc₄ (by positivity : (0 : ℝ) < M) hNpos hTpos
    (Real.rpow_nonneg hL0.le _) hA_card hY_card hcomb hqN2 hP23 hDS hE hTL
    (Real.rpow_nonneg hdpos.le _) (Real.sqrt_nonneg _)
  have e : -6 * (a * L) ^ (1 / 3 : ℝ) = -(3 * T) := by rw [hT]; ring
  rw [e]
  exact hgoal

end LeanProofs.E142.FiveTerms
