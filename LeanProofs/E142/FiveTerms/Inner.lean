import LeanProofs.E142.FiveTerms.InnerBall
import LeanProofs.E142.FiveTerms.InnerShell
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Order.Ring.Pow

/-!
# five-terms, Lemma 4 (the inner set)

Assembly of `Lemma_4` on the grid `(ZMod P)^t`, `P` a prime above `100 M + 6t + 8`:
- `α = a/P` avoiding the ball of radius `ρ = R P`, `R = √t M^{-1/t}/100` (the paper's `R`) for all multiples
  `0 < |h| ≤ 2M` (`exists_avoid`);
- the shell `S` in the box `{0, …, Q-1}^t`, `Q = ⌊P/4⌋`, of width `δ = ρ²/2` (`exists_shell`);
- a translate `θ` with `|Y| P^t ≥ M |S|` (`exists_translate`, the averaging over `θ`);
- the deterministic part `det_const`.
Constants: `c = 3/80000`, `M₀ = 2`.
-/

namespace LeanProofs.E142.FiveTerms

open Finset

/-- Averaging over translates: some `θ` has `#{m < M : m a + θ ∈ S} · P^t ≥ M |S|`. -/
theorem exists_translate {P t : ℕ} [NeZero P] (a : Fin t → ZMod P) (S : Finset (Fin t → ZMod P))
    (M : ℕ) : ∃ θ : Fin t → ZMod P, M * S.card ≤
      P ^ t * ((Finset.range M).filter (fun m : ℕ => (fun j => (m : ZMod P) * a j + θ j) ∈ S)).card := by
  set Yc : (Fin t → ZMod P) → ℕ :=
    fun θ => ((Finset.range M).filter (fun m : ℕ => (fun j => (m : ZMod P) * a j + θ j) ∈ S)).card
  have inner : ∀ m : ℕ, ∑ θ : Fin t → ZMod P,
      (if (fun j => (m : ZMod P) * a j + θ j) ∈ S then 1 else 0) = S.card := by
    intro m
    rw [Fintype.sum_equiv (Equiv.addLeft (fun j => (m : ZMod P) * a j))
      (fun θ => if (fun j => (m : ZMod P) * a j + θ j) ∈ S then 1 else 0)
      (fun z => if z ∈ S then 1 else 0) (fun θ => rfl)]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have tot : ∑ θ : Fin t → ZMod P, Yc θ = M * S.card := by
    simp only [Yc, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [inner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  by_contra hne
  push Not at hne
  have hlt : ∑ θ : Fin t → ZMod P, P ^ t * Yc θ < ∑ θ : Fin t → ZMod P, M * S.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun θ _ => hne θ)
  rw [← Finset.mul_sum, tot, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-- Parameters of Lemma 4: for `M ≥ 2`, `B = lg M ≥ 1`, `t = ⌈√B⌉ ≥ 1`, `t² ≤ 4B`. -/
theorem params_facts (M : ℕ) (hM : 2 ≤ M) :
    1 ≤ Real.logb 2 M ∧ 0 < ⌈Real.sqrt (Real.logb 2 M)⌉₊ ∧
      ((⌈Real.sqrt (Real.logb 2 M)⌉₊ : ℕ) : ℝ) ^ 2 ≤ 4 * Real.logb 2 M := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hB : 1 ≤ Real.logb 2 M := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hM'
  have hs1 : 1 ≤ Real.sqrt (Real.logb 2 M) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hB
  have ht : 0 < ⌈Real.sqrt (Real.logb 2 M)⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨hB, ht, ?_⟩
  have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.logb 2 M))
  have h2 : ((⌈Real.sqrt (Real.logb 2 M)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.sqrt (Real.logb 2 M) := by linarith
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ Real.logb 2 M by linarith)
  have h0 : (0 : ℝ) ≤ ((⌈Real.sqrt (Real.logb 2 M)⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith


/-- The real arithmetic of the final size estimate of Lemma 4. -/
theorem lemma4_arith {n : ℕ} {M Q P g S Y : ℝ} (hM : 0 < M) (hn : 1 ≤ (n : ℝ)) (hg : 0 < g)
    (hQ : 0 < Q) (hPQ : 4 * Q ≤ P) (hQn : (P / 4) ^ n ≤ 2 * Q ^ n) (hS0 : 0 ≤ S)
    (hYS : M * S ≤ P ^ n * Y)
    (hSb : 3 * Q ^ n * ((Real.sqrt n * P / (100 * g)) ^ 2 / 2) ≤ 32 * Real.sqrt n * Q ^ 2 * S) :
    3 / 80000 * M * Real.sqrt n * ((1 / 4 : ℝ) ^ n / g ^ 2) ≤ Y := by
  have hP : 0 < P := by linarith
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hρ2 : (Real.sqrt n * P / (100 * g)) ^ 2 / 2 = n * P ^ 2 / (20000 * g ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; field_simp; ring
  rw [hρ2] at hSb
  have hD : 0 < 32 * Real.sqrt n * Q ^ 2 * P ^ n := by positivity
  have key : 3 * M * Q ^ n * (n * P ^ 2 / (20000 * g ^ 2)) ≤ 32 * Real.sqrt n * Q ^ 2 * P ^ n * Y := by
    have h1 := mul_le_mul_of_nonneg_left hSb hM.le
    have h2 := mul_le_mul_of_nonneg_left hYS (show 0 ≤ 32 * Real.sqrt n * Q ^ 2 by positivity)
    nlinarith
  have hX : (1 / 4 : ℝ) ^ n * P ^ n = (P / 4) ^ n := by rw [← mul_pow]; ring_nf
  have hQ2 : Q ^ 2 ≤ P ^ 2 / 16 := by nlinarith
  rw [← mul_le_mul_iff_of_pos_left hD]
  calc 32 * Real.sqrt n * Q ^ 2 * P ^ n * (3 / 80000 * M * Real.sqrt n * ((1 / 4 : ℝ) ^ n / g ^ 2))
      = 96 / 80000 * M * (Real.sqrt n * Real.sqrt n) * Q ^ 2 * ((1 / 4 : ℝ) ^ n * P ^ n) / g ^ 2 := by
        ring
    _ = 96 / 80000 * M * n * Q ^ 2 * (P / 4) ^ n / g ^ 2 := by rw [hsq, hX]
    _ ≤ 96 / 80000 * M * n * Q ^ 2 * (2 * Q ^ n) / g ^ 2 := by gcongr
    _ ≤ 96 / 80000 * M * n * (P ^ 2 / 16) * (2 * Q ^ n) / g ^ 2 := by gcongr
    _ = 3 * M * Q ^ n * (n * P ^ 2 / (20000 * g ^ 2)) := by field_simp; ring
    _ ≤ _ := key

/-- `2^{-2t-2B/t} = 4^{-t} / g²` with `g = 2^{B/t}`. -/
theorem two_rpow_eq (B : ℝ) (t : ℕ) :
    (2 : ℝ) ^ (-2 * (t : ℝ) - 2 * B / t) = (1 / 4 : ℝ) ^ t / ((2 : ℝ) ^ (B / t)) ^ 2 := by
  rw [Real.rpow_sub (by norm_num)]
  congr 1
  · rw [show -2 * (t : ℝ) = (-2) * t by ring, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    congr 1
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
  · rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num)]; ring_nf

/-- `(P/4)^t ≤ 2 ⌊P/4⌋^t` once `P ≥ 6t`. -/
theorem quarter_pow_le (P t : ℕ) (hP : 6 * t ≤ P) (hP8 : 8 ≤ P) :
    ((P : ℝ) / 4) ^ t ≤ 2 * ((P / 4 : ℕ) : ℝ) ^ t := by
  have hPR : (8 : ℝ) ≤ P := by exact_mod_cast hP8
  have hPt : 6 * (t : ℝ) ≤ P := by exact_mod_cast hP
  have hQ : ((P : ℝ) - 3) / 4 ≤ ((P / 4 : ℕ) : ℝ) := by
    have h : P ≤ 4 * (P / 4) + 3 := by omega
    have h' : (P : ℝ) ≤ 4 * ((P / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h
    linarith
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(3 / (P : ℝ)) by
    rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]; linarith) t
  have h1 : (1 : ℝ) / 2 ≤ 1 + t * (-(3 / (P : ℝ))) := by
    have : (t : ℝ) * (3 / P) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
    linarith
  have h2 : ((P : ℝ) - 3) / 4 = (P / 4) * (1 + -(3 / (P : ℝ))) := by field_simp; ring
  calc ((P : ℝ) / 4) ^ t = 2 * (((P : ℝ) / 4) ^ t * (1 / 2)) := by ring
    _ ≤ 2 * (((P : ℝ) / 4) ^ t * (1 + -(3 / (P : ℝ))) ^ t) := by gcongr; linarith
    _ = 2 * (((P : ℝ) - 3) / 4) ^ t := by rw [h2, mul_pow]
    _ ≤ 2 * ((P / 4 : ℕ) : ℝ) ^ t := by
        gcongr
        · rw [div_nonneg_iff]; left; constructor <;> linarith

/-- **Lemma 4** (lem:inner, page 3), with `c = 3/80000` and `M₀ = 2`. -/
theorem lemma_4 : Lemma_4 := by
  classical
  refine ⟨3 / 80000, by norm_num, 2, fun M hM => ?_⟩
  intro B t
  have hB1 : 1 ≤ B := (params_facts M hM).1
  have ht0 : 0 < t := (params_facts M hM).2.1
  have htB : (t : ℝ) ^ 2 ≤ 4 * B := (params_facts M hM).2.2
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have htpos : (0 : ℝ) < t := by linarith
  -- g = 2^{B/t} = M^{1/t}
  set g : ℝ := (2 : ℝ) ^ (B / t) with hg
  have hg1 : 1 ≤ g := Real.one_le_rpow (by norm_num) (div_nonneg (by linarith) htpos.le)
  have hgt : g ^ t = M := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ htpos.ne']
    exact Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hgM : g ≤ M := by
    calc g = g ^ 1 := (pow_one g).symm
      _ ≤ g ^ t := pow_le_pow_right₀ hg1 ht0
      _ = M := hgt
  have hg4 : (t : ℝ) ≤ g ^ 4 := by
    have e : g ^ 4 = (2 : ℝ) ^ (4 * (B / t)) := by
      rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    have h1 : (t : ℝ) ≤ 4 * (B / t) := by
      rw [mul_div_assoc', le_div_iff₀ htpos]; nlinarith
    have h2 : (2 : ℝ) ^ (t : ℝ) ≤ (2 : ℝ) ^ (4 * (B / t)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have h3 : (t : ℝ) ≤ (2 : ℝ) ^ (t : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast t.lt_two_pow_self.le
    rw [e]; linarith
  have hg2 : Real.sqrt t ≤ g ^ 2 := by
    rw [show g ^ 2 = Real.sqrt ((g ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  -- the prime P and the grid parameters
  obtain ⟨P, hP1, hPp⟩ := Nat.exists_infinite_primes (100 * M + 6 * t + 8)
  haveI : Fact P.Prime := ⟨hPp⟩
  haveI : NeZero P := ⟨hPp.ne_zero⟩
  have hPR : (100 : ℝ) * M + 6 * t + 8 ≤ P := by exact_mod_cast hP1
  set ρ : ℝ := Real.sqrt t * P / (100 * g) with hρ
  have hPpos : (0 : ℝ) < P := by linarith
  have hρ0 : 0 < ρ := div_pos (mul_pos (Real.sqrt_pos.2 htpos) hPpos) (by linarith)
  set Q : ℕ := P / 4 with hQ
  have hQ4 : 4 * Q ≤ P := by omega
  have hQ8 : P ≤ 8 * Q := by omega
  have hQ0 : 0 < Q := by omega
  have hQ4R : 4 * (Q : ℝ) ≤ P := by exact_mod_cast hQ4
  have hQ8R : (P : ℝ) ≤ 8 * Q := by exact_mod_cast hQ8
  set δ : ℝ := ρ ^ 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have h4δ : 4 * δ < 3 * ρ ^ 2 := by rw [hδ]; nlinarith
  have hδτ : δ ≤ 2 * Real.sqrt t * (Q : ℝ) ^ 2 := by
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 htpos
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
    have e : δ = t * (P : ℝ) ^ 2 / (20000 * g ^ 2) := by
      rw [hδ, hρ, div_pow, mul_pow, Real.sq_sqrt htpos.le]; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : (P : ℝ) ^ 2 ≤ 64 * (Q : ℝ) ^ 2 := by nlinarith
    have h2 : (t : ℝ) ≤ Real.sqrt t * g ^ 2 := by nlinarith
    have h3 : t * (P : ℝ) ^ 2 ≤ Real.sqrt t * g ^ 2 * (64 * (Q : ℝ) ^ 2) := by
      calc t * (P : ℝ) ^ 2 ≤ (Real.sqrt t * g ^ 2) * (64 * (Q : ℝ) ^ 2) := by
            gcongr
      _ = _ := by ring
    nlinarith
  -- existence of α
  have hcount : 4 * (M : ℝ) * (2 * Real.exp 1 * (1 + ρ / Real.sqrt t)) ^ t < (P : ℝ) ^ t := by
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 htpos
    have e1 : 1 + ρ / Real.sqrt t = 1 + P / (100 * g) := by rw [hρ]; field_simp
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have hbase : 2 * Real.exp 1 * (1 + ρ / Real.sqrt t) * g ≤ Real.exp 1 / 25 * P := by
      rw [e1]
      have : (1 + (P : ℝ) / (100 * g)) * g = g + P / 100 := by field_simp
      calc 2 * Real.exp 1 * (1 + (P : ℝ) / (100 * g)) * g = 2 * Real.exp 1 * (g + P / 100) := by
            rw [mul_assoc, this]
        _ ≤ 2 * Real.exp 1 * (P / 50) := by gcongr; linarith
        _ = Real.exp 1 / 25 * P := by ring
    have hpow : (Real.exp 1 / 25) ^ t ≤ Real.exp 1 / 25 :=
      pow_le_of_le_one (by positivity) (by linarith) ht0.ne'
    calc 4 * (M : ℝ) * (2 * Real.exp 1 * (1 + ρ / Real.sqrt t)) ^ t
        = 4 * (2 * Real.exp 1 * (1 + ρ / Real.sqrt t) * g) ^ t := by rw [mul_pow _ g, hgt]; ring
      _ ≤ 4 * (Real.exp 1 / 25 * P) ^ t := by
          gcongr
      _ = 4 * (Real.exp 1 / 25) ^ t * (P : ℝ) ^ t := by rw [mul_pow]; ring
      _ ≤ 4 * (Real.exp 1 / 25) * (P : ℝ) ^ t := by gcongr
      _ < (P : ℝ) ^ t := by
          have : (0 : ℝ) < (P : ℝ) ^ t := pow_pos (by linarith) t
          nlinarith
  have hPM : 2 * M < P := by omega
  obtain ⟨a, hav⟩ := exists_avoid P t M ht0 hρ0 hPM hcount
  -- the shell
  obtain ⟨h₀, hh₀⟩ := exists_shell t Q ht0 hQ0 hδ0 hδτ
  set bin := (Fintype.piFinset fun _ : Fin t => Finset.range Q).filter
    (fun u => ⌊(∑ j, ((u j : ℕ) : ℝ) ^ 2) / δ⌋ = h₀) with hbin
  set S : Finset (Fin t → ZMod P) := Finset.univ.filter (fun z => InShell P t Q δ h₀ z) with hS
  have hbinS : bin.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun u j => (u j : ZMod P)) (fun u hu => ?_) ?_
    · obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      have hlt : ∀ j, u j < Q := fun j => Finset.mem_range.1 (Fintype.mem_piFinset.1 hu1 j)
      have hval : ∀ j, ((u j : ZMod P)).val = u j :=
        fun j => ZMod.val_natCast_of_lt (by have := hlt j; omega)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_, ?_⟩
      · simp only; rw [hval]; exact hlt j
      · simp only [hval]; exact hu2
    · intro u hu v hv huv
      have hlt : ∀ (w : Fin t → ℕ), w ∈ bin → ∀ j, w j < P := fun w hw j => by
        have := Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hw).1 j); omega
      funext j
      have := congrArg (fun z : Fin t → ZMod P => (z j).val) huv
      simp only at this
      rwa [ZMod.val_natCast_of_lt (hlt u hu j), ZMod.val_natCast_of_lt (hlt v hv j)] at this
  -- the translate
  obtain ⟨θ, hθ⟩ := exists_translate a S M
  refine ⟨(Finset.range M).filter (fun m : ℕ => (fun j => (m : ZMod P) * a j + θ j) ∈ S),
    Finset.filter_subset _ _, ?_, ?_⟩
  · intro m hmY hq
    have hm : ∀ i, m i < M := fun i => Finset.mem_range.1 (Finset.mem_filter.1 (hmY i)).1
    have hSi : ∀ i, InShell P t Q δ h₀ (fun j => (m i : ZMod P) * a j + θ j) :=
      fun i => (Finset.mem_filter.1 (Finset.mem_filter.1 (hmY i)).2).2
    exact det_const a θ hQ4 hδ0 h4δ hav m hm hSi hq
  · rw [two_rpow_eq B t]
    have hθR : (M : ℝ) * S.card ≤ (P : ℝ) ^ t *
        (((Finset.range M).filter (fun m : ℕ => (fun j => (m : ZMod P) * a j + θ j) ∈ S)).card : ℝ) := by
      exact_mod_cast hθ
    have hbinR : (bin.card : ℝ) ≤ S.card := by exact_mod_cast hbinS
    have hSb : 3 * (Q : ℝ) ^ t * ((Real.sqrt t * P / (100 * g)) ^ 2 / 2) ≤
        32 * Real.sqrt t * (Q : ℝ) ^ 2 * S.card := by
      calc 3 * (Q : ℝ) ^ t * ((Real.sqrt t * P / (100 * g)) ^ 2 / 2) = 3 * (Q : ℝ) ^ t * δ := rfl
        _ ≤ 32 * Real.sqrt t * (Q : ℝ) ^ 2 * bin.card := hh₀
        _ ≤ 32 * Real.sqrt t * (Q : ℝ) ^ 2 * S.card := by gcongr
    have hQn : ((P : ℝ) / 4) ^ t ≤ 2 * (Q : ℝ) ^ t :=
      quarter_pow_le P t (by omega) (by omega)
    exact lemma4_arith (by linarith) htR (by positivity) (by exact_mod_cast hQ0) hQ4R hQn
      (Nat.cast_nonneg _) hθR hSb

end LeanProofs.E142.FiveTerms
