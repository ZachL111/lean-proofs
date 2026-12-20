import Mathlib.NumberTheory.Bernoulli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic


namespace LeanProofs.OCP.KellnerGcd


/-!
# Growth of Bernoulli numerators

A factorial denominator and a coarse size bound follow directly from the
Bernoulli recurrence. They suffice to compare arbitrary fixed powers of the
logarithm of the numerator against a fixed exponential, uniformly in the
index. The last result specializes this to the progression for Kellner.
-/

open Filter Topology Finset

namespace KellnerGrowth

private theorem rec_eq (n : ℕ) (hn : n ≠ 0) :
    (↑(n+1 : ℕ) : ℚ) * bernoulli n =
    -(∑ j ∈ range n, ((n+1).choose j : ℚ) * bernoulli j) := by
  have h := sum_bernoulli (n+1)
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right, if_neg (by omega)] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

private theorem den_sum (m : ℕ) (f : ℕ → ℚ) (s : Finset ℕ)
    (h : ∀ j ∈ s, (f j).den ∣ m) : (∑ j ∈ s, f j).den ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hs ih =>
    rw [sum_insert hs]
    apply (Rat.add_den_dvd_lcm _ _).trans
    exact Nat.lcm_dvd (h a (by simp)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem denominator (n : ℕ) : (bernoulli n).den ∣ (n+1).factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; simp
    have h : bernoulli n = (↑(n+1 : ℕ) : ℚ)⁻¹ *
        -(∑ j ∈ range n, ((n+1).choose j : ℚ) * bernoulli j) := by
      rw [← rec_eq n hn, inv_mul_cancel_left₀ (by positivity)]
    rw [h, Nat.factorial_succ]
    apply (Rat.mul_den_dvd _ _).trans
    rw [Rat.inv_natCast_den, if_neg (by omega), Rat.neg_den]
    apply Nat.mul_dvd_mul_left
    apply den_sum
    intro j hj
    have hj' := mem_range.1 hj
    apply (Rat.mul_den_dvd _ _).trans
    rw [Rat.den_natCast, one_mul]
    exact (ih j hj').trans (Nat.factorial_dvd_factorial (by omega))

theorem magnitude (n : ℕ) : |bernoulli n| ≤ (2 : ℚ)^((n+1)^2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; norm_num
    have hc : (∑ j ∈ range n, ((n+1).choose j : ℚ)) ≤ 2^(n+1) := by
      have hu : (∑ j ∈ range n, (n+1).choose j) ≤ 2^(n+1) := by
        rw [← Nat.sum_range_choose]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => Nat.zero_le _)
      exact_mod_cast hu
    calc
      _ ≤ |(↑(n+1 : ℕ) : ℚ) * bernoulli n| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (n+1))]
        exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast (show 1 ≤ n+1 by omega))
      _ = |∑ j ∈ range n, ((n+1).choose j : ℚ) * bernoulli j| := by
        rw [rec_eq n hn, abs_neg]
      _ ≤ ∑ j ∈ range n, |((n+1).choose j : ℚ) * bernoulli j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ j ∈ range n, ((n+1).choose j : ℚ)) * 2^(n^2) := by
        rw [sum_mul]
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.1 hj
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact (ih j hj').trans (pow_le_pow_right₀ (by norm_num)
          (Nat.pow_le_pow_left (show j+1 ≤ n by omega) 2))
      _ ≤ 2^(n+1) * 2^(n^2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem numerator (n : ℕ) (hn : 3 ≤ n) :
    (bernoulli n).num.natAbs ≤ 2^(4*n^2) := by
  have hd : (bernoulli n).den ≤ 2^((n+1)^2) := by
    apply (Nat.le_of_dvd (Nat.factorial_pos _) (denominator n)).trans
    apply (Nat.factorial_le_pow _).trans
    rw [pow_two, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hz : ((bernoulli n).num.natAbs : ℚ) ≤ (2 : ℚ)^(4*n^2) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (bernoulli n).den)]
    calc
      _ ≤ (2 : ℚ)^((n+1)^2) * 2^((n+1)^2) :=
        mul_le_mul (magnitude n) (by exact_mod_cast hd) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith
  exact_mod_cast hz


theorem numerator_positive (n : ℕ) : 0 < (bernoulli (2*n)).num.natAbs := by
  by_cases h : n = 0
  · subst n
    simp
  let s := (range (2*n+2)).filter fun p => p.Prime ∧ p - 1 ∣ 2*n
  let f := fun p : ℕ => (1 : ℚ) / p
  have h2 : 2 ∈ s := by
    exact mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two, by simp⟩
  have ho : (∏ p ∈ s.erase 2, (f p).den).Coprime 2 := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨hne, hp'⟩ := mem_erase.1 hp
    have hprime := (mem_filter.1 hp').2.1
    have hpden : (f p).den = p := by simp [f, hprime.ne_zero]
    rw [hpden]
    exact (Nat.coprime_primes hprime Nat.prime_two).mpr hne
  have hc := Nat.Coprime.of_dvd_left (Finset.Rat.den_sum_dvd_prod_den (s.erase 2) f) ho
  apply Nat.pos_of_ne_zero
  intro hz
  have hb := Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen n
  change (z : ℚ) = bernoulli (2*n) + ∑ p ∈ s, f p at hz
  rw [hb, zero_add, ← Finset.add_sum_erase _ _ h2] at hz
  have he : (z : ℚ) - (∑ p ∈ s.erase 2, f p) = f 2 := by
    rw [hz, add_sub_cancel_right]
  have hd := Rat.sub_den_dvd (z : ℚ) (∑ p ∈ s.erase 2, f p)
  rw [he, Rat.den_intCast, one_mul, show (f 2).den = 2 by decide +kernel] at hd
  exact (Nat.prime_two.coprime_iff_not_dvd.mp hc.symm) hd

/-- A quadratic upper bound for the logarithm of an admissible numerator. -/
theorem log_bound {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hu : N ≤ (2 * k) ^ (2 * k)) :
    Real.log (N : ℝ) ≤ 4 * (k : ℝ)^2 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 2 * k := by positivity
  have hcast : (N : ℝ) ≤ (2 * (k : ℝ)) ^ (2 * k : ℕ) := by exact_mod_cast hu
  apply (Real.log_le_log (lt_of_lt_of_le zero_lt_one hN') hcast).trans
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      exact (Real.log_le_sub_one_of_pos hpos).trans (sub_le_self _ zero_le_one)
    _ = _ := by ring


/-- This estimate also holds at odd indices, where Real.log 0 = 0. -/
theorem log_numerator (k : ℕ) (hk : 3 ≤ k) :
    0 ≤ Real.log ((bernoulli k).num.natAbs : ℝ) ∧
    Real.log ((bernoulli k).num.natAbs : ℝ) ≤ 4 * (k : ℝ)^2 := by
  by_cases hz : (bernoulli k).num.natAbs = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    exact ⟨le_rfl, by positivity⟩
  have hpos : (1 : ℝ) ≤ (bernoulli k).num.natAbs := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.2 hz)
  have hcast : ((bernoulli k).num.natAbs : ℝ) ≤ (2 : ℝ) ^ (4*k^2 : ℕ) := by
    exact_mod_cast numerator k hk
  refine ⟨Real.log_nonneg hpos, ?_⟩
  apply (Real.log_le_log (lt_of_lt_of_le zero_lt_one hpos) hcast).trans
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

/-- A general real-variable comparison with a quadratic envelope. -/
theorem envelope (r shift : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ x : ℝ, 0 ≤ x → x ≤ 4 * (k : ℝ)^2 →
      a * x^r < b^(k-shift) := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2*r) hb
  have he : ∀ᶠ k : ℕ in atTop, (k : ℝ)^(2*r) / b^k < 1 / (a * 4^r * b^shift) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨K, hK⟩ := eventually_atTop.1 he
  refine ⟨K + shift + 1, ?_⟩
  intro k hk x h0 hu
  have hx := hK k (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hx
  have hshift : shift ≤ k := by omega
  calc
    _ ≤ a * (4 * (k : ℝ)^2)^r :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h0 hu r) ha.le
    _ < b^(k-shift) := by
      apply (mul_lt_mul_iff_left₀ (pow_pos hb' shift)).mp
      calc
        _ = (k : ℝ)^(2*r) * (a * 4^r * b^shift) := by
          rw [mul_pow, pow_mul]
          ring
        _ < b^k := hx
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hshift]

/-- Uniform in N, for every sufficiently large k. The base, exponent shift
and positive constant multiplier need not be those in the application. -/
theorem eventual (r shift : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ N : ℕ, 1 ≤ N → N ≤ (2*k)^(2*k) →
      a * (Real.log (N : ℝ))^r < b^(k-shift) := by
  obtain ⟨K, hK⟩ := envelope r shift ha hb
  refine ⟨K+1, ?_⟩
  intro k hk N hN hu
  apply hK k (by omega)
  · exact Real.log_nonneg (by exact_mod_cast hN)
  · exact log_bound (by omega) hN hu

/-- Every cutoff is met on the progression used in the construction. -/
theorem progression (r C : ℕ) (N : ℕ → ℕ)
    (hN : ∀ n : ℕ, let k := 284 + 36 * 37^3 * n;
                    1 ≤ N k ∧ N k ≤ (2*k)^(2*k)) :
    ∃ n : ℕ, let k := 284 + 36 * 37^3 * n;
             C ≤ k ∧ (Real.log (N k : ℝ))^r < (37 : ℝ)^(k-3) := by
  obtain ⟨K, hK⟩ := eventual r 3 (a := 1) (b := 37) zero_lt_one (by norm_num)
  let n := K + C
  let k := 284 + 36 * 37^3 * n
  have hk : K ≤ k ∧ C ≤ k := by
    dsimp [k, n]
    omega
  refine ⟨n, hk.2, ?_⟩
  have h := hK k hk.1 (N k) (hN n).1 (hN n).2
  simpa only [one_mul] using h


/-- No growth assumptions on the Bernoulli sequence are needed here. -/
theorem bernoulli_eventual (r shift : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      a * (Real.log ((bernoulli k).num.natAbs : ℝ))^r < b^(k-shift) := by
  obtain ⟨K, hK⟩ := envelope r shift ha hb
  refine ⟨K+3, ?_⟩
  intro k hk
  obtain ⟨h0, hu⟩ := log_numerator k (by omega)
  exact hK k (by omega) _ h0 hu

/-- The specific progression for the power-sum construction. -/
theorem bernoulli_progression (r C : ℕ) :
    ∃ n : ℕ, let k := 284 + 36 * 37^3 * n;
             C ≤ k ∧ (Real.log ((bernoulli k).num.natAbs : ℝ))^r < (37 : ℝ)^(k-3) := by
  obtain ⟨K, hK⟩ := bernoulli_eventual r 3 (a := 1) (b := 37) zero_lt_one (by norm_num)
  let n := K + C
  let k := 284 + 36 * 37^3 * n
  have hk : K ≤ k ∧ C ≤ k := by
    dsimp [k, n]
    omega
  refine ⟨n, hk.2, ?_⟩
  simpa only [one_mul] using hK k hk.1

theorem progression_positive (n : ℕ) :
    0 < (bernoulli (284 + 36 * 37^3 * n)).num.natAbs := by
  rw [show 284 + 36 * 37^3 * n = 2 * (142 + 18 * 37^3 * n) by ring]
  exact numerator_positive _


end KellnerGrowth


end LeanProofs.OCP.KellnerGcd
