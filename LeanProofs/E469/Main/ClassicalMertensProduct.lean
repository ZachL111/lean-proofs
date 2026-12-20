-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ClassicalMertensProduct.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ClassicalPrimeLogMertens
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.PSeries


namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-! ## Finite Abel summation -/

/-- The reciprocal-prime sum through a natural frontier. -/
def primeReciprocalSum (n : Nat) : Real :=
  (primesThrough n).sum fun p => (p : Real)⁻¹

/-- The prime-supported logarithmic summand, written on all natural numbers. -/
def classicalPrimeLogIndicator (n : Nat) : Real :=
  if n.Prime then classicalPrimeLogTerm n else 0

/-- The reciprocal logarithmic weight used in Abel summation. -/
def reciprocalLogWeight (n : Nat) : Real :=
  (Real.log (n : Real))⁻¹

/-- The nonnegative first difference of the reciprocal logarithmic weight. -/
def reciprocalLogDifference (n : Nat) : Real :=
  reciprocalLogWeight n - reciprocalLogWeight (n + 1)

/-- The prime-supported logarithmic indicator sums to the existing finite
prime sum. -/
theorem sum_range_classicalPrimeLogIndicator (n : Nat) :
    (∑ k ∈ Finset.range (n + 1), classicalPrimeLogIndicator k) =
      (primesThrough n).sum classicalPrimeLogTerm := by
  rw [primesThrough, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  simp [classicalPrimeLogIndicator]

/-- On integers at least two, multiplying the logarithmic prime summand by
the reciprocal logarithm leaves the reciprocal-prime summand. -/
theorem reciprocalLogWeight_mul_indicator {n : Nat} (hn : 2 <= n) :
    reciprocalLogWeight n * classicalPrimeLogIndicator n =
      if n.Prime then (n : Real)⁻¹ else 0 := by
  by_cases hp : n.Prime
  · have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
    have hlog : Real.log (n : Real) ≠ 0 := ne_of_gt (Real.log_pos hnR)
    have hn0 : (n : Real) ≠ 0 := by positivity
    simp only [classicalPrimeLogIndicator, hp, if_pos, reciprocalLogWeight,
      classicalPrimeLogTerm]
    field_simp
  · simp [classicalPrimeLogIndicator, hp]

/-- The weighted indicator sum on `[2,n]` is exactly the reciprocal-prime
sum. -/
theorem sum_Ico_weighted_indicator_eq_primeReciprocalSum {n : Nat}
    (_hn : 2 <= n) :
    (∑ k ∈ Finset.Ico 2 (n + 1),
      reciprocalLogWeight k * classicalPrimeLogIndicator k) =
        primeReciprocalSum n := by
  rw [primeReciprocalSum]
  calc
    (∑ k ∈ Finset.Ico 2 (n + 1),
        reciprocalLogWeight k * classicalPrimeLogIndicator k) =
        ∑ k ∈ Finset.Ico 2 (n + 1),
          if k.Prime then (k : Real)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact reciprocalLogWeight_mul_indicator (Finset.mem_Ico.mp hk).1
    _ = ∑ k ∈ (Finset.Ico 2 (n + 1)).filter Nat.Prime,
          (k : Real)⁻¹ := by
      rw [Finset.sum_filter]
    _ = ∑ k ∈ primesThrough n,
          (k : Real)⁻¹ := by
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_filter, Finset.mem_Ico, mem_primesThrough]
        constructor
        · rintro ⟨⟨_, hkn⟩, hp⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, hkn⟩
          exact ⟨⟨hp.two_le, by omega⟩, hp⟩
      · intro k _
        rfl

/-- Reciprocal logarithms decrease on the integers at least two. -/
theorem reciprocalLogDifference_nonneg {n : Nat} (hn : 2 <= n) :
    0 <= reciprocalLogDifference n := by
  have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogn : 0 < Real.log (n : Real) := Real.log_pos hnR
  have hlogs : Real.log (n : Real) <= Real.log ((n + 1 : Nat) : Real) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ n))
  exact sub_nonneg.mpr (inv_anti₀ hlogn hlogs)

/-- Abel summation expresses the reciprocal-prime sum in terms of partial
logarithmic-prime sums. -/
theorem primeReciprocalSum_eq_abel {n : Nat} (hn : 2 <= n) :
    primeReciprocalSum n =
      reciprocalLogWeight n *
          (primesThrough n).sum classicalPrimeLogTerm +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (primesThrough k).sum classicalPrimeLogTerm := by
  have hparts := Finset.sum_Ico_by_parts reciprocalLogWeight
    classicalPrimeLogIndicator (show 2 < n + 1 by omega)
  simp only [smul_eq_mul] at hparts
  rw [sum_Ico_weighted_indicator_eq_primeReciprocalSum hn] at hparts
  have htwo :
      (∑ k ∈ Finset.range 2, classicalPrimeLogIndicator k) = 0 := by
    rw [sum_range_classicalPrimeLogIndicator]
    have hempty : primesThrough 1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hptwo := (mem_primesThrough.mp hp).1.two_le
      have hple := (mem_primesThrough.mp hp).2
      omega
    rw [hempty]
    simp
  rw [htwo, mul_zero, sub_zero] at hparts
  rw [sum_range_classicalPrimeLogIndicator] at hparts
  simp only [Nat.add_sub_cancel] at hparts
  rw [hparts]
  rw [sub_eq_add_neg]
  congr 1
  rw [<- Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sum_range_classicalPrimeLogIndicator]
  simp only [reciprocalLogDifference]
  ring_nf

/-! ## The main Abel term -/

/-- The elementary main term produced by Abel summation. -/
def reciprocalPrimeMain (n : Nat) : Real :=
  1 + ∑ k ∈ Finset.Ico 2 n,
    (Real.log ((k + 1 : Nat) : Real) - Real.log (k : Real)) /
      Real.log ((k + 1 : Nat) : Real)

/-- A generic telescoping identity on a natural interval. -/
theorem sum_Ico_succ_sub (f : Nat -> Real) {m n : Nat} (hmn : m <= n) :
    (∑ k ∈ Finset.Ico m n, (f (k + 1) - f k)) = f n - f m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, ih]
      ring_nf

/-- The reciprocal-logarithm differences telescope. -/
theorem sum_reciprocalLogDifference {n : Nat} (hn : 2 <= n) :
    (∑ k ∈ Finset.Ico 2 n, reciprocalLogDifference k) =
      reciprocalLogWeight 2 - reciprocalLogWeight n := by
  calc
    (∑ k ∈ Finset.Ico 2 n, reciprocalLogDifference k) =
        -(∑ k ∈ Finset.Ico 2 n,
          (reciprocalLogWeight (k + 1) - reciprocalLogWeight k)) := by
      rw [<- Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [reciprocalLogDifference]
      ring_nf
    _ = -(reciprocalLogWeight n - reciprocalLogWeight 2) := by
      rw [sum_Ico_succ_sub reciprocalLogWeight hn]
    _ = reciprocalLogWeight 2 - reciprocalLogWeight n := by ring_nf

/-- The main summand is the logarithm times the reciprocal-logarithm
difference. -/
theorem log_mul_reciprocalLogDifference {n : Nat} (hn : 2 <= n) :
    Real.log (n : Real) * reciprocalLogDifference n =
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) := by
  have hnR : (1 : Real) < n := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogn : Real.log (n : Real) ≠ 0 := ne_of_gt (Real.log_pos hnR)
  have hlogsucc : Real.log ((n + 1 : Nat) : Real) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  simp only [reciprocalLogDifference, reciprocalLogWeight]
  field_simp

/-- Abel summation with the exact logarithm in place of its prime partial
sum gives `reciprocalPrimeMain`. -/
theorem reciprocalPrimeMain_eq_abelLog {n : Nat} (hn : 2 <= n) :
    reciprocalPrimeMain n =
      reciprocalLogWeight n * Real.log (n : Real) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k * Real.log (k : Real) := by
  have hlogn : Real.log (n : Real) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  rw [reciprocalPrimeMain]
  have hone : reciprocalLogWeight n * Real.log (n : Real) = 1 := by
    simp [reciprocalLogWeight, hlogn]
  rw [hone]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm, log_mul_reciprocalLogDifference (Finset.mem_Ico.mp hk).1]

/-- The Abel transformation inherits only a fixed multiple of the
logarithmic-prime Mertens error. -/
theorem abs_primeReciprocalSum_sub_main_le {n : Nat} (hn : 2 <= n) :
    abs (primeReciprocalSum n - reciprocalPrimeMain n) <=
      classicalPrimeLogMertensConstant / Real.log 2 := by
  have hlog2 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hweightn : 0 <= reciprocalLogWeight n := (inv_pos.mpr hlogn).le
  have herror (k : Nat) (hk : 2 <= k) :
      abs (Real.log (k : Real) -
        (primesThrough k).sum classicalPrimeLogTerm) <=
          classicalPrimeLogMertensConstant := by
    simpa using
      realFrontier_classicalPrimeLog_error (k : Real)
        ((show (3 / 2 : Real) <= 2 by norm_num).trans (by exact_mod_cast hk))
  rw [primeReciprocalSum_eq_abel hn, reciprocalPrimeMain_eq_abelLog hn]
  have hrewrite :
      reciprocalLogWeight n * (primesThrough n).sum classicalPrimeLogTerm +
          ∑ k ∈ Finset.Ico 2 n,
            reciprocalLogDifference k *
              (primesThrough k).sum classicalPrimeLogTerm -
        (reciprocalLogWeight n * Real.log n +
          ∑ k ∈ Finset.Ico 2 n,
            reciprocalLogDifference k * Real.log k) =
      -(reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring_nf
  rw [hrewrite, abs_neg]
  calc
    abs (reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) <=
        abs (reciprocalLogWeight n *
          (Real.log n - (primesThrough n).sum classicalPrimeLogTerm)) +
        abs (∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k *
            (Real.log k - (primesThrough k).sum classicalPrimeLogTerm)) :=
      abs_add_le _ _
    _ <= reciprocalLogWeight n * classicalPrimeLogMertensConstant +
        ∑ k ∈ Finset.Ico 2 n,
          reciprocalLogDifference k * classicalPrimeLogMertensConstant := by
      gcongr
      · rw [abs_mul, abs_of_nonneg hweightn]
        exact mul_le_mul_of_nonneg_left (herror n hn) hweightn
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        have hk2 := (Finset.mem_Ico.mp hk).1
        have hdiff := reciprocalLogDifference_nonneg hk2
        rw [abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (herror k hk2) hdiff
    _ = classicalPrimeLogMertensConstant / Real.log 2 := by
      rw [<- Finset.sum_mul, sum_reciprocalLogDifference hn]
      simp only [reciprocalLogWeight]
      field_simp
      ring_nf

/-! ## Discrete comparison with `log (log n)` -/

/-- The convergent square-series constant used for all discretization and
Euler-product corrections. -/
def naturalSquareSeries : Real :=
  ∑' n : Nat, 1 / (n : Real) ^ 2

theorem summable_naturalSquareSeries :
    Summable (fun n : Nat => 1 / (n : Real) ^ 2) :=
  (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)

theorem naturalSquareSeries_nonneg : 0 <= naturalSquareSeries := by
  exact tsum_nonneg fun n => by positivity

/-- A logarithmic increment is at most the corresponding reciprocal
integer. -/
theorem log_succ_sub_log_le_inv {n : Nat} (hn : 2 <= n) :
    Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) <=
      1 / (n : Real) := by
  have hn0 : (n : Real) ≠ 0 := by positivity
  have hs0 : ((n + 1 : Nat) : Real) ≠ 0 := by positivity
  have hratio : 0 < ((n + 1 : Nat) : Real) / n := by positivity
  calc
    Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) =
        Real.log (((n + 1 : Nat) : Real) / n) := by
      rw [Real.log_div hs0 hn0]
    _ <= (((n + 1 : Nat) : Real) / n) - 1 :=
      Real.log_le_sub_one_of_pos hratio
    _ = 1 / (n : Real) := by
      push_cast
      field_simp
      ring

/-- The lower Riemann increment for `1/u` is below the exact logarithmic
increment. -/
theorem mainStep_le_logLogStep {n : Nat} (hn : 2 <= n) :
    (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) <=
      Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) := by
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogs : 0 < Real.log ((n + 1 : Nat) : Real) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  have hratio : 0 < Real.log ((n + 1 : Nat) : Real) /
      Real.log (n : Real) := div_pos hlogs hlogn
  calc
    (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) =
      1 - (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real))⁻¹ := by
      field_simp
    _ <= Real.log (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real)) := Real.one_sub_inv_le_log_of_pos hratio
    _ = Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) := by
      rw [Real.log_div hlogs.ne' hlogn.ne']

/-- The exact logarithmic increment is below the upper Riemann increment. -/
theorem logLogStep_le_upperStep {n : Nat} (hn : 2 <= n) :
    Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) <=
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log (n : Real) := by
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlogs : 0 < Real.log ((n + 1 : Nat) : Real) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n + 1 by omega)
  have hratio : 0 < Real.log ((n + 1 : Nat) : Real) /
      Real.log (n : Real) := div_pos hlogs hlogn
  calc
    Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real)) =
      Real.log (Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real)) := by
      rw [Real.log_div hlogs.ne' hlogn.ne']
    _ <= Real.log ((n + 1 : Nat) : Real) /
        Real.log (n : Real) - 1 :=
      Real.log_le_sub_one_of_pos hratio
    _ = (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log (n : Real) := by
      field_simp

/-- The error between the exact and lower Riemann increments is bounded by
a square-series term. -/
theorem logLogStep_sub_mainStep_le_square {n : Nat} (hn : 2 <= n) :
    (Real.log (Real.log ((n + 1 : Nat) : Real)) -
        Real.log (Real.log (n : Real))) -
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
        Real.log ((n + 1 : Nat) : Real) <=
      (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (n : Real) ^ 2) := by
  have hlog2 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hlogn : Real.log (2 : Real) <= Real.log (n : Real) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogs : Real.log (2 : Real) <=
      Real.log ((n + 1 : Nat) : Real) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (hn.trans (Nat.le_succ n)))
  have hdelta_nonneg : 0 <=
      Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real) := by
    exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by exact_mod_cast (Nat.le_succ n)))
  have hdelta := log_succ_sub_log_le_inv hn
  have hupper := logLogStep_le_upperStep hn
  have hlogs_pos : 0 < Real.log ((n + 1 : Nat) : Real) := hlog2.trans_le hlogs
  have hlogn_pos : 0 < Real.log (n : Real) := hlog2.trans_le hlogn
  calc
    (Real.log (Real.log ((n + 1 : Nat) : Real)) -
          Real.log (Real.log (n : Real))) -
        (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log ((n + 1 : Nat) : Real) <=
      (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log (n : Real) -
        (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) /
          Real.log ((n + 1 : Nat) : Real) := sub_le_sub_right hupper _
    _ = (Real.log ((n + 1 : Nat) : Real) - Real.log (n : Real)) ^ 2 /
        (Real.log (n : Real) * Real.log ((n + 1 : Nat) : Real)) := by
      field_simp
    _ <= (1 / (n : Real)) ^ 2 /
        (Real.log (n : Real) * Real.log ((n + 1 : Nat) : Real)) := by
      apply div_le_div_of_nonneg_right
        ((sq_le_sq₀ hdelta_nonneg (by positivity)).2 hdelta)
        (mul_nonneg hlogn_pos.le hlogs_pos.le)
    _ <= (1 / (n : Real)) ^ 2 /
        (Real.log (2 : Real) * Real.log (2 : Real)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos hlog2 hlog2)
      exact mul_le_mul hlogn hlogs hlog2.le hlogn_pos.le
    _ = (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (n : Real) ^ 2) := by
      field_simp

/-- The entire Abel main term differs from `log (log n)` by a fixed
constant. -/
theorem abs_reciprocalPrimeMain_sub_logLog_le {n : Nat} (hn : 2 <= n) :
    abs (reciprocalPrimeMain n - Real.log (Real.log (n : Real))) <=
      abs (1 - Real.log (Real.log (2 : Real))) +
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
  let step : Nat -> Real := fun k =>
    (Real.log ((k + 1 : Nat) : Real) - Real.log (k : Real)) /
      Real.log ((k + 1 : Nat) : Real)
  let exactStep : Nat -> Real := fun k =>
    Real.log (Real.log ((k + 1 : Nat) : Real)) -
      Real.log (Real.log (k : Real))
  have htel : (∑ k ∈ Finset.Ico 2 n, exactStep k) =
      Real.log (Real.log (n : Real)) -
        Real.log (Real.log (2 : Real)) := by
    simpa [exactStep] using
      sum_Ico_succ_sub (fun k => Real.log (Real.log (k : Real))) hn
  have hstep (k : Nat) (hk : k ∈ Finset.Ico 2 n) :
      0 <= exactStep k - step k := by
    exact sub_nonneg.mpr (mainStep_le_logLogStep (Finset.mem_Ico.mp hk).1)
  have hsquare (k : Nat) (hk : k ∈ Finset.Ico 2 n) :
      exactStep k - step k <=
        (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) :=
    logLogStep_sub_mainStep_le_square (Finset.mem_Ico.mp hk).1
  have hsummable : Summable (fun k : Nat =>
      (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2)) :=
    summable_naturalSquareSeries.mul_left _
  have hfinite :
      (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
    calc
      (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
          ∑ k ∈ Finset.Ico 2 n,
            (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) := by
        exact Finset.sum_le_sum fun k hk => hsquare k hk
      _ <= ∑' k : Nat,
          (Real.log (2 : Real))⁻¹ ^ 2 * (1 / (k : Real) ^ 2) := by
        apply hsummable.sum_le_tsum
        intro k _
        positivity
      _ = (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries := by
        rw [naturalSquareSeries]
        rw [tsum_mul_left]
  have hfinite_nonneg : 0 <=
      ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) :=
    Finset.sum_nonneg fun k hk => hstep k hk
  have hid : reciprocalPrimeMain n - Real.log (Real.log (n : Real)) =
      (1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) := by
    rw [reciprocalPrimeMain]
    change 1 + (∑ k ∈ Finset.Ico 2 n, step k) -
        Real.log (Real.log (n : Real)) =
      (1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)
    rw [Finset.sum_sub_distrib]
    rw [htel]
    ring_nf
  rw [hid]
  calc
    abs ((1 - Real.log (Real.log (2 : Real))) -
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) <=
      abs (1 - Real.log (Real.log (2 : Real))) +
        abs (∑ k ∈ Finset.Ico 2 n, (exactStep k - step k)) :=
      abs_sub _ _
    _ = abs (1 - Real.log (Real.log (2 : Real))) +
        ∑ k ∈ Finset.Ico 2 n, (exactStep k - step k) := by
      rw [abs_of_nonneg hfinite_nonneg]
    _ <= abs (1 - Real.log (Real.log (2 : Real))) +
        (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries :=
      add_le_add (le_refl _) hfinite

/-- A closed reciprocal-prime Mertens error constant. -/
def reciprocalPrimeMertensConstant : Real :=
  classicalPrimeLogMertensConstant / Real.log 2 +
    abs (1 - Real.log (Real.log (2 : Real))) +
    (Real.log (2 : Real))⁻¹ ^ 2 * naturalSquareSeries

theorem reciprocalPrimeMertensConstant_nonneg :
    0 <= reciprocalPrimeMertensConstant := by
  have hlog2 : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  exact add_nonneg
    (add_nonneg (div_nonneg classicalPrimeLogMertensConstant_nonneg hlog2.le)
      (abs_nonneg _))
    (mul_nonneg (by positivity) naturalSquareSeries_nonneg)

/-- Uniform natural-frontier reciprocal-prime Mertens estimate. -/
theorem abs_primeReciprocalSum_sub_logLog_le {n : Nat} (hn : 2 <= n) :
    abs (primeReciprocalSum n - Real.log (Real.log (n : Real))) <=
      reciprocalPrimeMertensConstant := by
  calc
    abs (primeReciprocalSum n - Real.log (Real.log (n : Real))) =
        abs ((primeReciprocalSum n - reciprocalPrimeMain n) +
          (reciprocalPrimeMain n - Real.log (Real.log (n : Real)))) := by
      congr 1
      ring_nf
    _ <= abs (primeReciprocalSum n - reciprocalPrimeMain n) +
        abs (reciprocalPrimeMain n - Real.log (Real.log (n : Real))) :=
      abs_add_le _ _
    _ <= reciprocalPrimeMertensConstant := by
      have habel := abs_primeReciprocalSum_sub_main_le hn
      have hmain := abs_reciprocalPrimeMain_sub_logLog_le hn
      dsimp [reciprocalPrimeMertensConstant]
      linarith

/-! ## From reciprocal primes to the linear Euler product -/


def linearMertensLogCorrection (p : Nat) : Real :=
  -Real.log (mertensLinearFactor p) - (p : Real)⁻¹

/-- The elementary quadratic bound for `-log (1-u)-u`. -/
theorem neg_log_one_sub_sub_bounds {u : Real} (_hu0 : 0 <= u)
    (hu : u <= 1 / 2) :
    0 <= -Real.log (1 - u) - u ∧
      -Real.log (1 - u) - u <= 2 * u ^ 2 := by
  have hden : 0 < 1 - u := by linarith
  have hlower := Real.log_le_sub_one_of_pos hden
  have hupper := Real.one_sub_inv_le_log_of_pos hden
  constructor
  · linarith
  · have hfirst : -Real.log (1 - u) - u <= (1 - u)⁻¹ - 1 - u := by
      linarith
    calc
      -Real.log (1 - u) - u <= (1 - u)⁻¹ - 1 - u := hfirst
      _ = u ^ 2 / (1 - u) := by
        field_simp
        ring_nf
      _ <= 2 * u ^ 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith [sq_nonneg u]


theorem linearMertensLogCorrection_bounds {p : Nat} (hp : p.Prime) :
    0 <= linearMertensLogCorrection p ∧
      linearMertensLogCorrection p <= 2 / (p : Real) ^ 2 := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  have hu0 : 0 <= (p : Real)⁻¹ := (inv_pos.mpr hpR).le
  have hu : (p : Real)⁻¹ <= 1 / 2 := by
    simpa [one_div] using
      (inv_le_inv₀ hpR (by norm_num : (0 : Real) < 2)).2
        (by exact_mod_cast hp.two_le)
  have h := neg_log_one_sub_sub_bounds hu0 hu
  simpa [linearMertensLogCorrection, mertensLinearFactor, zpow_neg,
    zpow_ofNat, div_eq_mul_inv] using h


theorem sum_linearMertensLogCorrection_le (n : Nat) :
    (primesThrough n).sum linearMertensLogCorrection <=
      2 * naturalSquareSeries := by
  calc
    (primesThrough n).sum linearMertensLogCorrection <=
        (primesThrough n).sum (fun p => 2 / (p : Real) ^ 2) := by
      apply Finset.sum_le_sum
      intro p hp
      exact (linearMertensLogCorrection_bounds
        (mem_primesThrough.mp hp).1).2
    _ <= ∑' p : Nat, 2 / (p : Real) ^ 2 := by
      have h := (summable_naturalSquareSeries.mul_left 2).sum_le_tsum
        (primesThrough n) (fun p _ => by positivity)
      simpa [div_eq_mul_inv] using h
    _ = 2 * naturalSquareSeries := by
      rw [naturalSquareSeries]
      simp only [div_eq_mul_inv, one_mul]
      rw [tsum_mul_left]

/-- The linear Mertens product is strictly positive. -/
theorem linearMertensProduct_pos (n : Nat) :
    0 < (primesThrough n).prod mertensLinearFactor := by
  apply Finset.prod_pos
  intro p hp
  have hpR : (1 : Real) < p := by
    exact_mod_cast (mem_primesThrough.mp hp).1.one_lt
  simp only [mertensLinearFactor, zpow_neg, zpow_ofNat, sub_pos]
  simpa using inv_lt_one_of_one_lt₀ hpR


theorem neg_log_linearMertensProduct (n : Nat) :
    -Real.log ((primesThrough n).prod mertensLinearFactor) =
      primeReciprocalSum n +
        (primesThrough n).sum linearMertensLogCorrection := by
  rw [Real.log_prod]
  · rw [primeReciprocalSum, <- Finset.sum_add_distrib,
      <- Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp only [linearMertensLogCorrection]
    ring_nf
  · intro p hp
    exact ne_of_gt (by
      have hpR : (1 : Real) < p := by
        exact_mod_cast (mem_primesThrough.mp hp).1.one_lt
      simp only [mertensLinearFactor, zpow_neg, zpow_ofNat, sub_pos]
      simpa using inv_lt_one_of_one_lt₀ hpR)

/-- Closed constants for the natural-frontier linear product estimate. -/
def naturalLinearMertensLower : Real :=
  Real.exp (-(reciprocalPrimeMertensConstant + 2 * naturalSquareSeries))

def naturalLinearMertensUpper : Real :=
  Real.exp reciprocalPrimeMertensConstant

theorem naturalLinearMertensLower_pos : 0 < naturalLinearMertensLower :=
  Real.exp_pos _

theorem naturalLinearMertensUpper_pos : 0 < naturalLinearMertensUpper :=
  Real.exp_pos _

/-- The unconditional natural-frontier linear Mertens product bounds. -/
theorem natural_linearMertensProduct_bounds {n : Nat} (hn : 2 <= n) :
    naturalLinearMertensLower / Real.log (n : Real) <=
        (primesThrough n).prod mertensLinearFactor ∧
      (primesThrough n).prod mertensLinearFactor <=
        naturalLinearMertensUpper / Real.log (n : Real) := by
  have hlogn : 0 < Real.log (n : Real) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have herr := abs_primeReciprocalSum_sub_logLog_le hn
  have hcorr_nonneg : 0 <=
      (primesThrough n).sum linearMertensLogCorrection :=
    Finset.sum_nonneg fun p hp =>
      (linearMertensLogCorrection_bounds (mem_primesThrough.mp hp).1).1
  have hcorr_upper := sum_linearMertensLogCorrection_le n
  have hmass := neg_log_linearMertensProduct n
  rw [abs_le] at herr
  have hlogLower :
      -(Real.log (Real.log (n : Real)) + reciprocalPrimeMertensConstant +
          2 * naturalSquareSeries) <=
        Real.log ((primesThrough n).prod mertensLinearFactor) := by
    rw [<- neg_le_neg_iff, neg_neg, hmass]
    linarith
  have hlogUpper :
      Real.log ((primesThrough n).prod mertensLinearFactor) <=
        -Real.log (Real.log (n : Real)) + reciprocalPrimeMertensConstant := by
    rw [<- neg_le_neg_iff, hmass]
    linarith
  constructor
  · have hexp := Real.exp_le_exp.mpr hlogLower
    rw [Real.exp_log (linearMertensProduct_pos n)] at hexp
    convert hexp using 1
    simp only [naturalLinearMertensLower]
    rw [show -(Real.log (Real.log (n : Real)) +
        reciprocalPrimeMertensConstant + 2 * naturalSquareSeries) =
      -(reciprocalPrimeMertensConstant + 2 * naturalSquareSeries) -
        Real.log (Real.log (n : Real)) by ring_nf]
    rw [Real.exp_sub, Real.exp_log hlogn]
  · have hexp := Real.exp_le_exp.mpr hlogUpper
    rw [Real.exp_log (linearMertensProduct_pos n)] at hexp
    convert hexp using 1
    simp only [naturalLinearMertensUpper]
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hlogn]
    ring_nf

/-! ## Real floor frontiers -/

/-- Closed constants for the real-frontier product input. -/
def classicalMertensProductLower : Real :=
  naturalLinearMertensLower * Real.log 2

def classicalMertensProductUpper : Real :=
  3 * naturalLinearMertensUpper + Real.log 4

theorem classicalMertensProductLower_pos :
    0 < classicalMertensProductLower :=
  mul_pos naturalLinearMertensLower_pos (Real.log_pos (by norm_num))

theorem classicalMertensProductUpper_nonneg :
    0 <= classicalMertensProductUpper := by
  exact add_nonneg (mul_nonneg (by norm_num) naturalLinearMertensUpper_pos.le)
    (Real.log_nonneg (by norm_num))

/-- The floor frontier satisfies the unconditional lower linear-product
bound. -/
theorem realFrontierLinearMertensProduct_lower (x : Real)
    (hx : 3 / 2 <= x) :
    classicalMertensProductLower / Real.log (2 * x) <=
      realFrontierLinearMertensProduct x := by
  let N := naturalPrimeFrontier x
  have hNpos : 0 < N := naturalPrimeFrontier_pos hx
  have hxpos : 0 < x := by linarith
  have hNx : (N : Real) <= x := Nat.floor_le hxpos.le
  have hlog2x : 0 < Real.log (2 * x) :=
    Real.log_pos (by nlinarith)
  by_cases hN : N = 1
  · have hempty : primesThrough N = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hptwo := (mem_primesThrough.mp hp).1.two_le
      have hple := (mem_primesThrough.mp hp).2
      omega
    rw [realFrontierLinearMertensProduct, hempty, Finset.prod_empty]
    apply (div_le_iff₀ hlog2x).2
    have hlower_le_one : naturalLinearMertensLower <= 1 := by
      rw [naturalLinearMertensLower]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (add_nonneg reciprocalPrimeMertensConstant_nonneg
          (mul_nonneg (by norm_num) naturalSquareSeries_nonneg)))
    have hlog2 : 0 <= Real.log (2 : Real) := Real.log_nonneg (by norm_num)
    have hlogmono : Real.log (2 : Real) <= Real.log (2 * x) :=
      Real.log_le_log (by norm_num) (by nlinarith)
    dsimp [classicalMertensProductLower]
    simpa using (mul_le_of_le_one_left hlog2 hlower_le_one).trans hlogmono
  · have hN2 : 2 <= N := by omega
    have hnatural := (natural_linearMertensProduct_bounds hN2).1
    apply le_trans ?_ hnatural
    have hlogN : 0 < Real.log (N : Real) := by
      apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hN2)
    rw [div_le_div_iff₀ hlog2x hlogN]
    have hlog2_nonneg : 0 <= Real.log (2 : Real) :=
      Real.log_nonneg (by norm_num)
    have hlog2_le_one : Real.log (2 : Real) <= 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlogN_le : Real.log (N : Real) <= Real.log (2 * x) :=
      Real.log_le_log (by positivity) (by nlinarith)
    dsimp [classicalMertensProductLower]
    have hprod : Real.log 2 * Real.log (N : Real) <=
        Real.log (N : Real) :=
      mul_le_of_le_one_left hlogN.le hlog2_le_one
    calc
      naturalLinearMertensLower * Real.log 2 * Real.log (N : Real) =
          naturalLinearMertensLower *
            (Real.log 2 * Real.log (N : Real)) := by ring_nf
      _ <= naturalLinearMertensLower * Real.log (N : Real) :=
        mul_le_mul_of_nonneg_left hprod naturalLinearMertensLower_pos.le
      _ <= naturalLinearMertensLower * Real.log (2 * x) :=
        mul_le_mul_of_nonneg_left hlogN_le naturalLinearMertensLower_pos.le

/-- The floor frontier satisfies the unconditional upper linear-product
bound. -/
theorem realFrontierLinearMertensProduct_upper (x : Real)
    (hx : 3 / 2 <= x) :
    realFrontierLinearMertensProduct x <=
      classicalMertensProductUpper / Real.log (2 * x) := by
  let N := naturalPrimeFrontier x
  have hNpos : 0 < N := naturalPrimeFrontier_pos hx
  have hxpos : 0 < x := by linarith
  have hxlt : x < (N : Real) + 1 := Nat.lt_floor_add_one x
  have hlog2x : 0 < Real.log (2 * x) :=
    Real.log_pos (by nlinarith)
  by_cases hN : N = 1
  · have hempty : primesThrough N = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hptwo := (mem_primesThrough.mp hp).1.two_le
      have hple := (mem_primesThrough.mp hp).2
      omega
    rw [realFrontierLinearMertensProduct, hempty, Finset.prod_empty]
    apply (le_div_iff₀ hlog2x).2
    have hx4 : 2 * x <= 4 := by
      norm_num [hN] at hxlt
      linarith
    have hlog4 : Real.log (2 * x) <= Real.log (4 : Real) :=
      Real.log_le_log (by positivity) hx4
    dsimp [classicalMertensProductUpper]
    nlinarith [naturalLinearMertensUpper_pos.le]
  · have hN2 : 2 <= N := by omega
    have hnatural := (natural_linearMertensProduct_bounds hN2).2
    apply hnatural.trans
    have hlogN : 0 < Real.log (N : Real) := by
      apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hN2)
    rw [div_le_div_iff₀ hlogN hlog2x]
    have h2x4N : 2 * x <= 4 * (N : Real) := by
      have hNreal : (1 : Real) <= N := by exact_mod_cast hNpos
      linarith
    have hlogBound : Real.log (2 * x) <= Real.log (4 * (N : Real)) :=
      Real.log_le_log (by positivity) h2x4N
    have hlogProduct : Real.log (4 * (N : Real)) =
        Real.log 4 + Real.log (N : Real) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog4 : Real.log (4 : Real) = 2 * Real.log 2 := by
      rw [show (4 : Real) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring_nf
    have hlog2N : Real.log (2 : Real) <= Real.log (N : Real) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    have hthree : Real.log (2 * x) <= 3 * Real.log (N : Real) := by
      rw [hlogProduct, hlog4] at hlogBound
      linarith
    dsimp [classicalMertensProductUpper]
    nlinarith [naturalLinearMertensUpper_pos.le,
      Real.log_nonneg (show (1 : Real) <= 4 by norm_num)]

/-- The unconditional classical product input consumed by
`PrimeMertensReduction`. -/
def unconditionalClassicalMertensProductInput :
    ClassicalMertensProductInput where
  cLower := classicalMertensProductLower
  cUpper := classicalMertensProductUpper
  cLower_pos := classicalMertensProductLower_pos
  cUpper_nonneg := classicalMertensProductUpper_nonneg
  lower := realFrontierLinearMertensProduct_lower
  upper := realFrontierLinearMertensProduct_upper

end

end LeanProofs.E469.Main
