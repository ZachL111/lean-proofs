-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/ClassicalPrimeLogMertens.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.PrimeMertensReduction
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# An unconditional logarithmic-prime Mertens estimate

The proof is organized around the exact identity

`sum_{d <= n} Lambda(d) * floor(n / d) = log(n!)`.

Floor inequalities, Stirling's lower bound, and Chebyshev's upper bound for
`psi` give a uniform estimate for `sum Lambda(d) / d`. The contribution from
nonprime prime powers is an unconditionally summable sequence, leaving the
classical prime sum required by `PrimeMertensReduction`.
-/

namespace LeanProofs.E469.Main

noncomputable section

open ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt BigOperators

/-! ## Weighted von Mangoldt sums -/

/-- The harmonic von Mangoldt sum through a natural frontier. -/
def vonMangoldtHarmonic (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, vonMangoldt d / d

/-- The part of `Lambda(n) / n` supported on nonprimes. -/
def nonPrimeVonMangoldtTerm (n : Nat) : Real :=
  (if n.Prime then 0 else vonMangoldt n) / n

/-- The finite nonprime prime-power contribution through `n`. -/
def finiteNonPrimeVonMangoldt (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d

/-- In `ZMod 1`, the zero residue class contains every natural number. -/
theorem residueClass_zero_zmod_one (n : Nat) :
    ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n =
      vonMangoldt n := by
  have hz : (n : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [ArithmeticFunction.vonMangoldt.residueClass, hz]

/-- The nonprime prime-power contribution is summable unconditionally. -/
theorem summable_nonPrimeVonMangoldtTerm :
    Summable nonPrimeVonMangoldtTerm := by
  change Summable (fun n : Nat => (if n.Prime then 0 else vonMangoldt n) / n)
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
    (a := (0 : ZMod 1))
  simpa only [residueClass_zero_zmod_one] using h

/-- A fixed finite constant controlling all nonprime prime-power partial
sums. -/
def nonPrimeVonMangoldtBound : Real :=
  ∑' n : Nat, nonPrimeVonMangoldtTerm n

/-- Every nonprime von Mangoldt term is nonnegative. -/
theorem nonPrimeVonMangoldtTerm_nonneg (n : Nat) :
    0 <= nonPrimeVonMangoldtTerm n := by
  by_cases hn : n.Prime
  · simp [nonPrimeVonMangoldtTerm, hn]
  · simp only [nonPrimeVonMangoldtTerm, hn, if_false]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)


theorem nonPrimeVonMangoldtBound_nonneg : 0 <= nonPrimeVonMangoldtBound := by
  exact tsum_nonneg nonPrimeVonMangoldtTerm_nonneg


theorem finiteNonPrimeVonMangoldt_le_bound (n : Nat) :
    finiteNonPrimeVonMangoldt n <= nonPrimeVonMangoldtBound := by
  exact summable_nonPrimeVonMangoldtTerm.sum_le_tsum (Finset.Icc 1 n)
    (fun d _ => nonPrimeVonMangoldtTerm_nonneg d)

/-- Primes through `n` are the prime members of `[1,n]`. -/
theorem primesThrough_eq_filter_Icc (n : Nat) :
    primesThrough n = (Finset.Icc 1 n).filter Nat.Prime := by
  ext p
  simp only [mem_primesThrough, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hpn⟩
    exact ⟨⟨hp.one_le, hpn⟩, hp⟩
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨hp, hpn⟩


theorem vonMangoldtHarmonic_eq_classical_add_nonPrime (n : Nat) :
    vonMangoldtHarmonic n =
      (primesThrough n).sum classicalPrimeLogTerm +
        finiteNonPrimeVonMangoldt n := by
  have hsplit (d : Nat) :
      vonMangoldt d / d =
        (if d.Prime then vonMangoldt d / d else 0) +
          nonPrimeVonMangoldtTerm d := by
    by_cases hd : d.Prime <;> simp [nonPrimeVonMangoldtTerm, hd]
  rw [vonMangoldtHarmonic, finiteNonPrimeVonMangoldt]
  calc
    (∑ d ∈ Finset.Icc 1 n, vonMangoldt d / d) =
        (∑ d ∈ Finset.Icc 1 n,
          ((if d.Prime then vonMangoldt d / d else 0) +
            nonPrimeVonMangoldtTerm d)) := by
      apply Finset.sum_congr rfl
      intro d _
      exact hsplit d
    _ = (∑ d ∈ Finset.Icc 1 n,
          (if d.Prime then vonMangoldt d / d else 0)) +
        ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d := by
      rw [Finset.sum_add_distrib]
    _ = (primesThrough n).sum classicalPrimeLogTerm +
        ∑ d ∈ Finset.Icc 1 n, nonPrimeVonMangoldtTerm d := by
      congr 1
      rw [<- Finset.sum_filter]
      rw [<- primesThrough_eq_filter_Icc]
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime
        (mem_primesThrough.mp hp).1]
      rfl

/-! ## The factorial convolution -/

/-- The floor-weighted von Mangoldt convolution whose exact value is
`log(n!)`. -/
def vonMangoldtFloorConvolution (n : Nat) : Real :=
  ∑ d ∈ Finset.Icc 1 n, vonMangoldt d * (n / d : Nat)

/-- The divisors of `n+1` split into the proper divisors at most `n` and
the divisor `n+1` itself. -/
theorem divisors_succ_eq_insert_filter_Icc (n : Nat) :
    (n + 1).divisors =
      insert (n + 1) ((Finset.Icc 1 n).filter (· ∣ n + 1)) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hd
    rcases hd with ⟨hd, _⟩
    by_cases heq : d = n + 1
    · exact Or.inl heq
    · right
      have hdne : d ≠ 0 := by
        intro hd0
        subst d
        simp at hd
      have hdle : d <= n + 1 := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hdne, by omega⟩, hd⟩
  · rintro (rfl | ⟨_, hd⟩)
    · exact ⟨dvd_rfl, by omega⟩
    · exact ⟨hd, by omega⟩

/-- Exact factorial convolution for the von Mangoldt function. -/
theorem vonMangoldtFloorConvolution_eq_log_factorial (n : Nat) :
    vonMangoldtFloorConvolution n = Real.log (n.factorial : Real) := by
  induction n with
  | zero => simp [vonMangoldtFloorConvolution]
  | succ n ih =>
      have hnot : n + 1 ∉ (Finset.Icc 1 n).filter (· ∣ n + 1) := by
        simp
      have hcorrection :
          (∑ d ∈ Finset.Icc 1 n,
              (if d ∣ n + 1 then vonMangoldt d else 0)) +
              vonMangoldt (n + 1) = Real.log (n + 1) := by
        rw [<- Finset.sum_filter, add_comm]
        rw [<- Finset.sum_insert hnot]
        rw [<- divisors_succ_eq_insert_filter_Icc]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (ArithmeticFunction.vonMangoldt_sum (n := n + 1))
      calc
        vonMangoldtFloorConvolution (n + 1) =
            (∑ d ∈ Finset.Icc 1 n,
              vonMangoldt d * ((n / d : Nat) +
                if d ∣ n + 1 then 1 else 0)) + vonMangoldt (n + 1) := by
          rw [vonMangoldtFloorConvolution,
            Finset.sum_Icc_succ_top (show 1 <= n + 1 by omega)]
          simp only [Nat.succ_div, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
          congr 1
          · simp [Nat.div_eq_of_lt (Nat.lt_succ_self n)]
        _ = vonMangoldtFloorConvolution n +
            ((∑ d ∈ Finset.Icc 1 n,
              (if d ∣ n + 1 then vonMangoldt d else 0)) +
                vonMangoldt (n + 1)) := by
          rw [vonMangoldtFloorConvolution]
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          simp only [mul_ite, mul_one, mul_zero]
          ring_nf
        _ = Real.log (n.factorial : Real) + Real.log (n + 1) := by
          rw [ih, hcorrection]
        _ = Real.log ((n + 1).factorial : Real) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul]
          · simp only [Nat.cast_add, Nat.cast_one]
            ring
          · positivity
          · positivity

/-! ## Floor sandwich and the natural-frontier estimate -/

/-- The finite sum of von Mangoldt values is Chebyshev's `psi`. -/
theorem sum_vonMangoldt_Icc_eq_psi (n : Nat) :
    (∑ d ∈ Finset.Icc 1 n, vonMangoldt d) = Chebyshev.psi n := by
  symm
  simp [Chebyshev.psi, <- Finset.Icc_add_one_left_eq_Ioc]

/-- Replacing every natural quotient by the corresponding real quotient can
only increase the factorial convolution. -/
theorem vonMangoldtFloorConvolution_le_mul_harmonic (n : Nat) :
    vonMangoldtFloorConvolution n <= (n : Real) * vonMangoldtHarmonic n := by
  rw [vonMangoldtFloorConvolution, vonMangoldtHarmonic, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv : ((n / d : Nat) : Real) <= (n : Real) / d :=
    Nat.cast_div_le
  calc
    vonMangoldt d * ((n / d : Nat) : Real) <=
        vonMangoldt d * ((n : Real) / d) :=
      mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
    _ = (n : Real) * (vonMangoldt d / d) := by ring

/-- A real quotient is less than one more than its natural quotient. -/
theorem real_div_lt_natDiv_add_one (n : Nat) {d : Nat} (hd : 0 < d) :
    (n : Real) / d < (n / d : Nat) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ n hd)

/-- The reverse floor comparison costs at most one copy of `psi(n)`. -/
theorem mul_harmonic_le_floorConvolution_add_psi (n : Nat) :
    (n : Real) * vonMangoldtHarmonic n <=
      vonMangoldtFloorConvolution n + Chebyshev.psi n := by
  rw [vonMangoldtHarmonic, vonMangoldtFloorConvolution, Finset.mul_sum,
    <- sum_vonMangoldt_Icc_eq_psi]
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv := (real_div_lt_natDiv_add_one n hdpos).le
  calc
    (n : Real) * (vonMangoldt d / d) =
        vonMangoldt d * ((n : Real) / d) := by ring
    _ <= vonMangoldt d * (((n / d : Nat) : Real) + 1) :=
      mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
    _ = vonMangoldt d * ((n / d : Nat) : Real) + vonMangoldt d := by ring

/-- The harmonic von Mangoldt sum is sandwiched between factorial and
Chebyshev expressions. -/
theorem log_factorial_div_le_harmonic_le {n : Nat} (hn : 0 < n) :
    Real.log (n.factorial : Real) / n <= vonMangoldtHarmonic n ∧
      vonMangoldtHarmonic n <=
        (Real.log (n.factorial : Real) + Chebyshev.psi n) / n := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  constructor
  · apply (div_le_iff₀ hnR).2
    rw [<- vonMangoldtFloorConvolution_eq_log_factorial]
    simpa [mul_comm] using vonMangoldtFloorConvolution_le_mul_harmonic n
  · apply (le_div_iff₀ hnR).2
    rw [<- vonMangoldtFloorConvolution_eq_log_factorial]
    simpa [mul_comm] using mul_harmonic_le_floorConvolution_add_psi n

/-- Stirling gives the lower factorial estimate needed here. -/
theorem mul_log_sub_self_le_log_factorial {n : Nat} (hn : 0 < n) :
    (n : Real) * Real.log n - n <= Real.log (n.factorial : Real) := by
  have hstirling := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have hlogn : 0 <= Real.log (n : Real) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hlogTwoPi : 0 <= Real.log (2 * Real.pi) := by
    exact Real.log_nonneg (by nlinarith [Real.two_le_pi])
  linarith

/-- The elementary upper factorial estimate. -/
theorem log_factorial_le_mul_log (n : Nat) :
    Real.log (n.factorial : Real) <= (n : Real) * Real.log n := by
  calc
    Real.log (n.factorial : Real) <= Real.log ((n ^ n : Nat) : Real) := by
      exact Real.log_le_log (by positivity) (by exact_mod_cast n.factorial_le_pow)
    _ = (n : Real) * Real.log n := by
      rw [Nat.cast_pow, Real.log_pow]

/-- A convenient explicit error constant for the harmonic von Mangoldt sum. -/
def vonMangoldtHarmonicErrorConstant : Real := Real.log 4 + 4

/-- The harmonic error constant is nonnegative. -/
theorem vonMangoldtHarmonicErrorConstant_nonneg :
    0 <= vonMangoldtHarmonicErrorConstant := by
  exact add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

/-- Uniform natural-frontier estimate for the harmonic von Mangoldt sum. -/
theorem abs_log_sub_vonMangoldtHarmonic_le {n : Nat} (hn : 0 < n) :
    abs (Real.log n - vonMangoldtHarmonic n) <=
      vonMangoldtHarmonicErrorConstant := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  rcases log_factorial_div_le_harmonic_le hn with ⟨hlower, hupper⟩
  have hfactorialLower : Real.log (n : Real) - 1 <=
      Real.log (n.factorial : Real) / n := by
    apply (le_div_iff₀ hnR).2
    nlinarith [mul_log_sub_self_le_log_factorial hn]
  have hfactorialUpper : Real.log (n.factorial : Real) / n <= Real.log (n : Real) := by
    apply (div_le_iff₀ hnR).2
    simpa [mul_comm] using log_factorial_le_mul_log n
  have hpsi : Chebyshev.psi n / n <= Real.log 4 + 4 := by
    apply (div_le_iff₀ hnR).2
    simpa [mul_comm, add_mul] using
      (Chebyshev.psi_le_const_mul_self (x := (n : Real)) hnR.le)
  rw [abs_le]
  constructor
  · dsimp [vonMangoldtHarmonicErrorConstant]
    have : vonMangoldtHarmonic n <=
        Real.log (n : Real) + (Real.log 4 + 4) := by
      calc
        vonMangoldtHarmonic n <=
            (Real.log (n.factorial : Real) + Chebyshev.psi n) / n := hupper
        _ = Real.log (n.factorial : Real) / n + Chebyshev.psi n / n := by ring
        _ <= Real.log (n : Real) + (Real.log 4 + 4) :=
          add_le_add hfactorialUpper hpsi
    linarith
  · dsimp [vonMangoldtHarmonicErrorConstant]
    have : Real.log (n : Real) - 1 <= vonMangoldtHarmonic n :=
      hfactorialLower.trans hlower
    have hconstant : 1 <= Real.log 4 + 4 := by
      have := Real.log_nonneg (show (1 : Real) <= 4 by norm_num)
      linarith
    linarith

/-! ## Removing prime powers and passing to real frontiers -/


theorem finiteNonPrimeVonMangoldt_nonneg (n : Nat) :
    0 <= finiteNonPrimeVonMangoldt n := by
  exact Finset.sum_nonneg fun d _ => nonPrimeVonMangoldtTerm_nonneg d

/-- Uniform natural-frontier estimate for the classical logarithmic prime
sum. -/
theorem abs_log_sub_classicalPrimeLogSum_le {n : Nat} (hn : 0 < n) :
    abs (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) <=
      vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound := by
  have hdecomp := vonMangoldtHarmonic_eq_classical_add_nonPrime n
  calc
    abs (Real.log n - (primesThrough n).sum classicalPrimeLogTerm) =
        abs ((Real.log n - vonMangoldtHarmonic n) +
          finiteNonPrimeVonMangoldt n) := by
      congr 1
      linarith
    _ <= abs (Real.log n - vonMangoldtHarmonic n) +
        abs (finiteNonPrimeVonMangoldt n) := abs_add_le _ _
    _ = abs (Real.log n - vonMangoldtHarmonic n) +
        finiteNonPrimeVonMangoldt n := by
      rw [abs_of_nonneg (finiteNonPrimeVonMangoldt_nonneg n)]
    _ <= vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound :=
      add_le_add (abs_log_sub_vonMangoldtHarmonic_le hn)
        (finiteNonPrimeVonMangoldt_le_bound n)

/-- At every real frontier at least `3/2`, the natural floor is positive. -/
theorem naturalPrimeFrontier_pos {x : Real} (hx : 3 / 2 <= x) :
    0 < naturalPrimeFrontier x := by
  rw [naturalPrimeFrontier]
  exact (Nat.le_floor_iff' one_ne_zero).2 (by norm_num at hx ⊢; linarith)

/-- Passing from a real frontier to its natural floor changes the logarithm
by at most one. -/
theorem abs_log_sub_log_naturalPrimeFrontier_le_one {x : Real}
    (hx : 3 / 2 <= x) :
    abs (Real.log x - Real.log (naturalPrimeFrontier x)) <= 1 := by
  let N : Nat := naturalPrimeFrontier x
  have hNnat : 0 < N := naturalPrimeFrontier_pos hx
  have hNR : (0 : Real) < N := by exact_mod_cast hNnat
  have hxpos : 0 < x := by linarith
  have hfloor : (N : Real) <= x := by
    exact Nat.floor_le hxpos.le
  have hxlt : x < (N : Real) + 1 := by
    exact Nat.lt_floor_add_one x
  have hxtwo : x <= 2 * (N : Real) := by
    have hNone : (1 : Real) <= N := by exact_mod_cast hNnat
    linarith
  have hlogLower : Real.log (N : Real) <= Real.log x :=
    Real.log_le_log hNR hfloor
  have hlogUpper : Real.log x <= Real.log 2 + Real.log (N : Real) := by
    calc
      Real.log x <= Real.log (2 * (N : Real)) :=
        Real.log_le_log hxpos hxtwo
      _ = Real.log 2 + Real.log (N : Real) := by
        rw [Real.log_mul (by norm_num) hNR.ne']
  have hlogTwo : Real.log 2 <= 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  rw [abs_of_nonneg (sub_nonneg.mpr hlogLower)]
  linarith

/-- A closed error constant for the classical logarithmic-prime Mertens
estimate on real floor frontiers. -/
def classicalPrimeLogMertensConstant : Real :=
  1 + vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound

/-- The closed Mertens constant is nonnegative. -/
theorem classicalPrimeLogMertensConstant_nonneg :
    0 <= classicalPrimeLogMertensConstant := by
  exact add_nonneg
    (add_nonneg (by norm_num) vonMangoldtHarmonicErrorConstant_nonneg)
    nonPrimeVonMangoldtBound_nonneg

/-- Unconditional real-frontier logarithmic-prime Mertens estimate. -/
theorem realFrontier_classicalPrimeLog_error (x : Real)
    (hx : 3 / 2 <= x) :
    abs (Real.log x -
      (primesThrough (naturalPrimeFrontier x)).sum classicalPrimeLogTerm) <=
        classicalPrimeLogMertensConstant := by
  let N : Nat := naturalPrimeFrontier x
  have hN : 0 < N := naturalPrimeFrontier_pos hx
  calc
    abs (Real.log x - (primesThrough N).sum classicalPrimeLogTerm) =
        abs ((Real.log x - Real.log N) +
          (Real.log N - (primesThrough N).sum classicalPrimeLogTerm)) := by
      congr 1
      ring
    _ <= abs (Real.log x - Real.log N) +
        abs (Real.log N - (primesThrough N).sum classicalPrimeLogTerm) :=
      abs_add_le _ _
    _ <= 1 +
        (vonMangoldtHarmonicErrorConstant + nonPrimeVonMangoldtBound) :=
      add_le_add (abs_log_sub_log_naturalPrimeFrontier_le_one hx)
        (abs_log_sub_classicalPrimeLogSum_le hN)
    _ = classicalPrimeLogMertensConstant := by
      rw [classicalPrimeLogMertensConstant]
      ring

/-- The unconditional classical logarithmic-prime input consumed by
`PrimeMertensReduction`. -/
def unconditionalClassicalPrimeLogMertensInput :
    ClassicalPrimeLogMertensInput where
  H := classicalPrimeLogMertensConstant
  H_nonneg := classicalPrimeLogMertensConstant_nonneg
  error := realFrontier_classicalPrimeLog_error

end

end LeanProofs.E469.Main
