-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PrimeTailBound.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.ShortPrimeMass
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# An explicit exponentially damped prime-tail bound

The tail is decomposed into ternary shells based at `ceil (u*x)`. This keeps
the leading exponential decay `exp (-a*u)` exact. The possible endpoint prime
at the ceiling is handled separately, and every larger prime belongs to a
shell covered by `short_prime_mass_input`.
-/

namespace LeanProofs.E469.Main

noncomputable section

open scoped BigOperators

/-- The explicit coefficient planned for the damped prime-tail estimate.
The zero branch makes the function nonnegative even outside the range `a > 0`
where the estimate is used. -/
def explicitPrimeTailConstant (a : Real) : Real :=
  if 0 < a then
    2 + shortPrimeMassConstant / (1 - Real.exp (-a))
  else 0

/-- The explicit tail coefficient is nonnegative for every real parameter. -/
theorem explicitPrimeTailConstant_nonneg (a : Real) :
    0 <= explicitPrimeTailConstant a := by
  rw [explicitPrimeTailConstant]
  split_ifs with ha
  · have hden : 0 < 1 - Real.exp (-a) := by
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
    exact add_nonneg (by norm_num)
      (div_nonneg shortPrimeMassConstant_nonneg hden.le)
  · exact le_rfl

/-- Ternary powers dominate the corresponding linear scale. -/
theorem nat_add_one_le_three_pow (k : Nat) : k + 1 <= 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      calc
        k + 1 + 1 <= 3 * (k + 1) := by omega
        _ <= 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (k + 1) := by ring

/-- The ternary exponential shell series is summable. -/
theorem summable_exp_ternary_shells {a u : Real} (ha : 0 < a) (hu : 1 <= u) :
    Summable (fun k : Nat => Real.exp (-a * (3 : Real) ^ k * u)) := by
  have hgeometric : Summable (fun k : Nat => Real.exp (k * (-a))) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ha)
  apply hgeometric.of_nonneg_of_le
  · intro k
    positivity
  · intro k
    apply Real.exp_monotone
    have hkpow : (k : Real) <= (3 : Real) ^ k := by
      exact_mod_cast (show k <= 3 ^ k by
        exact (Nat.le_add_right k 1).trans (nat_add_one_le_three_pow k))
    have hk : (k : Real) <= (3 : Real) ^ k * u := by
      calc
        (k : Real) <= (3 : Real) ^ k := hkpow
        _ <= (3 : Real) ^ k * u := by
          exact le_mul_of_one_le_right (by positivity) hu
    calc
      -a * (3 : Real) ^ k * u = (-a) * ((3 : Real) ^ k * u) := by ring
      _ <= (-a) * k := mul_le_mul_of_nonpos_left hk (by linarith)
      _ = (k : Real) * (-a) := by ring

/-- The ternary shell exponential sum is bounded by a geometric series with
ratio `exp (-a)`. -/
theorem tsum_exp_ternary_shells_le {a u : Real} (ha : 0 < a) (hu : 1 <= u) :
    (∑' k : Nat, Real.exp (-a * (3 : Real) ^ k * u)) <=
      Real.exp (-a * u) / (1 - Real.exp (-a)) := by
  have hratio_nonneg : 0 <= Real.exp (-a) := Real.exp_nonneg _
  have hratio_lt_one : Real.exp (-a) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hgeometric : Summable (fun k : Nat => Real.exp (-a * u) *
      (Real.exp (-a)) ^ k) :=
    (summable_geometric_of_lt_one hratio_nonneg hratio_lt_one).mul_left _
  have hpointwise : forall k : Nat,
      Real.exp (-a * (3 : Real) ^ k * u) <=
        Real.exp (-a * u) * (Real.exp (-a)) ^ k := by
    intro k
    rw [<- Real.exp_nat_mul]
    rw [<- Real.exp_add]
    apply Real.exp_monotone
    have hkpow : ((k + 1 : Nat) : Real) <= (3 : Real) ^ k := by
      exact_mod_cast nat_add_one_le_three_pow k
    have hkmul : (k : Real) <= k * u :=
      by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hu
            (show 0 <= (k : Real) by positivity)
    have hku : u + k <= ((k + 1 : Nat) : Real) * u := by
      calc
        u + k <= u + k * u := by
          simpa only [add_comm] using add_le_add_left hkmul u
        _ = ((k + 1 : Nat) : Real) * u := by push_cast; ring
    have hscale : u + k <= (3 : Real) ^ k * u :=
      hku.trans (mul_le_mul_of_nonneg_right hkpow (by linarith))
    calc
      -a * (3 : Real) ^ k * u = (-a) * ((3 : Real) ^ k * u) := by ring
      _ <= (-a) * (u + k) := mul_le_mul_of_nonpos_left hscale (by linarith)
      _ = -a * u + (k : Real) * (-a) := by ring
  calc
    (∑' k : Nat, Real.exp (-a * (3 : Real) ^ k * u)) <=
        ∑' k : Nat, Real.exp (-a * u) * (Real.exp (-a)) ^ k :=
      (summable_exp_ternary_shells ha hu).tsum_le_tsum hpointwise hgeometric
    _ = Real.exp (-a * u) * (1 - Real.exp (-a))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hratio_nonneg hratio_lt_one]
    _ = Real.exp (-a * u) / (1 - Real.exp (-a)) := by
      rw [div_eq_mul_inv]

/-- The natural ceiling used as the base of the ternary tail shells. -/
def primeTailStart (x u : Real) : Nat :=
  ⌈u * x⌉₊

/-- The real cutoff does not exceed its natural shell base. -/
theorem cutoff_le_primeTailStart (x u : Real) :
    u * x <= (primeTailStart x u : Real) := by
  exact Nat.le_ceil _

/-- Under the tail hypotheses, the natural shell base is at least two. -/
theorem primeTailStart_two_le {x u : Real} (hux : 2 <= u * x) :
    2 <= primeTailStart x u := by
  exact_mod_cast hux.trans (cutoff_le_primeTailStart x u)

/-- The ceiling quotient used to locate a natural number in a ternary shell. -/
def ternaryShellIndex (N p : Nat) : Nat :=
  (Nat.clog 3 (p ⌈/⌉ N)).pred

/-- Every natural number strictly above a positive base lies in the ternary
shell selected by `ternaryShellIndex`. -/
theorem ternaryShellIndex_spec {N p : Nat} (hN : 0 < N) (hp : N < p) :
    N * 3 ^ ternaryShellIndex N p < p ∧
      p <= N * 3 ^ (ternaryShellIndex N p + 1) := by
  let q : Nat := p ⌈/⌉ N
  let c : Nat := Nat.clog 3 q
  let k : Nat := c.pred
  have hq : 1 < q := by
    have hnle : ¬q <= 1 := by
      intro hqle
      have hpN : p <= N * 1 :=
        (ceilDiv_le_iff_le_mul hN).1 hqle
      simp only [mul_one] at hpN
      exact (not_le_of_gt hp) hpN
    omega
  have hcpos : 0 < c := Nat.clog_pos (by norm_num) hq
  have hcpred : k + 1 = c := by
    exact Nat.succ_pred_eq_of_pos hcpos
  have hpowLower : 3 ^ k < q := by
    exact Nat.pow_pred_clog_lt_self (by norm_num) hq
  have hlower : N * 3 ^ k < p := by
    apply Nat.lt_of_not_ge
    intro hpUpper
    have hqUpper : q <= 3 ^ k :=
      (ceilDiv_le_iff_le_mul hN).2 hpUpper
    exact (not_le_of_gt hpowLower) hqUpper
  have hpq : p <= N * q := (gc_mul_ceilDiv hN).le_u_l p
  have hqUpper : q <= 3 ^ c := Nat.le_pow_clog (by norm_num) q
  have hupper : p <= N * 3 ^ (k + 1) := by
    calc
      p <= N * q := hpq
      _ <= N * 3 ^ c := Nat.mul_le_mul_left N hqUpper
      _ = N * 3 ^ (k + 1) := by rw [hcpred]
  simpa only [ternaryShellIndex, q, c, k] using And.intro hlower hupper

/-- The finite prime shell `(N*3^k, N*3^(k+1)]`. -/
def ternaryPrimeShell (N k : Nat) : Finset Nat :=
  (Nat.primesBelow (3 * (N * 3 ^ k) + 1)).filter (N * 3 ^ k < ·)

/-- Membership in a ternary prime shell has the expected arithmetic form. -/
theorem mem_ternaryPrimeShell {N k p : Nat} :
    p ∈ ternaryPrimeShell N k ↔
      Nat.Prime p ∧ N * 3 ^ k < p ∧ p <= N * 3 ^ (k + 1) := by
  simp only [ternaryPrimeShell, Finset.mem_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hupper, hprime⟩, hlower⟩
    refine ⟨hprime, hlower, ?_⟩
    have hendpoint : 3 * (N * 3 ^ k) = N * 3 ^ (k + 1) := by
      rw [pow_succ]
      ring
    omega
  · rintro ⟨hprime, hlower, hupper⟩
    refine ⟨⟨?_, hprime⟩, hlower⟩
    have hendpoint : 3 * (N * 3 ^ k) = N * 3 ^ (k + 1) := by
      rw [pow_succ]
      ring
    omega

/-- The proved short-prime estimate controls each ternary reciprocal shell. -/
theorem ternaryPrimeShell_reciprocal_le (N k : Nat) (hN : 2 <= N) :
    (∑ p ∈ ternaryPrimeShell N k, ((p : Real)⁻¹)) <=
      shortPrimeMassConstant / Real.log (2 * ((N * 3 ^ k : Nat) : Real)) := by
  have hy : 2 <= N * 3 ^ k := by
    exact hN.trans (Nat.le_mul_of_pos_right N (pow_pos (by norm_num) k))
  simpa only [ternaryPrimeShell] using
    short_prime_mass_le_constant (N * 3 ^ k) hy

/-- On one shell, exponential damping can be evaluated at the lower
endpoint and the remaining reciprocal sum is controlled by `M3 = 24`. -/
theorem ternaryPrimeShell_weighted_le {a x : Real} (ha : 0 < a) (hx : 0 < x)
    (N k : Nat) (hN : 2 <= N) :
    (∑ p ∈ ternaryPrimeShell N k,
      Real.exp (-a * p / x) / p) <=
      Real.exp (-a * (N * 3 ^ k : Nat) / x) *
        (shortPrimeMassConstant /
          Real.log (2 * ((N * 3 ^ k : Nat) : Real))) := by
  have hpointwise : forall p, p ∈ ternaryPrimeShell N k ->
      Real.exp (-a * p / x) / p <=
        Real.exp (-a * (N * 3 ^ k : Nat) / x) * (p : Real)⁻¹ := by
    intro p hp
    have hlower : N * 3 ^ k < p := (mem_ternaryPrimeShell.mp hp).2.1
    have hexp : Real.exp (-a * p / x) <=
        Real.exp (-a * (N * 3 ^ k : Nat) / x) := by
      apply Real.exp_monotone
      have hcast : ((N * 3 ^ k : Nat) : Real) <= p := by exact_mod_cast hlower.le
      have hcoef : -a / x < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) hx
      calc
        -a * (p : Real) / x = (-a / x) * p := by ring
        _ <= (-a / x) * (N * 3 ^ k : Nat) :=
          mul_le_mul_of_nonpos_left hcast hcoef.le
        _ = -a * (N * 3 ^ k : Nat) / x := by ring
    simpa [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (by positivity))
  calc
    (∑ p ∈ ternaryPrimeShell N k, Real.exp (-a * p / x) / p) <=
        ∑ p ∈ ternaryPrimeShell N k,
          Real.exp (-a * (N * 3 ^ k : Nat) / x) * (p : Real)⁻¹ := by
      exact Finset.sum_le_sum fun p hp => hpointwise p hp
    _ = Real.exp (-a * (N * 3 ^ k : Nat) / x) *
        (∑ p ∈ ternaryPrimeShell N k, (p : Real)⁻¹) := by
      rw [Finset.mul_sum]
    _ <= Real.exp (-a * (N * 3 ^ k : Nat) / x) *
        (shortPrimeMassConstant /
          Real.log (2 * ((N * 3 ^ k : Nat) : Real))) := by
      exact mul_le_mul_of_nonneg_left (ternaryPrimeShell_reciprocal_le N k hN)
        (Real.exp_nonneg _)

/-! ## A summable product majorant -/

/-- The strict natural tail above the ceiling base. -/
def strictPrimeTailTerm (a x : Real) (N p : Nat) : Real :=
  if Nat.Prime p ∧ N < p then Real.exp (-a * p / x) / p else 0

/-- A product-indexed majorant. The `k`-fiber is supported on the finite
ternary prime shell with index `k`. -/
def ternaryPrimeTailMajorant (a x : Real) (N : Nat) (kp : Nat × Nat) : Real :=
  if kp.2 ∈ ternaryPrimeShell N kp.1 then
    Real.exp (-a * (N * 3 ^ kp.1 : Nat) / x) * (kp.2 : Real)⁻¹
  else 0

/-- The product majorant is pointwise nonnegative. -/
theorem ternaryPrimeTailMajorant_nonneg (a x : Real) (N : Nat) :
    0 <= ternaryPrimeTailMajorant a x N := by
  intro kp
  simp only [ternaryPrimeTailMajorant]
  split_ifs <;> positivity

/-- Every fixed shell fiber of the product majorant has finite support. -/
theorem ternaryPrimeTailMajorant_fiber_summable (a x : Real) (N k : Nat) :
    Summable (fun p : Nat => ternaryPrimeTailMajorant a x N (k, p)) := by
  apply summable_of_hasFiniteSupport
  apply (ternaryPrimeShell N k).finite_toSet.subset
  intro p hp
  by_contra hmem
  simp only [Function.mem_support] at hp
  have hpin : p ∈ ternaryPrimeShell N k := by
    by_contra hpnot
    simp [ternaryPrimeTailMajorant, hpnot] at hp
  exact hmem hpin

/-- The sum of one majorant fiber is its explicit finite shell sum. -/
theorem tsum_ternaryPrimeTailMajorant_fiber (a x : Real) (N k : Nat) :
    (∑' p : Nat, ternaryPrimeTailMajorant a x N (k, p)) =
      Real.exp (-a * (N * 3 ^ k : Nat) / x) *
        (∑ p ∈ ternaryPrimeShell N k, (p : Real)⁻¹) := by
  rw [tsum_eq_sum (s := ternaryPrimeShell N k) (fun p hp => by
    simp [ternaryPrimeTailMajorant, hp])]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp [ternaryPrimeTailMajorant, hp]

/-- A majorant fiber is controlled by the common cutoff denominator and the
ternary exponential shell weight. -/
theorem tsum_ternaryPrimeTailMajorant_fiber_le {a x u : Real}
    (ha : 0 < a) (hx : 0 < x) (hux : 2 <= u * x)
    {N : Nat} (hcut : u * x <= (N : Real)) (k : Nat) :
    (∑' p : Nat, ternaryPrimeTailMajorant a x N (k, p)) <=
      (shortPrimeMassConstant / Real.log (2 * u * x)) *
        Real.exp (-a * (3 : Real) ^ k * u) := by
  have hN : 2 <= N := by exact_mod_cast hux.trans hcut
  have hlogCut : 0 < Real.log (2 * u * x) := by
    apply Real.log_pos
    nlinarith
  have hy : (N : Real) <= (N * 3 ^ k : Nat) := by
    exact_mod_cast Nat.le_mul_of_pos_right N (pow_pos (by norm_num) k)
  have hlogCompare : Real.log (2 * u * x) <=
      Real.log (2 * ((N * 3 ^ k : Nat) : Real)) := by
    apply Real.log_le_log (by nlinarith)
    nlinarith
  have hdiv :
      shortPrimeMassConstant /
          Real.log (2 * ((N * 3 ^ k : Nat) : Real)) <=
        shortPrimeMassConstant / Real.log (2 * u * x) :=
    div_le_div_of_nonneg_left shortPrimeMassConstant_nonneg hlogCut hlogCompare
  have hscale : (3 : Real) ^ k * u <=
      ((N * 3 ^ k : Nat) : Real) / x := by
    apply (le_div_iff₀ hx).2
    calc
      (3 : Real) ^ k * u * x = (u * x) * (3 : Real) ^ k := by ring
      _ <= (N : Real) * (3 : Real) ^ k :=
        mul_le_mul_of_nonneg_right hcut (by positivity)
      _ = ((N * 3 ^ k : Nat) : Real) := by push_cast; ring
  have hexp : Real.exp (-a * (N * 3 ^ k : Nat) / x) <=
      Real.exp (-a * (3 : Real) ^ k * u) := by
    apply Real.exp_monotone
    calc
      -a * (N * 3 ^ k : Nat) / x =
          (-a) * (((N * 3 ^ k : Nat) : Real) / x) := by ring
      _ <= (-a) * ((3 : Real) ^ k * u) :=
        mul_le_mul_of_nonpos_left hscale (by linarith)
      _ = -a * (3 : Real) ^ k * u := by ring
  rw [tsum_ternaryPrimeTailMajorant_fiber]
  calc
    Real.exp (-a * (N * 3 ^ k : Nat) / x) *
        (∑ p ∈ ternaryPrimeShell N k, (p : Real)⁻¹) <=
      Real.exp (-a * (N * 3 ^ k : Nat) / x) *
        (shortPrimeMassConstant /
          Real.log (2 * ((N * 3 ^ k : Nat) : Real))) := by
      exact mul_le_mul_of_nonneg_left (ternaryPrimeShell_reciprocal_le N k hN)
        (Real.exp_nonneg _)
    _ <= Real.exp (-a * (N * 3 ^ k : Nat) / x) *
        (shortPrimeMassConstant / Real.log (2 * u * x)) := by
      exact mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _)
    _ <= Real.exp (-a * (3 : Real) ^ k * u) *
        (shortPrimeMassConstant / Real.log (2 * u * x)) := by
      exact mul_le_mul_of_nonneg_right hexp
        (div_nonneg shortPrimeMassConstant_nonneg hlogCut.le)
    _ = (shortPrimeMassConstant / Real.log (2 * u * x)) *
        Real.exp (-a * (3 : Real) ^ k * u) := by ring

/-- The full product majorant is summable. -/
theorem ternaryPrimeTailMajorant_summable {a x u : Real}
    (ha : 0 < a) (hx : 0 < x) (hu : 1 <= u) (hux : 2 <= u * x)
    {N : Nat} (hcut : u * x <= (N : Real)) :
    Summable (ternaryPrimeTailMajorant a x N) := by
  rw [summable_prod_of_nonneg (ternaryPrimeTailMajorant_nonneg a x N)]
  constructor
  · exact fun k => ternaryPrimeTailMajorant_fiber_summable a x N k
  · have hlogCut : 0 < Real.log (2 * u * x) := by
      apply Real.log_pos
      nlinarith
    have hdom : Summable (fun k : Nat =>
        (shortPrimeMassConstant / Real.log (2 * u * x)) *
          Real.exp (-a * (3 : Real) ^ k * u)) :=
      (summable_exp_ternary_shells ha hu).mul_left _
    apply hdom.of_nonneg_of_le
    · intro k
      exact tsum_nonneg fun p => ternaryPrimeTailMajorant_nonneg a x N (k, p)
    · intro k
      exact tsum_ternaryPrimeTailMajorant_fiber_le ha hx hux hcut k

/-- The total product majorant has the desired exponentially damped bound. -/
theorem tsum_ternaryPrimeTailMajorant_le {a x u : Real}
    (ha : 0 < a) (hx : 0 < x) (hu : 1 <= u) (hux : 2 <= u * x)
    {N : Nat} (hcut : u * x <= (N : Real)) :
    (∑' kp : Nat × Nat, ternaryPrimeTailMajorant a x N kp) <=
      (shortPrimeMassConstant / Real.log (2 * u * x)) *
        (Real.exp (-a * u) / (1 - Real.exp (-a))) := by
  have hmajorant := ternaryPrimeTailMajorant_summable ha hx hu hux hcut
  have hnonneg := ternaryPrimeTailMajorant_nonneg a x N
  have houter : Summable (fun k : Nat =>
      ∑' p : Nat, ternaryPrimeTailMajorant a x N (k, p)) :=
    ((summable_prod_of_nonneg hnonneg).mp hmajorant).2
  have hlogCut : 0 < Real.log (2 * u * x) := by
    apply Real.log_pos
    nlinarith
  have hdom : Summable (fun k : Nat =>
      (shortPrimeMassConstant / Real.log (2 * u * x)) *
        Real.exp (-a * (3 : Real) ^ k * u)) :=
    (summable_exp_ternary_shells ha hu).mul_left _
  rw [hmajorant.tsum_prod]
  calc
    (∑' k : Nat, ∑' p : Nat, ternaryPrimeTailMajorant a x N (k, p)) <=
        ∑' k : Nat, (shortPrimeMassConstant / Real.log (2 * u * x)) *
          Real.exp (-a * (3 : Real) ^ k * u) :=
      houter.tsum_le_tsum
        (fun k => tsum_ternaryPrimeTailMajorant_fiber_le ha hx hux hcut k) hdom
    _ = (shortPrimeMassConstant / Real.log (2 * u * x)) *
        (∑' k : Nat, Real.exp (-a * (3 : Real) ^ k * u)) := by
      rw [tsum_mul_left]
    _ <= (shortPrimeMassConstant / Real.log (2 * u * x)) *
        (Real.exp (-a * u) / (1 - Real.exp (-a))) := by
      exact mul_le_mul_of_nonneg_left (tsum_exp_ternary_shells_le ha hu)
        (div_nonneg shortPrimeMassConstant_nonneg hlogCut.le)

/-! ## Injecting the strict tail into the product majorant -/

/-- The strict prime tail is summable by comparison with a geometric
exponential series. -/
theorem strictPrimeTailTerm_summable {a x : Real} (ha : 0 < a) (hx : 0 < x)
    (N : Nat) : Summable (strictPrimeTailTerm a x N) := by
  have hrate : -a / x < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) hx
  have hgeometric : Summable (fun p : Nat => Real.exp (p * (-a / x))) :=
    Real.summable_exp_nat_mul_iff.mpr hrate
  apply hgeometric.of_nonneg_of_le
  · intro p
    simp only [strictPrimeTailTerm]
    split_ifs <;> positivity
  · intro p
    by_cases hp : Nat.Prime p ∧ N < p
    · have hpone : (1 : Real) <= p := by exact_mod_cast hp.1.one_lt.le
      simp only [strictPrimeTailTerm, hp]
      have hexponent : -a * (p : Real) / x = (p : Real) * (-a / x) := by ring
      rw [hexponent]
      exact div_le_self (Real.exp_nonneg _) hpone
    · simp [strictPrimeTailTerm, hp]
      positivity

/-- Each strict tail term is bounded by its selected product-shell term. -/
theorem strictPrimeTailTerm_le_majorant {a x : Real} (ha : 0 < a) (hx : 0 < x)
    {N : Nat} (hN : 0 < N) (p : Nat) :
    strictPrimeTailTerm a x N p <=
      ternaryPrimeTailMajorant a x N (ternaryShellIndex N p, p) := by
  by_cases hp : Nat.Prime p ∧ N < p
  · have hspec := ternaryShellIndex_spec hN hp.2
    have hmem : p ∈ ternaryPrimeShell N (ternaryShellIndex N p) :=
      mem_ternaryPrimeShell.mpr ⟨hp.1, hspec.1, hspec.2⟩
    simp only [strictPrimeTailTerm, hp, if_true, ternaryPrimeTailMajorant, hmem]
    have hcast : ((N * 3 ^ ternaryShellIndex N p : Nat) : Real) <= p := by
      exact_mod_cast hspec.1.le
    have hcoef : -a / x < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) hx
    have hexp : Real.exp (-a * p / x) <=
        Real.exp (-a * (N * 3 ^ ternaryShellIndex N p : Nat) / x) := by
      apply Real.exp_monotone
      calc
        -a * (p : Real) / x = (-a / x) * p := by ring
        _ <= (-a / x) * (N * 3 ^ ternaryShellIndex N p : Nat) :=
          mul_le_mul_of_nonpos_left hcast hcoef.le
        _ = -a * (N * 3 ^ ternaryShellIndex N p : Nat) / x := by ring
    simpa [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (by positivity))
  · simp only [strictPrimeTailTerm, hp, if_false]
    exact ternaryPrimeTailMajorant_nonneg a x N _

/-- The strict prime tail is bounded by the complete product majorant. -/
theorem tsum_strictPrimeTailTerm_le_majorant {a x u : Real}
    (ha : 0 < a) (hx : 0 < x) (hu : 1 <= u) (hux : 2 <= u * x)
    {N : Nat} (hcut : u * x <= (N : Real)) :
    (∑' p : Nat, strictPrimeTailTerm a x N p) <=
      ∑' kp : Nat × Nat, ternaryPrimeTailMajorant a x N kp := by
  have hN : 0 < N := by
    have : (0 : Real) < N := lt_of_lt_of_le (by linarith : (0 : Real) < u * x) hcut
    exact_mod_cast this
  have hstrict := strictPrimeTailTerm_summable ha hx N
  have hmajorant := ternaryPrimeTailMajorant_summable ha hx hu hux hcut
  let shellEmbedding : Nat -> Nat × Nat :=
    fun p => (ternaryShellIndex N p, p)
  have hinjective : Function.Injective shellEmbedding := by
    intro p q hpq
    exact congrArg Prod.snd hpq
  exact hstrict.tsum_le_tsum_of_inj shellEmbedding hinjective
    (fun kp _ => ternaryPrimeTailMajorant_nonneg a x N kp)
    (fun p => strictPrimeTailTerm_le_majorant ha hx hN p) hmajorant

/-! ## The ceiling endpoint and the complete tail -/

/-- The exact prime-tail summand appearing in the concrete analytic input. -/
def explicitPrimeTailTerm (a x u : Real) (p : Nat) : Real :=
  if Nat.Prime p ∧ u * x < p then Real.exp (-a * p / x) / p else 0

/-- The possible natural endpoint at `ceil (u*x)`. Primality is deliberately
discarded because this term is used only as a majorant. -/
def primeTailEndpointTerm (a x : Real) (N p : Nat) : Real :=
  if p = N then Real.exp (-a * N / x) / N else 0

/-- The exact prime-tail sequence is summable. -/
theorem explicitPrimeTailTerm_summable {a x u : Real}
    (ha : 0 < a) (hx : 0 < x) :
    Summable (explicitPrimeTailTerm a x u) := by
  have hrate : -a / x < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) hx
  have hgeometric : Summable (fun p : Nat => Real.exp (p * (-a / x))) :=
    Real.summable_exp_nat_mul_iff.mpr hrate
  apply hgeometric.of_nonneg_of_le
  · intro p
    simp only [explicitPrimeTailTerm]
    split_ifs <;> positivity
  · intro p
    by_cases hp : Nat.Prime p ∧ u * x < p
    · have hpone : (1 : Real) <= p := by exact_mod_cast hp.1.one_lt.le
      simp only [explicitPrimeTailTerm, hp]
      have hexponent : -a * (p : Real) / x = (p : Real) * (-a / x) := by ring
      rw [hexponent]
      exact div_le_self (Real.exp_nonneg _) hpone
    · simp [explicitPrimeTailTerm, hp]
      positivity

/-- The endpoint majorant has finite support. -/
theorem primeTailEndpointTerm_summable (a x : Real) (N : Nat) :
    Summable (primeTailEndpointTerm a x N) := by
  apply summable_of_hasFiniteSupport
  apply (Set.finite_singleton N).subset
  intro p hp
  by_contra hpN
  have hpin : p = N := by
    by_contra hpne
    simp [Function.mem_support, primeTailEndpointTerm, hpne] at hp
  exact hpN (by simp [hpin])

/-- The endpoint majorant sums to its unique possible nonzero value. -/
theorem tsum_primeTailEndpointTerm (a x : Real) (N : Nat) :
    (∑' p : Nat, primeTailEndpointTerm a x N p) =
      Real.exp (-a * N / x) / N := by
  rw [tsum_eq_single N]
  · simp [primeTailEndpointTerm]
  · intro p hp
    simp [primeTailEndpointTerm, hp]

/-- The exact tail is pointwise bounded by the possible ceiling endpoint plus
the strict tail above that endpoint. -/
theorem explicitPrimeTailTerm_le_endpoint_add_strict {a x u : Real}
    (p : Nat) :
    explicitPrimeTailTerm a x u p <=
      primeTailEndpointTerm a x (primeTailStart x u) p +
        strictPrimeTailTerm a x (primeTailStart x u) p := by
  by_cases hp : Nat.Prime p ∧ u * x < p
  · have hceil : primeTailStart x u <= p := by
      exact (Nat.ceil_le).2 hp.2.le
    rcases hceil.eq_or_lt with heq | hlt
    · subst p
      simp [explicitPrimeTailTerm, primeTailEndpointTerm,
        strictPrimeTailTerm, hp.1, hp.2]
    · have hpne : p ≠ primeTailStart x u := ne_of_gt hlt
      simp [explicitPrimeTailTerm, primeTailEndpointTerm,
        strictPrimeTailTerm, hp, hpne, hlt]
  · simp only [explicitPrimeTailTerm, hp, if_false]
    exact add_nonneg (by
      simp only [primeTailEndpointTerm]
      split_ifs <;> positivity) (by
      simp only [strictPrimeTailTerm]
      split_ifs <;> positivity)

/-- The possible ceiling endpoint has the required logarithmic scale. -/
theorem tsum_primeTailEndpointTerm_le {a x u : Real}
    (ha : 0 < a) (hx : 0 < x) (hux : 2 <= u * x) :
    (∑' p : Nat,
      primeTailEndpointTerm a x (primeTailStart x u) p) <=
      2 * Real.exp (-a * u) / Real.log (2 * u * x) := by
  let N : Nat := primeTailStart x u
  have hcut : u * x <= (N : Real) := cutoff_le_primeTailStart x u
  have hN : 0 < (N : Real) := by
    exact lt_of_lt_of_le (by linarith : (0 : Real) < u * x) hcut
  have hlog : 0 < Real.log (2 * u * x) := by
    apply Real.log_pos
    nlinarith
  have hlogUpper : Real.log (2 * u * x) <= 2 * (N : Real) := by
    calc
      Real.log (2 * u * x) <= 2 * u * x - 1 :=
        Real.log_le_sub_one_of_pos (by nlinarith)
      _ <= 2 * (N : Real) := by nlinarith
  have hinv : (N : Real)⁻¹ <= 2 / Real.log (2 * u * x) := by
    apply (le_div_iff₀ hlog).2
    apply (inv_mul_le_iff₀ hN).2
    nlinarith
  have hscale : u <= (N : Real) / x := by
    exact (le_div_iff₀ hx).2 (by simpa [mul_comm] using hcut)
  have hexp : Real.exp (-a * (N : Real) / x) <= Real.exp (-a * u) := by
    apply Real.exp_monotone
    calc
      -a * (N : Real) / x = (-a) * ((N : Real) / x) := by ring
      _ <= (-a) * u := mul_le_mul_of_nonpos_left hscale (by linarith)
      _ = -a * u := by ring
  rw [tsum_primeTailEndpointTerm]
  calc
    Real.exp (-a * (N : Real) / x) / N =
        Real.exp (-a * (N : Real) / x) * (N : Real)⁻¹ := by
      rw [div_eq_mul_inv]
    _ <= Real.exp (-a * u) * (2 / Real.log (2 * u * x)) := by
      exact mul_le_mul hexp hinv (inv_nonneg.mpr hN.le) (Real.exp_nonneg _)
    _ = 2 * Real.exp (-a * u) / Real.log (2 * u * x) := by ring

/-- The strict tail above `ceil (u*x)` has the explicit ternary-shell bound. -/
theorem tsum_strictPrimeTailTerm_le {a x u : Real}
    (ha : 0 < a) (hx : 0 < x) (hu : 1 <= u) (hux : 2 <= u * x) :
    (∑' p : Nat, strictPrimeTailTerm a x (primeTailStart x u) p) <=
      (shortPrimeMassConstant / Real.log (2 * u * x)) *
        (Real.exp (-a * u) / (1 - Real.exp (-a))) := by
  have hcut := cutoff_le_primeTailStart x u
  exact (tsum_strictPrimeTailTerm_le_majorant ha hx hu hux hcut).trans
    (tsum_ternaryPrimeTailMajorant_le ha hx hu hux hcut)

/-- The exact exponentially damped reciprocal-prime tail estimate required by
`ConcretePrimeAnalyticInputs`. -/
theorem explicit_prime_tail_bound (a x u : Real)
    (ha : 0 < a) (hx : 0 < x) (hu : 1 <= u) (hux : 2 <= u * x) :
    (∑' p : Nat, if Nat.Prime p ∧ u * x < p then
      Real.exp (-a * p / x) / p else 0) <=
      explicitPrimeTailConstant a * Real.exp (-a * u) /
        Real.log (2 * u * x) := by
  have htail := explicitPrimeTailTerm_summable (u := u) ha hx
  have hendpoint := primeTailEndpointTerm_summable a x (primeTailStart x u)
  have hstrict := strictPrimeTailTerm_summable ha hx (primeTailStart x u)
  have hsum : Summable (fun p : Nat =>
      primeTailEndpointTerm a x (primeTailStart x u) p +
        strictPrimeTailTerm a x (primeTailStart x u) p) :=
    hendpoint.add hstrict
  have hsplit :
      (∑' p : Nat, explicitPrimeTailTerm a x u p) <=
        (∑' p : Nat, primeTailEndpointTerm a x (primeTailStart x u) p) +
          (∑' p : Nat, strictPrimeTailTerm a x (primeTailStart x u) p) := by
    rw [<- hendpoint.tsum_add hstrict]
    exact htail.tsum_le_tsum
      explicitPrimeTailTerm_le_endpoint_add_strict hsum
  have hendpointBound := tsum_primeTailEndpointTerm_le ha hx hux
  have hstrictBound := tsum_strictPrimeTailTerm_le ha hx hu hux
  change (∑' p : Nat, explicitPrimeTailTerm a x u p) <= _
  calc
    (∑' p : Nat, explicitPrimeTailTerm a x u p) <=
        (∑' p : Nat, primeTailEndpointTerm a x (primeTailStart x u) p) +
          (∑' p : Nat, strictPrimeTailTerm a x (primeTailStart x u) p) := hsplit
    _ <= 2 * Real.exp (-a * u) / Real.log (2 * u * x) +
        (shortPrimeMassConstant / Real.log (2 * u * x)) *
          (Real.exp (-a * u) / (1 - Real.exp (-a))) :=
      add_le_add hendpointBound hstrictBound
    _ = explicitPrimeTailConstant a * Real.exp (-a * u) /
        Real.log (2 * u * x) := by
      rw [explicitPrimeTailConstant, if_pos ha]
      ring

/-! ## Final reduced concrete analytic interface -/

/-- The genuinely remaining analytic inputs after both prime-tail estimates
have been proved. Only the product and logarithmic-sum estimates remain. -/
structure ReducedConcretePrimeAnalyticInputs where
  cLower : Real
  cUpper : Real
  H : Real
  cLower_pos : 0 < cLower
  cUpper_nonneg : 0 <= cUpper
  H_nonneg : 0 <= H
  C_lower : forall x, 3 / 2 <= x ->
    cLower / Real.log (2 * x) <= realFrontierPrimeC x
  C_upper : forall x, 3 / 2 <= x ->
    realFrontierPrimeC x <= cUpper / Real.log (2 * x)
  S_error : forall x, 3 / 2 <= x ->
    |Real.log x - realFrontierPrimeS x| <= H

namespace ReducedConcretePrimeAnalyticInputs

/-- Fill the intermediate reduced interface with the proved exponentially
damped tail and its explicit nonnegative coefficient. -/
def toShortPrimeReducedAnalyticInputs
    (inputs : ReducedConcretePrimeAnalyticInputs) :
    ShortPrimeReducedAnalyticInputs where
  cLower := inputs.cLower
  cUpper := inputs.cUpper
  H := inputs.H
  tailConstant := explicitPrimeTailConstant
  cLower_pos := inputs.cLower_pos
  cUpper_nonneg := inputs.cUpper_nonneg
  H_nonneg := inputs.H_nonneg
  tailConstant_nonneg := explicitPrimeTailConstant_nonneg
  C_lower := inputs.C_lower
  C_upper := inputs.C_upper
  S_error := inputs.S_error
  prime_tail_bound := explicit_prime_tail_bound

/-- Fill the original concrete interface with both proved prime-tail
estimates. -/
def toConcretePrimeAnalyticInputs
    (inputs : ReducedConcretePrimeAnalyticInputs) :
    ConcretePrimeAnalyticInputs :=
  inputs.toShortPrimeReducedAnalyticInputs.toConcretePrimeAnalyticInputs

/-- Construct the prime-estimate package directly from only the remaining
product and logarithmic-sum estimates. -/
def toPrimeEstimatePackage
    (inputs : ReducedConcretePrimeAnalyticInputs) : PrimeEstimatePackage :=
  inputs.toConcretePrimeAnalyticInputs.toPrimeEstimatePackage

/-- The final reduced package agrees with the finite prime functions. -/
theorem toPrimeEstimatePackage_matches
    (inputs : ReducedConcretePrimeAnalyticInputs) :
    inputs.toPrimeEstimatePackage.MatchesFinitePrimeFunctions := by
  exact inputs.toConcretePrimeAnalyticInputs.toPrimeEstimatePackage_matches

/-- Bundle the final reduced package with finite-function agreement. -/
def realization (inputs : ReducedConcretePrimeAnalyticInputs) :
    MatchedPrimeEstimatePackage :=
  inputs.toConcretePrimeAnalyticInputs.realization

/-- The bundled final reduced realization exposes its agreement proof. -/
theorem realization_matches (inputs : ReducedConcretePrimeAnalyticInputs) :
    inputs.realization.estimate.MatchesFinitePrimeFunctions :=
  inputs.realization.agreement

end ReducedConcretePrimeAnalyticInputs

end

end LeanProofs.E469.Main
