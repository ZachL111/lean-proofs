-- Ported from ZachL111/erdos469-preprint at commit 7cbf74e, file formal/Erdos469/PowerfulSummation.lean
-- (Lean 4.31.0 / Mathlib v4.31.0), to Lean 4.33.1 / Mathlib v4.33.1. Namespace Erdos469 renamed to
-- LeanProofs.E469.Main; statements and definitions unchanged. Proof changes are marked `-- port:` in the files.
import LeanProofs.E469.Main.RootSummation
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Powerful-number Dirichlet series

This module proves the classical square-times-cube representation of every
nonzero powerful number. It then embeds the powerful numbers into pairs of
natural numbers and compares their Dirichlet series with a product of two
ordinary p-series.
-/

namespace LeanProofs.E469.Main

noncomputable section

/-- The square base in the square-times-cube representation. For an odd
exponent `e`, one copy is reserved for the cube base. -/
def powerfulSquareBase (n : Nat) : Nat :=
  n.factorization.prod fun p e => p ^ (e / 2 - e % 2)

/-- The cube base in the square-times-cube representation. -/
def powerfulCubeBase (n : Nat) : Nat :=
  n.factorization.prod fun p e => p ^ (e % 2)

private theorem powerful_exponent_split {e : Nat} (he : 2 ≤ e) :
    (e / 2 - e % 2) * 2 + (e % 2) * 3 = e := by
  omega

/-- Every nonzero powerful number is a square times a cube. -/
theorem powerful_square_mul_cube {n : Nat} (hpowerful : Powerful n)
    (hn : n ≠ 0) :
    powerfulSquareBase n ^ 2 * powerfulCubeBase n ^ 3 = n := by
  calc
    powerfulSquareBase n ^ 2 * powerfulCubeBase n ^ 3 =
        n.factorization.prod (fun p e => p ^ e) := by
      simp only [powerfulSquareBase, powerfulCubeBase, Finsupp.prod]
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      exact powerful_exponent_split (hpowerful p hp)
    _ = n := Nat.prod_factorization_pow_eq_self hn

/-- The set of nonzero powerful natural numbers. -/
def nonzeroPowerfulSet : Set Nat := {n | Powerful n ∧ n ≠ 0}

/-- The subtype on which the square-times-cube encoding is injective. -/
def NonzeroPowerful : Type := nonzeroPowerfulSet

/-- The square-times-cube encoding of a nonzero powerful number. -/
def powerfulPair (n : NonzeroPowerful) : Nat × Nat :=
  (powerfulSquareBase n.1, powerfulCubeBase n.1)

/-- The square-times-cube encoding is injective because its two coordinates
reconstruct the original number. -/
theorem powerfulPair_injective : Function.Injective powerfulPair := by
  intro m n hmn
  apply Subtype.ext
  have hm := powerful_square_mul_cube m.2.1 m.2.2
  have hn := powerful_square_mul_cube n.2.1 n.2.2
  have hsquare : powerfulSquareBase m.1 = powerfulSquareBase n.1 :=
    congrArg Prod.fst hmn
  have hcube : powerfulCubeBase m.1 = powerfulCubeBase n.1 :=
    congrArg Prod.snd hmn
  calc
    m.1 = powerfulSquareBase m.1 ^ 2 * powerfulCubeBase m.1 ^ 3 := hm.symm
    _ = powerfulSquareBase n.1 ^ 2 * powerfulCubeBase n.1 ^ 3 := by
      rw [hsquare, hcube]
    _ = n.1 := hn

/-- The pair kernel used to majorize the powerful-number Dirichlet series. -/
def powerfulPairWeight (s : Real) (pair : Nat × Nat) : Real :=
  (pair.1 : Real) ^ (-2 * s) * (pair.2 : Real) ^ (-3 * s)

/-- The pair kernel is summable for every `s > 1/2`. -/
theorem powerfulPairWeight_summable {s : Real} (hs : 1 / 2 < s) :
    Summable (powerfulPairWeight s) := by
  have hsquare : Summable (fun n : Nat => (n : Real) ^ (-2 * s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hcube : Summable (fun n : Nat => (n : Real) ^ (-3 * s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact hsquare.mul_of_nonneg hcube (fun _ => Real.rpow_nonneg (by positivity) _)
    (fun _ => Real.rpow_nonneg (by positivity) _)

/-- On an encoded powerful number, the pair kernel is exactly its Dirichlet
weight. -/
theorem powerfulPairWeight_pair {s : Real} (n : NonzeroPowerful) :
    powerfulPairWeight s (powerfulPair n) = (n.1 : Real) ^ (-s) := by
  have hrepr := powerful_square_mul_cube n.2.1 n.2.2
  have hsquare : 0 ≤ (powerfulSquareBase n.1 : Real) := by positivity
  have hcube : 0 ≤ (powerfulCubeBase n.1 : Real) := by positivity
  have hcast :
      (n.1 : Real) =
        (powerfulSquareBase n.1 : Real) ^ 2 *
          (powerfulCubeBase n.1 : Real) ^ 3 := by
    exact_mod_cast hrepr.symm
  rw [hcast, Real.mul_rpow (pow_nonneg hsquare 2) (pow_nonneg hcube 3)]
  simp only [powerfulPairWeight, powerfulPair]
  rw [← Real.rpow_natCast (powerfulSquareBase n.1) 2,
    ← Real.rpow_natCast (powerfulCubeBase n.1) 3]
  rw [← Real.rpow_mul hsquare, ← Real.rpow_mul hcube]
  ring_nf

/-- Equation (9.3): the Dirichlet series of powerful numbers converges for
every real exponent strictly greater than one half. -/
theorem powerfulDirichletWeight_summable {s : Real} (hs : 1 / 2 < s) :
    Summable (powerfulDirichletWeight s) := by
  have hencoded : Summable
      (fun n : NonzeroPowerful => powerfulPairWeight s (powerfulPair n)) :=
    (powerfulPairWeight_summable hs).comp_injective powerfulPair_injective
  have hsubtype : Summable (fun n : NonzeroPowerful => (n.1 : Real) ^ (-s)) :=
    hencoded.congr (fun n => powerfulPairWeight_pair n)
  have hindicator : Summable
      (nonzeroPowerfulSet.indicator fun n : Nat => (n : Real) ^ (-s)) := by
    rw [← summable_subtype_iff_indicator]
    exact hsubtype.congr (fun _ => rfl)
  apply hindicator.congr
  intro n
  by_cases hpowerful : Powerful n
  · by_cases hn : n = 0
    · subst n
      simp [nonzeroPowerfulSet, powerfulDirichletWeight, hpowerful,
        Real.zero_rpow (by linarith : -s ≠ 0)]
    · simp [nonzeroPowerfulSet, powerfulDirichletWeight, hpowerful, hn]
  · simp [nonzeroPowerfulSet, powerfulDirichletWeight, hpowerful]

/-- The first reciprocal logarithmic moment is bounded by the powerful
Dirichlet weight at exponent `3/4`. -/
theorem powerfulLogMoment_one_le (n : Nat) :
    powerfulLogMoment 1 n ≤ 5 * powerfulDirichletWeight (3 / 4) n := by
  by_cases hpowerful : Powerful n
  · by_cases hn : n = 0
    · subst n
      simp [powerfulLogMoment, powerfulDirichletWeight, hpowerful,
        Real.zero_rpow (by norm_num : (-(3 / 4 : Real)) ≠ 0)]
    · have hnpos : 0 < (n : Real) := by positivity
      have hnnonneg : 0 ≤ (n : Real) := hnpos.le
      have hone : (1 : Real) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      have hquarter : (0 : Real) < 1 / 4 := by norm_num
      have hlog := Real.log_le_rpow_div hnnonneg hquarter
      have honePower : (1 : Real) ≤ (n : Real) ^ (1 / 4 : Real) :=
        Real.one_le_rpow hone hquarter.le
      have hnumerator :
          1 + Real.log (n : Real) ≤ 5 * (n : Real) ^ (1 / 4 : Real) := by
        calc
          1 + Real.log (n : Real) ≤
              1 + (n : Real) ^ (1 / 4 : Real) / (1 / 4 : Real) :=
            by simpa [add_comm] using add_le_add_left hlog 1
          _ = 1 + 4 * (n : Real) ^ (1 / 4 : Real) := by ring
          _ ≤ 5 * (n : Real) ^ (1 / 4 : Real) := by linarith
      have hrpowQuotient :
          (n : Real) ^ (1 / 4 : Real) / (n : Real) =
            (n : Real) ^ (-(3 / 4 : Real)) := by
        rw [← Real.rpow_sub_one hnpos.ne']
        congr 1
        norm_num
      simp only [powerfulLogMoment, powerfulDirichletWeight, if_pos hpowerful,
        pow_one]
      calc
        (1 + Real.log (n : Real)) / (n : Real) ≤
            (5 * (n : Real) ^ (1 / 4 : Real)) / (n : Real) :=
          div_le_div_of_nonneg_right hnumerator hnnonneg
        _ = 5 * ((n : Real) ^ (1 / 4 : Real) / (n : Real)) := by ring
        _ = 5 * (n : Real) ^ (-(3 / 4 : Real)) := by rw [hrpowQuotient]
  · simp [powerfulLogMoment, powerfulDirichletWeight, hpowerful]

/-- Powerful numbers have a summable first reciprocal logarithmic moment. -/
theorem powerfulLogMoment_one_summable : Summable (powerfulLogMoment 1) :=
  powerfulLogMoment_summable_of_comparison 1 (3 / 4) 5
    (powerfulDirichletWeight_summable (by norm_num))
    powerfulLogMoment_one_le

end

end LeanProofs.E469.Main
