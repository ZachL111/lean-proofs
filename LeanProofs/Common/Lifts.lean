import LeanProofs.Common.APFree
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient

/-!
# Digit lifts: the shared definitions of the Rankin framework (lengths 5 to 64)

Definitions of `periodic-lifts` Section 2 (erdos-142 commit 1d79401, `periodic-lifts/main.tex`, lines 146-175)
and Section 3 (lines 253-258), in the generality used by `paired-quadratic-lifts`, `symmetric-quadratic-lift`,
`tier-four-lifts`, `higher-k-lifts` and `tier-six-lifts` (each of which refers to "admissible in the sense of
periodic-lifts, Section 2" and to its Proposition 3).

* `DegLE k D x`: the length-`k` sequence `x 0, …, x (k-1)` has degree at most `D`, i.e. its `(D+1)`-st forward
  differences vanish ("A sequence has degree at most D if its (D+1)-st differences vanish", line 150). Repeated
  values are allowed. `CircleDegLE`: the same condition modulo one, for real representatives of circle points.
* `rkD k D H` = `r_{k,D}(H)`: the largest size of a subset of `[0,H) ∩ ℤ` in which every length-`k` sequence of
  degree at most `D` is constant (line 154). `rkD k 1 = r k` (in `LiftsSanity.lean`).
* `Lifts k D M C`: the lifting criterion for a class `C` of columns: in every array whose `k` columns lie in `C`
  and whose rows have circle degree `≤ D`, the rows of `{M x}` have real degree `≤ D` (line 166).
* `AdmissibleWith k D M ρ` / `Admissible k D ρ`: admissible alphabet density (lines 158-169), one digit per
  coordinate, exactly as in periodic-lifts.
* `BlockAdmissibleWith k D g M ρ`: the block form used by paired-quadratic-lifts (`g = 2`) and
  symmetric-quadratic-lift (`g = B`): a set of `g`-digit blocks, a union of boundedly many boxes, of volume at
  least `ρ^g - O(1/d)`. With `g = 1` it is the same notion up to `ℝ ≃ (Fin 1 → ℝ)`.
* `TerminalBound k D γ`: `r_{k,D}(H) ≥ H^{1-γ-o(1)}`.
* `rankinCoeff n γ ρ = n (2^{n-1} γ ∏_{j ≤ n-2} lg(1/ρ_{2^j}))^{1/n}` (eq. (coefficient), line 91), where
  `ρ j` stands for `ρ_{2^j}`.
* `Ar r = ∑_{p ≤ r} φ(p)`, `KDr D r = 2D + 1 + (D+1)(A_r - 1)`, `Mr D r = lcm(1..r)^D` (lines 253-258).
-/

namespace LeanProofs

open Finset

/-! ### Degree of a finite sequence -/

/-- The length-`k` sequence `x 0, …, x (k-1)` has degree at most `D`: every `(D+1)`-st forward difference
`Δ^{D+1} x (i)` that involves only positions `< k` (that is, `i + D + 1 < k`) vanishes. Over `ℝ` this is
agreement with a real polynomial of degree `≤ D` (`degLE_iff_exists_poly` in `LiftsPoly.lean`). -/
def DegLE {G : Type*} [AddCommGroup G] (k D : ℕ) (x : ℕ → G) : Prop :=
  ∀ i : ℕ, i + D + 1 < k → (fwdDiff 1)^[D + 1] x i = 0

/-- The circle sequence with real representatives `x 0, …, x (k-1)` has degree at most `D` on the circle
`ℝ/ℤ`: its `(D+1)`-st differences are integers. -/
def CircleDegLE (k D : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i + D + 1 < k → ∃ z : ℤ, (fwdDiff 1)^[D + 1] x i = z

/-- `S` contains no nonconstant length-`k` sequence of degree at most `D` (repeated terms allowed). -/
def DegFree (k D : ℕ) (S : Set ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ i < k, a i ∈ S) → DegLE k D (fun i => (a i : ℤ)) → ∀ i < k, a i = a 0

/-- `r_{k,D}(H)`: the largest size of a subset of `[0, H) ∩ ℤ` in which every length-`k` sequence of degree at
most `D` is constant. -/
noncomputable def rkD (k D H : ℕ) : ℕ :=
  sSup {c | ∃ S : Finset ℕ, S ⊆ Finset.range H ∧ DegFree k D (S : Set ℕ) ∧ S.card = c}

/-- `‖y‖_𝕋`, the distance from `y` to the nearest integer. -/
noncomputable def circNorm (y : ℝ) : ℝ := |y - round y|

/-! ### The lifting criterion and admissible densities -/

/-- The lifting criterion for a set `C` of columns indexed by `ι` (the rows of the array): whenever the `k`
columns `x 0, …, x (k-1)` all lie in `C` and every row `i ↦ x i j` has circle degree at most `D`, every row
`i ↦ {M x i j}` has real degree at most `D`. -/
def Lifts (k D M : ℕ) {ι : Type*} (C : Set (ι → ℝ)) : Prop :=
  ∀ x : ℕ → ι → ℝ, (∀ i < k, x i ∈ C) → (∀ j, CircleDegLE k D (fun i => x i j)) →
    ∀ j, DegLE k D (fun i => Int.fract ((M : ℝ) * x i j))

/-- `X ⊆ ℝ` is a union of at most `m` intervals (an interval is an order-connected set, of any kind). -/
def IsIntervalUnion (m : ℕ) (X : Set ℝ) : Prop :=
  ∃ I : Fin m → Set ℝ, (∀ l, (I l).OrdConnected) ∧ X = ⋃ l, I l

/-- `ρ` is admissible at `(k, D)` with lift modulus `M` (periodic-lifts, Section 2): `k > 2D`, `ρ > 0`,
`M ≥ 1`, and there are a bound `m` on the number of intervals and constants `c, e` such that for all
sufficiently large `d` there are
* a set `X_d ⊆ [0,1)`, a union of at most `m` intervals, of measure at least `ρ - c/d`, and
* a partition of `X_d^d` into at most `c d^e + 1` classes (labels `≤ c d^e`) such that every class satisfies the
  lifting criterion `Lifts k D M` (columns are the points of `X_d^d`, rows the `d` coordinates).
`M`, `m`, `c`, `e` do not depend on `d`. -/
def AdmissibleWith (k D M : ℕ) (ρ : ℝ) : Prop :=
  2 * D < k ∧ 0 < ρ ∧ 0 < M ∧
  ∃ (m : ℕ) (c e : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
    ∃ X : Set ℝ, X ⊆ Set.Ico 0 1 ∧ IsIntervalUnion m X ∧
      ρ - c / d ≤ (MeasureTheory.volume X).toReal ∧
      ∃ cls : (Fin d → ℝ) → ℕ, (∀ x : Fin d → ℝ, (∀ j, x j ∈ X) → (cls x : ℝ) ≤ c * (d : ℝ) ^ e) ∧
        ∀ l : ℕ, Lifts k D M {x : Fin d → ℝ | (∀ j, x j ∈ X) ∧ cls x = l}

/-- `ρ` is admissible at `(k, D)` (periodic-lifts, Section 2): admissible with some lift modulus. -/
def Admissible (k D : ℕ) (ρ : ℝ) : Prop := ∃ M : ℕ, AdmissibleWith k D M ρ

/-- `X ⊆ ℝ^g` is a union of at most `m` boxes (products of intervals). -/
def IsBoxUnion (g m : ℕ) (X : Set (Fin g → ℝ)) : Prop :=
  ∃ I : Fin m → Fin g → Set ℝ, (∀ l t, (I l t).OrdConnected) ∧ X = ⋃ l, Set.univ.pi (I l)

/-- Block form of admissibility (digits taken in blocks of `g`, as in paired-quadratic-lifts with `g = 2` and
symmetric-quadratic-lift with `g = B`): `k > 2D`, `ρ > 0`, `M ≥ 1`, `g ≥ 1`, and constants `m, c, e` such that for
every number `b` of blocks with `d = g b` large there are a set `X ⊆ [0,1)^g`, a union of at most `m` boxes, of
volume at least `ρ^g - c/d`, and a labelling of the columns `x : Fin b × Fin g → ℝ` whose `b` blocks lie in `X`,
with labels `≤ c d^e`, each class satisfying the lifting criterion. -/
def BlockAdmissibleWith (k D g M : ℕ) (ρ : ℝ) : Prop :=
  2 * D < k ∧ 0 < ρ ∧ 0 < M ∧ 0 < g ∧
  ∃ (m : ℕ) (c e : ℝ) (d₀ : ℕ), ∀ b : ℕ, d₀ ≤ g * b →
    ∃ X : Set (Fin g → ℝ), X ⊆ Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1) ∧ IsBoxUnion g m X ∧
      ρ ^ g - c / ((g * b : ℕ) : ℝ) ≤ (MeasureTheory.volume X).toReal ∧
      ∃ cls : (Fin b × Fin g → ℝ) → ℕ,
        (∀ x : Fin b × Fin g → ℝ, (∀ β, (fun t => x (β, t)) ∈ X) →
          (cls x : ℝ) ≤ c * ((g * b : ℕ) : ℝ) ^ e) ∧
        ∀ l : ℕ, Lifts k D M {x : Fin b × Fin g → ℝ | (∀ β, (fun t => x (β, t)) ∈ X) ∧ cls x = l}

/-- `r_{k,D}(H) ≥ H^{1-γ-o(1)}` as `H → ∞`, with the `o(1)` made explicit. -/
def TerminalBound (k D : ℕ) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → (H : ℝ) ^ (1 - γ - ε) ≤ (rkD k D H : ℝ)

/-- The Rankin coefficient `C = n (2^{n-1} γ ∏_{j=0}^{n-2} lg(1/ρ_{2^j}))^{1/n}`; here `ρ j` is `ρ_{2^j}`. -/
noncomputable def rankinCoeff (n : ℕ) (γ : ℝ) (ρ : ℕ → ℝ) : ℝ :=
  n * ((2 : ℝ) ^ (n - 1) * γ * ∏ j ∈ Finset.range (n - 1), Real.logb 2 (1 / ρ j)) ^ (1 / (n : ℝ))

/-! ### The constants of periodic-lifts Section 3 -/

/-- `A_r = ∑_{p=1}^r φ(p)`, the number of roots of unity of order at most `r`. -/
def Ar (r : ℕ) : ℕ := ∑ p ∈ Finset.Icc 1 r, p.totient

/-- `K(D, r) = 2D + 1 + (D+1)(A_r - 1)`. -/
def KDr (D r : ℕ) : ℕ := 2 * D + 1 + (D + 1) * (Ar r - 1)

/-- `M_r = lcm(1, …, r)^D` (it depends on `D` as well). -/
def Mr (D r : ℕ) : ℕ := ((Finset.Icc 1 r).lcm id) ^ D

/-! ### Basic facts about `rkD` -/

theorem bddAbove_rkD (k D H : ℕ) :
    BddAbove {c | ∃ S : Finset ℕ, S ⊆ Finset.range H ∧ DegFree k D (S : Set ℕ) ∧ S.card = c} := by
  refine ⟨H, ?_⟩
  rintro c ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem degFree_empty (k D : ℕ) : DegFree k D (∅ : Set ℕ) := by
  intro a ha _ i hi
  exact absurd (ha i hi) (Set.notMem_empty _)

theorem card_le_rkD {k D H : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range H)
    (hf : DegFree k D (S : Set ℕ)) : S.card ≤ rkD k D H :=
  le_csSup (bddAbove_rkD k D H) ⟨S, hS, hf, rfl⟩

theorem exists_card_eq_rkD (k D H : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range H ∧ DegFree k D (S : Set ℕ) ∧ S.card = rkD k D H := by
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem
    (s := {c | ∃ S : Finset ℕ, S ⊆ Finset.range H ∧ DegFree k D (S : Set ℕ) ∧ S.card = c})
    ⟨0, ∅, Finset.empty_subset _, by simpa using degFree_empty k D, rfl⟩ (bddAbove_rkD k D H)
  exact ⟨S, hS, hf, h⟩

theorem rkD_le (k D H : ℕ) : rkD k D H ≤ H := by
  obtain ⟨S, hS, -, h⟩ := exists_card_eq_rkD k D H
  rw [← h]; simpa using Finset.card_le_card hS

theorem rkD_mono {k D H H' : ℕ} (h : H ≤ H') : rkD k D H ≤ rkD k D H' := by
  obtain ⟨S, hS, hf, hc⟩ := exists_card_eq_rkD k D H
  rw [← hc]
  exact card_le_rkD (hS.trans (Finset.range_subset_range.2 h)) hf

/-- A singleton is free, so `r_{k,D}(H) ≥ 1` for `H ≥ 1`. -/
theorem one_le_rkD {k D H : ℕ} (hH : 1 ≤ H) : 1 ≤ rkD k D H := by
  have : DegFree k D (({0} : Finset ℕ) : Set ℕ) := by
    intro a ha _ i hi
    have h1 := ha i hi
    have h2 := ha 0 (by omega)
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h1 h2
    rw [h1, h2]
  simpa using card_le_rkD (k := k) (D := D) (H := H) (S := {0})
    (by intro x hx; simp at hx; simp [hx]; omega) this

end LeanProofs
