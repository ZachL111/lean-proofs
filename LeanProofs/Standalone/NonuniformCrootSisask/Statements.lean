import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.Basic

/-!
# Statements: Optimal exponent-1 L^(2p) Croot-Sisask almost-periodicity (nonuniform-croot-sisask)

Paper: `sources/nonuniform-croot-sisask/nonuniform-croot-sisask.tex` (Z. J. Lewis, December 2026).
Only definitions and closed `Prop` statements live here.

Conventions of the paper (Section 1.1, lines 155-212 of the source). `G` is a finite abelian group of order
`N`, `n = log₂ N` (a real number), `f̂(ξ) = ∑ₓ f(x) conj(ξ(x))` for characters `ξ`, `(f * g)(x) =
∑_y f(y) g(x - y)`, `⟨f, g⟩ = ∑ₓ f(x) conj(g(x))`. For a real unit vector `h ≥ 0`,
`ρ_h(ξ) = |ĥ(ξ)|² / N`. For a probability distribution `Q`, `D(Q) = ∑_{x ∈ supp Q} Q(x) log₂(N Q(x))`.
`h₂(β) = -β log₂ β - (1-β) log₂(1-β)` with `0 log₂ 0 = 0`. `Q` is symmetric PSD if `Q(-x) = Q(x)` and
`Q̂(ξ) ≥ 0` for every character `ξ`. Characters are Mathlib's `AddChar G ℂ`; the trivial character, written
`0` in the paper's additive notation for `Ĝ`, is Mathlib's `0 : AddChar G ℂ`.

Groups are quantified in `Type` (universe 0); every finite group is isomorphic to one there.
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- `Q` is a probability distribution on `G`. -/
def IsProbDist (Q : G → ℝ) : Prop := (∀ x, 0 ≤ Q x) ∧ ∑ x, Q x = 1

/-- Fourier transform `f̂(ξ) = ∑ₓ f(x) conj(ξ(x))` of a real function. -/
noncomputable def fourier (f : G → ℝ) (ξ : AddChar G ℂ) : ℂ :=
  ∑ x, (f x : ℂ) * (starRingEnd ℂ) (ξ x)

/-- Symmetric positive semidefinite: `Q(-x) = Q(x)` and `Q̂(ξ)` is a nonnegative real for every `ξ`. -/
def IsSymmPSD (Q : G → ℝ) : Prop :=
  (∀ x, Q (-x) = Q x) ∧ ∀ ξ : AddChar G ℂ, (fourier Q ξ).im = 0 ∧ 0 ≤ (fourier Q ξ).re

/-- Convolution `(f * g)(x) = ∑_y f(y) g(x - y)`. -/
def conv (f g : G → ℝ) (x : G) : ℝ := ∑ y, f y * g (x - y)

/-- The correlation `r_Q = ⟨h, Q * h⟩` (real functions). -/
def corr (Q h : G → ℝ) : ℝ := ∑ x, h x * conv Q h x

/-- Spectral probability `ρ_h(ξ) = |ĥ(ξ)|² / N`. -/
noncomputable def specProb (h : G → ℝ) (ξ : AddChar G ℂ) : ℝ :=
  Complex.normSq (fourier h ξ) / (Fintype.card G : ℝ)

/-- Entropy deficiency `D(Q) = ∑_{x ∈ supp Q} Q(x) log₂(N Q(x))`. -/
noncomputable def deficiency (Q : G → ℝ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => Q x ≠ 0), Q x * Real.logb 2 ((Fintype.card G : ℝ) * Q x)

/-- Binary entropy in bits, `h₂(β) = -β log₂ β - (1-β) log₂(1-β)` (with `Real.logb 2 0 = 0`). -/
noncomputable def h2 (β : ℝ) : ℝ := -β * Real.logb 2 β - (1 - β) * Real.logb 2 (1 - β)

/-- The distribution `Q_ε = (1 - ε) U_G + ε δ_0`. -/
noncomputable def Qeps [DecidableEq G] (ε : ℝ) (x : G) : ℝ :=
  (1 - ε) / (Fintype.card G : ℝ) + if x = 0 then ε else 0

/-- Theorem 5 (thm:sharpness, source line 1276). For every finite abelian group of order `N = 2^n ≥ 2`,
nonempty `A ⊆ G`, unit `h ≥ 0` supported on `A` and `ε ∈ (0,1]`: `Q_ε` is a symmetric PSD probability
distribution, `r_{Q_ε} = (1-ε) ρ_h(0) + ε ≥ ε ≥ D(Q_ε)/n`, and `ε n - h₂(ε) ≤ D(Q_ε) ≤ ε n`. -/
def Theorem_5 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    2 ≤ Fintype.card G →
    ∀ (A : Finset G), A.Nonempty →
    ∀ (h : G → ℝ), (∀ x, 0 ≤ h x) → (∀ x, x ∉ A → h x = 0) → ∑ x, h x ^ 2 = 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let n : ℝ := Real.logb 2 (Fintype.card G)
      IsProbDist (Qeps (G := G) ε) ∧ IsSymmPSD (Qeps (G := G) ε) ∧
      corr (Qeps (G := G) ε) h = (1 - ε) * specProb h 0 + ε ∧
      ε ≤ (1 - ε) * specProb h 0 + ε ∧
      deficiency (Qeps (G := G) ε) / n ≤ ε ∧
      ε * n - h2 ε ≤ deficiency (Qeps (G := G) ε) ∧
      deficiency (Qeps (G := G) ε) ≤ ε * n

end LeanProofs.Standalone.NonuniformCrootSisask
