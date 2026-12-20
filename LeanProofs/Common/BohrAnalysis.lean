import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators

/-!
# Analysis on a finite abelian group with the uniform probability measure, and Bohr sets

Shared definitions for the three-term upper-bound papers of the erdos-142 collection
(`repeated-smoothing` Section 1, lines 141-199 of its `main.tex`; `coupled-skipping` and
`replica-permutation` Section 2.1 use the same conventions, with "`C_reg`-regular" added).

Conventions of the papers, kept here exactly.

* `G` is a finite abelian group, `M = |G|`, with the **uniform probability measure**: `𝔼 x, f x` is
  Mathlib's `Finset.expect` over `Finset.univ`.
* `β_S = |S|/M` (`beta`), `μ_S = 1_S/β_S` (`mu`).
* A density is nonnegative with mean one, a subdensity is nonnegative with mean at most one.
* `f * g (x) = 𝔼_y f(y) g(x - y)` (`conv`), `f ∘ g (x) = 𝔼_y f(y) g(y + x)` (`corr`),
  `f̂(χ) = 𝔼_x f(x) conj(χ(x))` (`ft`).
* A Bohr set is given by a presentation: a finite set `Γ` of characters and a radius `ρ`;
  `V(Γ, ρ) = {x : |1 - χ(x)| ≤ ρ for all χ ∈ Γ}` (`bohr`). The papers require `|Γ| ≥ 1` and `0 < ρ ≤ 1`
  for a Bohr set and allow dilates `V_t = V(Γ, tρ)` of any radius. Rank `|Γ|` and radius `ρ` belong to the
  presentation, not to the set.
* `V` is regular if `||V_{1+u}|/|V| - 1| ≤ 100 d |u|` whenever `|u| ≤ 1/(100 d)`, `d = |Γ|` (`IsRegular`).
  `IsRegularC C` is the same with `C` in place of `100` (`replica-permutation`, eq. (sec2-chordal-reg)).
* `ω = (10^4 d L^2)^{-1}` (`omega`); a density `q` at the host `V(Γ, ρ)` has point cost `m` and index `ι`
  if `supp q ⊆ V_{1+ιω}` and `q(x)/M ≤ e^m/|V|` (`HasPointCost`; `repeated-smoothing` eq. (5), where
  `m ≥ 1` is required in addition).

Functions are real valued, as in the papers ("For real functions ..."); only the Fourier transform is
complex valued. Sanity lemmas are in `BohrAnalysisSanity.lean`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A density: nonnegative with mean one. -/
def IsDensity (f : G → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ 𝔼 x, f x = 1

/-- A subdensity: nonnegative with mean at most one. -/
def IsSubdensity (f : G → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ 𝔼 x, f x ≤ 1

/-- Convolution `f * g (x) = 𝔼_y f(y) g(x - y)`. -/
noncomputable def conv (f g : G → ℝ) (x : G) : ℝ := 𝔼 y, f y * g (x - y)

/-- Correlation `f ∘ g (x) = 𝔼_y f(y) g(y + x)`. -/
noncomputable def corr (f g : G → ℝ) (x : G) : ℝ := 𝔼 y, f y * g (y + x)

/-- Fourier transform `f̂(χ) = 𝔼_x f(x) conj(χ(x))`. -/
noncomputable def ft (f : G → ℝ) (χ : AddChar G ℂ) : ℂ := 𝔼 x, (f x : ℂ) * conj (χ x)

/-- `β_S = |S|/|G|`. -/
noncomputable def beta (S : Finset G) : ℝ := (S.card : ℝ) / (Fintype.card G : ℝ)

/-- `μ_S = 1_S/β_S`. -/
noncomputable def mu (S : Finset G) : G → ℝ := Set.indicator (S : Set G) (fun _ => (beta S)⁻¹)

/-- `‖f‖_p = (𝔼 |f|^p)^{1/p}` for a real exponent `p` (used for `p ≥ 1`). -/
noncomputable def lpNorm (p : ℝ) (f : G → ℝ) : ℝ := (𝔼 x, |f x| ^ p) ^ p⁻¹

/-- `‖f‖_2^2 = 𝔼 f^2`. -/
noncomputable def l2sq (f : G → ℝ) : ℝ := 𝔼 x, (f x) ^ 2

/-- `‖f‖_∞ = max_x |f(x)|`. -/
noncomputable def supNorm (f : G → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x => |f x|)

open scoped Classical in
/-- The Bohr set `V(Γ, ρ) = {x : |1 - χ(x)| ≤ ρ for all χ ∈ Γ}`. The dilate `V_t` is `bohr Γ (t * ρ)`. -/
noncomputable def bohr (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G :=
  Finset.univ.filter fun x => ∀ χ ∈ Γ, ‖1 - χ x‖ ≤ ρ

/-- `(Γ, ρ)` presents a Bohr set in the sense of the papers: rank `|Γ| ≥ 1` and radius `0 < ρ ≤ 1`. -/
def IsBohrPresentation (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Prop := Γ.Nonempty ∧ 0 < ρ ∧ ρ ≤ 1

/-- `C`-regularity: `||V_{1+u}|/|V| - 1| ≤ C d |u|` whenever `|u| ≤ 1/(C d)`, where `d = |Γ|`. -/
def IsRegularC (C : ℝ) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 / (C * (Γ.card : ℝ)) →
    |((bohr Γ ((1 + u) * ρ)).card : ℝ) / ((bohr Γ ρ).card : ℝ) - 1| ≤ C * (Γ.card : ℝ) * |u|

/-- Regularity, with the constant `100` of the papers. -/
def IsRegular (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Prop := IsRegularC 100 Γ ρ

/-- `ω = (10^4 d L^2)^{-1}`. -/
noncomputable def omega (d : ℕ) (L : ℝ) : ℝ := (10 ^ 4 * (d : ℝ) * L ^ 2)⁻¹

/-- Equation (5) of `repeated-smoothing`: `supp q ⊆ V_{1+ιω}` and `q(x)/M ≤ e^m/|V|`, at the host
`V = V(Γ, ρ)` of rank `d = |Γ|`, with `ω = (10^4 d L^2)^{-1}`. -/
def HasPointCost (q : G → ℝ) (Γ : Finset (AddChar G ℂ)) (ρ L m : ℝ) (ι : ℕ) : Prop :=
  (∀ x, q x ≠ 0 → x ∈ bohr Γ ((1 + (ι : ℝ) * omega Γ.card L) * ρ)) ∧
  ∀ x, q x / (Fintype.card G : ℝ) ≤ Real.exp m / ((bohr Γ ρ).card : ℝ)

end LeanProofs.FinAnalysis
