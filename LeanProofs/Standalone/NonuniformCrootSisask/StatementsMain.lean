import LeanProofs.Standalone.NonuniformCrootSisask.Statements
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# Statements: Theorems 1-4, Lemmas 4.1-4.3, 5.1, 5.2 of nonuniform-croot-sisask

Paper: `sources/nonuniform-croot-sisask/nonuniform-croot-sisask.tex`. Theorem 5 and the basic definitions
(`IsProbDist`, `fourier`, `IsSymmPSD`, `conv`, `corr`, `deficiency`, ...) are in `Statements.lean`.
Only definitions and closed `Prop` statements live here.

Conventions of the paper (Section 1.1, source lines 155-212). `‖f‖_r = (∑ₓ |f x|^r)^{1/r}` (counting measure),
`(τ_t f)(x) = f(x - t)`, `U_S = |S|⁻¹ 1_S`, `h_S = |S|^{-1/2} 1_S`, `⟨f, g⟩ = ∑ₓ f(x) g(x)` for real functions,
`r_Q = ⟨h, Q * h⟩` (`corr Q h`), `n = log₂ N` (a real number) where `N = |G|`. A set is 3-AP-free if
`x + z = 2y` with `x, y, z ∈ A` forces `x = y = z`; this is Mathlib's `ThreeAPFree` (sanity lemma
`threeAPFree_iff_paper` in `SanityMain.lean`). Characters form the multiplicative group `AddChar G ℂ`;
the paper's additive notation `∑ σ_j ξ_j` for characters is the product `∏ ξ_j ^ σ_j` here, and the paper's
character `0` is `1 = 0 : AddChar G ℂ`.

Groups are quantified in `Type` (universe 0).
-/

namespace LeanProofs.Standalone.NonuniformCrootSisask

open Finset
open scoped Pointwise

section Defs

variable {G : Type} [AddCommGroup G] [Fintype G]

open Classical in
/-- The indicator `1_S` as a real function. -/
noncomputable def ind (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0

open Classical in
/-- The uniform probability distribution `U_S = |S|⁻¹ 1_S`. -/
noncomputable def unif (S : Finset G) (x : G) : ℝ := if x ∈ S then ((S.card : ℝ))⁻¹ else 0

open Classical in
/-- The `ℓ²`-unit indicator `h_S = |S|^{-1/2} 1_S`. -/
noncomputable def hunit (S : Finset G) (x : G) : ℝ := if x ∈ S then (Real.sqrt S.card)⁻¹ else 0

/-- The uniform correlation `⟨h_S, Q * h_S⟩` (the paper's `r^unif`, `r_1^unif` when `S = A`). -/
noncomputable def runif (Q : G → ℝ) (S : Finset G) : ℝ := corr Q (hunit S)

/-- `r_max^unif(A, Q) = max_{∅ ≠ A' ⊆ A} ⟨h_{A'}, Q * h_{A'}⟩`, written as the supremum of a finite set (it is
attained when `A` is nonempty: `isGreatest_rmax` in `SanityMain.lean`). -/
noncomputable def rmax (A : Finset G) (Q : G → ℝ) : ℝ :=
  sSup ((fun S => runif Q S) '' {S : Finset G | S ⊆ A ∧ S.Nonempty})

/-- The unnormalized `ℓ^r` norm `‖f‖_r = (∑ₓ |f x|^r)^{1/r}`. -/
noncomputable def lpn (r : ℝ) (f : G → ℝ) : ℝ := (∑ x, |f x| ^ r) ^ (1 / r)

/-- `q = Q * 1_A`. -/
noncomputable def qfun (Q : G → ℝ) (A : Finset G) : G → ℝ := conv Q (ind A)

/-- `s_j = |A|⁻¹ ∑ₓ q(x)^j`. -/
noncomputable def smom (Q : G → ℝ) (A : Finset G) (j : ℕ) : ℝ := (∑ x, qfun Q A x ^ j) / (A.card : ℝ)

/-- The weight of a tuple under the product law `Q^{⊗k}`. -/
noncomputable def prodW (Q : G → ℝ) {k : ℕ} (X : Fin k → G) : ℝ := ∏ j, Q (X j)

/-- The mass `Q^{⊗k}(𝒢)` of an event `𝒢 ⊆ G^k`. -/
noncomputable def prodMass (Q : G → ℝ) {k : ℕ} (E : Finset (Fin k → G)) : ℝ := ∑ X ∈ E, prodW Q X

/-- The empirical average `g_X = k⁻¹ ∑_j τ_{X_j} 1_A`, `(τ_t f)(x) = f(x - t)`. -/
noncomputable def gX (A : Finset G) {k : ℕ} (X : Fin k → G) (x : G) : ℝ :=
  (∑ j, ind A (x - X j)) / (k : ℝ)

/-- The fiber `{z : (z + u_1, ..., z + u_k) ∈ 𝒢}` of an event `𝒢 ⊆ G^k` along a shift vector `u`. -/
noncomputable def fiber {k : ℕ} (E : Finset (Fin k → G)) (u : Fin k → G) : Finset G := by
  classical exact univ.filter (fun z => (fun i => z + u i) ∈ E)

/-- The large spectrum `Γ = {ξ : |Û_T(ξ)| ≥ ε₂}`. -/
noncomputable def specSet (T : Finset G) (ε₂ : ℝ) : Finset (AddChar G ℂ) := by
  classical exact univ.filter (fun ξ => ε₂ ≤ ‖fourier (unif T) ξ‖)

/-- Dissociated (paper, before Lemma 4.2): `∑ σ_j ξ_j = 0` with `σ_j ∈ {-1, 0, 1}` forces every `σ_j = 0`
(multiplicatively, `∏ ξ ^ σ ξ = 1`). Equivalent to Mathlib's `MulDissociated` (`isDissociated_iff`). -/
def IsDissociated (Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ σ : AddChar G ℂ → ℤ, (∀ ξ, σ ξ = -1 ∨ σ ξ = 0 ∨ σ ξ = 1) → ∏ ξ ∈ Λ, ξ ^ σ ξ = 1 → ∀ ξ ∈ Λ, σ ξ = 0

/-- `Λ` is a maximal dissociated subset of `Γ`. -/
def IsMaxDissociatedIn (Λ Γ : Finset (AddChar G ℂ)) : Prop :=
  Λ ⊆ Γ ∧ IsDissociated Λ ∧ ∀ Λ' : Finset (AddChar G ℂ), Λ ⊆ Λ' → Λ' ⊆ Γ → IsDissociated Λ' → Λ' = Λ

/-- `F_p`-linear independence of characters of a group of exponent `p` (scalars `a ∈ {0, ..., p-1}`, acting by
powers): `∏ ξ ^ a_ξ = 1` forces every `a_ξ = 0`. -/
def IsFpIndependent (p : ℕ) (Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ a : AddChar G ℂ → ℕ, (∀ ξ, a ξ < p) → ∏ ξ ∈ Λ, ξ ^ a ξ = 1 → ∀ ξ ∈ Λ, a ξ = 0

/-- The `F_p`-span `{∏ ξ ^ a_ξ : 0 ≤ a_ξ < p}`. -/
def fpSpan (p : ℕ) (Λ : Finset (AddChar G ℂ)) : Set (AddChar G ℂ) :=
  {γ | ∃ a : AddChar G ℂ → ℕ, (∀ ξ, a ξ < p) ∧ ∏ ξ ∈ Λ, ξ ^ a ξ = γ}

/-- `Λ` is a maximal `F_p`-linearly independent subset of `Γ`. -/
def IsMaxFpIndependentIn (p : ℕ) (Λ Γ : Finset (AddChar G ℂ)) : Prop :=
  Λ ⊆ Γ ∧ IsFpIndependent p Λ ∧
    ∀ Λ' : Finset (AddChar G ℂ), Λ ⊆ Λ' → Λ' ⊆ Γ → IsFpIndependent p Λ' → Λ' = Λ

/-- Distance to the nearest integer, `‖t‖_{ℝ/ℤ} = min_m |t - m|`. -/
noncomputable def distZ (t : ℝ) : ℝ := |t - round t|

/-- The Bohr set `B(Λ, ρ) = {x : max_{ξ ∈ Λ} ‖arg(ξ(x))/(2π)‖_{ℝ/ℤ} ≤ ρ}` (before Lemma 4.3). -/
noncomputable def bohrArg (Λ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G := by
  classical exact univ.filter (fun x => ∀ ξ ∈ Λ, distZ (Complex.arg (ξ x) / (2 * Real.pi)) ≤ ρ)

/-- `B(Λ, ρ)` is `100`-regular (display (eq:regbohr)). -/
def IsReg100 (Λ : Finset (AddChar G ℂ)) (ρ : ℝ) : Prop :=
  ∀ κ : ℝ, |κ| ≤ 1 / (100 * (Λ.card : ℝ)) →
    (1 - 100 * (Λ.card : ℝ) * |κ|) * ((bohrArg Λ ρ).card : ℝ) ≤ ((bohrArg Λ ((1 + κ) * ρ)).card : ℝ) ∧
    ((bohrArg Λ ((1 + κ) * ρ)).card : ℝ) ≤ (1 + 100 * (Λ.card : ℝ) * |κ|) * ((bohrArg Λ ρ).card : ℝ)

/-- `σ^{*m} * f`: `m`-fold convolution by `σ` (with `σ^{*0} * f = f`). -/
noncomputable def convPow (σ : G → ℝ) : ℕ → (G → ℝ) → (G → ℝ)
  | 0, f => f
  | m + 1, f => conv σ (convPow σ m f)

/-- `τ_t f`, `(τ_t f)(x) = f(x - t)`. -/
def transl (t : G) (f : G → ℝ) : G → ℝ := fun x => f (x - t)

/-- The Kelley-Meka bound (eq:km-group) with constants `C₁, c₁'`: every 3-AP-free subset of a finite abelian
group `H` of odd order has density at most `C₁ 2^{-c₁' (log₂ |H|)^{1/12}}`. -/
def KMGroup (C₁ c₁ : ℝ) : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Odd (Fintype.card H) →
    ∀ S : Finset H, ThreeAPFree (S : Set H) →
      (S.card : ℝ) / (Fintype.card H : ℝ) ≤
        C₁ * (2 : ℝ) ^ (-c₁ * (Real.logb 2 (Fintype.card H : ℝ)) ^ ((1 : ℝ) / 12))

/-- The interval form (eq:km-int): every 3-AP-free `S ⊆ {0, ..., M}`, `M ≥ 1`, has
`|S|/(M+1) ≤ C₁ 2^{-c₁' (log₂(M+1))^{1/12}}`. -/
def KMInt (C₁ c₁ : ℝ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ S : Finset ℕ, S ⊆ range (M + 1) → ThreeAPFree (S : Set ℕ) →
    (S.card : ℝ) / ((M : ℝ) + 1) ≤ C₁ * (2 : ℝ) ^ (-c₁ * (Real.logb 2 ((M : ℝ) + 1)) ^ ((1 : ℝ) / 12))

end Defs

/-- Theorem 1 (thm:bernoulli, source line 250). For a nonempty `A`, a probability distribution `Q`, `k ≥ 1`
i.i.d. draws `X ~ Q^{⊗k}`: (1) for every integer `p ≥ 1`,
`E‖g_X - q‖_{2p}^{2p} ≤ e √(2p) ((2p)^p s_p / k^p + (2p)^{2p} / k^{2p-1}) |A|`; (2) `θ = s_{2p}^{1/(2p-1)} ∈ (0,1]`,
`θ ≥ (r_1^unif)^{2p/(2p-1)}` and `(s_p/s_{2p})^{1/p} ≤ 1/θ`. -/
def Theorem_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G), A.Nonempty →
  ∀ Q : G → ℝ, IsProbDist Q → ∀ k : ℕ, 1 ≤ k →
    (∀ p : ℕ, 1 ≤ p →
      ∑ X : Fin k → G, prodW Q X * ∑ x, (gX A X x - qfun Q A x) ^ (2 * p) ≤
        Real.exp 1 * Real.sqrt (2 * p) *
          (((2 * p : ℝ) ^ p * smom Q A p) / (k : ℝ) ^ p + (2 * p : ℝ) ^ (2 * p) / (k : ℝ) ^ (2 * p - 1)) *
          (A.card : ℝ)) ∧
    (∀ p : ℕ, 1 ≤ p →
      0 < smom Q A (2 * p) ^ ((1 : ℝ) / (2 * p - 1)) ∧ smom Q A (2 * p) ^ ((1 : ℝ) / (2 * p - 1)) ≤ 1 ∧
      runif Q A ^ ((2 * p : ℝ) / (2 * p - 1)) ≤ smom Q A (2 * p) ^ ((1 : ℝ) / (2 * p - 1)) ∧
      (smom Q A p / smom Q A (2 * p)) ^ ((1 : ℝ) / p) ≤ 1 / smom Q A (2 * p) ^ ((1 : ℝ) / (2 * p - 1)))

/-- Theorem 2 (thm:dyadic, source line 402). For a symmetric PSD probability distribution `Q` and nonempty `A`,
`r_max^unif(A, Q) ∈ (0, 1]` and every unit `h ≥ 0` supported on `A` has
`r_Q ≤ (8 ⌈log₂(1/r_max)⌉ + 8) r_max ≤ 16 r_max log₂(2/r_max)`. -/
def Theorem_2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (Q : G → ℝ), IsProbDist Q → IsSymmPSD Q →
  ∀ A : Finset G, A.Nonempty →
    (0 < rmax A Q ∧ rmax A Q ≤ 1) ∧
    ∀ h : G → ℝ, (∀ x, 0 ≤ h x) → (∀ x, x ∉ A → h x = 0) → ∑ x, h x ^ 2 = 1 →
      corr Q h ≤ (8 * (⌈Real.logb 2 (1 / rmax A Q)⌉ : ℝ) + 8) * rmax A Q ∧
      (8 * (⌈Real.logb 2 (1 / rmax A Q)⌉ : ℝ) + 8) * rmax A Q ≤
        16 * rmax A Q * Real.logb 2 (2 / rmax A Q)

/-- Lemma 4.1 (lem:fiber, source line 492). For a probability distribution `Q`, `k ≥ 1` and an event
`𝒢 ⊆ G^k` with `Q^{⊗k}(𝒢) ≥ 1/2`, some `u = (0, u₂, ..., u_k)` has a nonempty fiber `T` with
`log₂(N/|T|) ≤ 2 k D(Q) + 2`. -/
def Lemma_4_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (Q : G → ℝ), IsProbDist Q →
  ∀ (k : ℕ) (hk : 0 < k) (E : Finset (Fin k → G)), 1 / 2 ≤ prodMass Q E →
    ∃ u : Fin k → G, u ⟨0, hk⟩ = 0 ∧ (fiber E u).Nonempty ∧
      Real.logb 2 ((Fintype.card G : ℝ) / ((fiber E u).card : ℝ)) ≤ 2 * k * deficiency Q + 2

/-- Lemma 4.2 (lem:chang, source line 542). For nonempty `T`, `ε₂ ∈ (0,1]`, `Γ = {|Û_T| ≥ ε₂}`:
(1) every dissociated `Λ ⊆ Γ` has `|Λ| ≤ (2 ln 2/ε₂²) K_T`, `K_T = log₂(N/|T|)`; (2) every maximal dissociated
`Λ ⊆ Γ` has `Γ ⊆ span_{-1,0,1}(Λ)` (Mathlib's `Finset.mulSpan`); for `G = F_p^{n_p}`, `p ≥ 3` prime, every
`F_p`-linearly independent `Λ ⊆ Γ` is dissociated, and a maximal one has `Γ ⊆ span_{F_p}(Λ)`. -/
def Lemma_4_2 : Prop :=
  (∀ (G : Type) [AddCommGroup G] [Fintype G] (T : Finset G), T.Nonempty → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ 1 →
    (∀ Λ : Finset (AddChar G ℂ), Λ ⊆ specSet T ε₂ → IsDissociated Λ →
      (Λ.card : ℝ) ≤ 2 * Real.log 2 / ε₂ ^ 2 * Real.logb 2 ((Fintype.card G : ℝ) / (T.card : ℝ))) ∧
    (∀ Λ : Finset (AddChar G ℂ), IsMaxDissociatedIn Λ (specSet T ε₂) →
      (specSet T ε₂ : Set (AddChar G ℂ)) ⊆ (Λ.mulSpan : Set (AddChar G ℂ)))) ∧
  (∀ (p : ℕ) [NeZero p], p.Prime → 3 ≤ p → ∀ (np : ℕ) (T : Finset (Fin np → ZMod p)), T.Nonempty →
    ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ 1 →
    (∀ Λ : Finset (AddChar (Fin np → ZMod p) ℂ), Λ ⊆ specSet T ε₂ → IsFpIndependent p Λ →
      IsDissociated Λ) ∧
    (∀ Λ : Finset (AddChar (Fin np → ZMod p) ℂ), IsMaxFpIndependentIn p Λ (specSet T ε₂) →
      (specSet T ε₂ : Set (AddChar (Fin np → ZMod p) ℂ)) ⊆ fpSpan p Λ))

/-- Lemma 4.3 (lem:bohr, source line 615). For `Λ` of size `d ≥ 1`: (1) `|B(Λ, 1/R)| ≥ N/R^d` for every
integer `R ≥ 1`; (2) for every `ρ₀ ∈ (0, 1/2)` some `ρ ∈ [ρ₀/2, ρ₀]` makes `B(Λ, ρ)` `100`-regular. -/
def Lemma_4_3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (Λ : Finset (AddChar G ℂ)), 1 ≤ Λ.card →
    (∀ R : ℕ, 1 ≤ R →
      (Fintype.card G : ℝ) / (R : ℝ) ^ Λ.card ≤ ((bohrArg Λ (1 / (R : ℝ))).card : ℝ)) ∧
    (∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ < 1 / 2 → ∃ ρ : ℝ, ρ₀ / 2 ≤ ρ ∧ ρ ≤ ρ₀ ∧ IsReg100 Λ ρ)

/-- Lemma 5.1 (lem:meshulam, source line 939). For every odd prime `p ≥ 3`, every `d ≥ 0` and every 3-AP-free
`A ⊆ F_p^d`, `|A|/p^d ≤ 2/(d+1)`. -/
def Lemma_5_1 : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 3 ≤ p → ∀ d : ℕ, ∀ A : Finset (Fin d → ZMod p), ThreeAPFree (A : Set (Fin d → ZMod p)) →
    (A.card : ℝ) / (p : ℝ) ^ d ≤ 2 / ((d : ℝ) + 1)

end LeanProofs.Standalone.NonuniformCrootSisask
