import LeanProofs.Common.BohrAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for Section 2 and the start of Section 3 of repeated-smoothing (the sift and the shells)

Paper: erdos-142 commit 1d79401, `repeated-smoothing/main.tex`, lines 243-360. Only definitions and closed
`Prop` statements live here. `Statements.lean` (frozen for review) holds the other five results; this file adds
Lemma 3 (lem:sift, lines 275-288), equation (6) (lines 255-273) and equation (9) with the shell selection
(lines 329-360). Conventions as in `LeanProofs/Common/BohrAnalysis.lean` (`conv`, `corr`, `mu`, `beta`,
`bohr`, `IsRegular`, `omega`, `HasPointCost`).

The setting of Section 2 (lines 243-266), in the paper's letters:

* `ω = (10^4 d L^2)^{-1}` (`omega Γ.card L`); `q` has point cost `m ≥ 1` and index `ι` at the regular host
  `V = V(Γ, ρ)` (eq. (5), `HasPointCost q Γ ρ L m ι`), and `ι ≤ L` ("All uses have `0 ≤ ι ≤ L`").
* `0 < β ≤ 1`; `f, h` subdensities with `βf ≤ e^a`, `βh ≤ e^{a_h}`; `J = β (f ∘ h)` (`siftJ β f h`);
  `β 𝔼 (f*q) h ≥ e^b` (equal to `𝔼_{z∼q} J(z)`, proved in `SiftWeight.lean`).
* `V_* ≺_ω V`: a regular dilate `V_* = V_s = V(Γ, sρ)` with relative radius `s ∈ [ω/2, ω]`; the dilate `s`
  is a bound variable of the statements (they hold for every such choice). `V_+ = V_{1+(ι+1)ω}`
  (`hostPlus`), `ρ = μ_{V_*} ∘ μ_{V_+}` (`siftWeight`; the paper's letter `ρ` is the radius here, so the
  weight is called `ρw` below).
* `M_p = 𝔼 ρ J^p` (`siftMoment`), `A_p = p b - log M_p` (`siftA`), `Δ_p = A_p - A_{p-1}` (`siftDelta`).
  The paper sets `M_0 = 1`; here `M_0 = 𝔼 ρ`, which is `1` because `ρ` is a density (proved).
-/

open Finset
open scoped BigOperators

namespace LeanProofs.E142.RepeatedSmoothing

open LeanProofs.FinAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `J = β (f ∘ h)`, i.e. `J(z) = β 𝔼_y f(y) h(y + z)` (line 257). -/
noncomputable def siftJ (β : ℝ) (f h : G → ℝ) : G → ℝ := fun z => β * corr f h z

/-- `V_+ = V_{1+(ι+1)ω}` for the host `V = V(Γ, ρ)`, `ω = (10^4 d L^2)^{-1}` (line 260). -/
noncomputable def hostPlus (Γ : Finset (AddChar G ℂ)) (ρ L : ℝ) (ι : ℕ) : Finset G :=
  bohr Γ ((1 + ((ι : ℝ) + 1) * omega Γ.card L) * ρ)

/-- The weight `ρ = μ_{V_*} ∘ μ_{V_+}` with `V_* = V(Γ, sρ)` (line 260). -/
noncomputable def siftWeight (Γ : Finset (AddChar G ℂ)) (ρ L : ℝ) (ι : ℕ) (s : ℝ) : G → ℝ :=
  corr (mu (bohr Γ (s * ρ))) (mu (hostPlus Γ ρ L ι))

/-- `M_p = 𝔼 ρ J^p` (line 264). -/
noncomputable def siftMoment (ρw J : G → ℝ) (p : ℕ) : ℝ := 𝔼 x, ρw x * J x ^ p

/-- `A_p = p b - log M_p` (line 264). -/
noncomputable def siftA (ρw J : G → ℝ) (b : ℝ) (p : ℕ) : ℝ := (p : ℝ) * b - Real.log (siftMoment ρw J p)

/-- `Δ_p = A_p - A_{p-1}` (line 265; used for `p ≥ 1`). -/
noncomputable def siftDelta (ρw J : G → ℝ) (b : ℝ) (p : ℕ) : ℝ := siftA ρw J b p - siftA ρw J b (p - 1)

open scoped Classical in
/-- The dyadic shell `S = {x : e^b ≤ β g(x) < 2 e^b}` (line 340). -/
noncomputable def shell (β b : ℝ) (g : G → ℝ) : Finset G :=
  Finset.univ.filter fun x => Real.exp b ≤ β * g x ∧ β * g x < 2 * Real.exp b

/-- Equation (6) of repeated-smoothing (lines 260-273), in the setting of Section 2, together with the two
facts the text derives on the way: `q ≤ 2 e^m ρ` (line 262) and `M_p > 0` (line 270). "We use a large
parameter `L`" (line 243): the bound `|V_{1+(ι+1)ω}| ≤ 2|V|` that the text draws from `ι ≤ L` needs `L`
bounded below, so the statement has an existential threshold `L₀`. Concavity of `p ↦ A_p` is
`Δ_{p+1} ≤ Δ_p` for `p ≥ 1`. -/
def Equation_6 : Prop :=
  ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), IsBohrPresentation Γ ρ → IsRegular Γ ρ →
  ∀ (q : G → ℝ) (m : ℝ) (ι : ℕ), IsDensity q → HasPointCost q Γ ρ L m ι → 1 ≤ m → (ι : ℝ) ≤ L →
  ∀ (β a aₕ b : ℝ) (f h : G → ℝ), 0 < β → β ≤ 1 → IsSubdensity f → IsSubdensity h →
    (∀ x, β * f x ≤ Real.exp a) → (∀ x, β * h x ≤ Real.exp aₕ) →
    Real.exp b ≤ β * 𝔼 x, conv f q x * h x →
  ∀ s : ℝ, omega Γ.card L / 2 ≤ s → s ≤ omega Γ.card L → IsRegular Γ (s * ρ) →
    (∀ z, q z ≤ 2 * Real.exp m * siftWeight Γ ρ L ι s z) ∧
    siftMoment (siftWeight Γ ρ L ι s) (siftJ β f h) 0 = 1 ∧
    (∀ p : ℕ, 0 < siftMoment (siftWeight Γ ρ L ι s) (siftJ β f h) p) ∧
    siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b 0 = 0 ∧
    (∀ p : ℕ, 1 ≤ p →
      siftDelta (siftWeight Γ ρ L ι s) (siftJ β f h) b (p + 1) ≤
        siftDelta (siftWeight Γ ρ L ι s) (siftJ β f h) b p) ∧
    (∀ p : ℕ, siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p ≤ m + Real.log 2) ∧
    (∀ p : ℕ, 1 ≤ p → siftDelta (siftWeight Γ ρ L ι s) (siftJ β f h) b p ≤ (m + Real.log 2) / p)

/-- Lemma 3 (lem:sift, consecutive moments, page 4, lines 275-288), in the setting of Section 2. For every
integer `p ≥ 1` there are densities `X, Y` supported on `V_*, V_+` with point costs
`m_X = log 4 + A_p + p(a - b)` relative to `V_*` and `m_Y = log 4 + A_p + p(a_h - b)` relative to `V` with
index `ι + 1` (eq. (7)), such that `β 𝔼 (f*Y)(h*X) ≥ (1/4) exp(b - Δ_p)` (eq. (8)). A point cost is `≥ 1` by
definition (eq. (5)); the proof (line 321) says the costs are at least `log 4`; both are part of the
conclusion. -/
def Lemma_3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ (L : ℝ) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), IsBohrPresentation Γ ρ → IsRegular Γ ρ →
  ∀ (q : G → ℝ) (m : ℝ) (ι : ℕ), IsDensity q → HasPointCost q Γ ρ L m ι → 1 ≤ m → (ι : ℝ) ≤ L →
  ∀ (β a aₕ b : ℝ) (f h : G → ℝ), 0 < β → β ≤ 1 → IsSubdensity f → IsSubdensity h →
    (∀ x, β * f x ≤ Real.exp a) → (∀ x, β * h x ≤ Real.exp aₕ) →
    Real.exp b ≤ β * 𝔼 x, conv f q x * h x →
  ∀ s : ℝ, omega Γ.card L / 2 ≤ s → s ≤ omega Γ.card L → IsRegular Γ (s * ρ) →
  ∀ p : ℕ, 1 ≤ p →
    ∃ X Y : G → ℝ, IsDensity X ∧ IsDensity Y ∧
      HasPointCost X Γ (s * ρ) L
        (Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (a - b)) 0 ∧
      HasPointCost Y Γ ρ L
        (Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (aₕ - b)) (ι + 1) ∧
      Real.log 4 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (a - b) ∧
      Real.log 4 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (aₕ - b) ∧
      1 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (a - b) ∧
      1 ≤ Real.log 4 + siftA (siftWeight Γ ρ L ι s) (siftJ β f h) b p + p * (aₕ - b) ∧
      Real.exp (b - siftDelta (siftWeight Γ ρ L ι s) (siftJ β f h) b p) / 4 ≤
        β * 𝔼 x, conv f Y x * conv h X x

open scoped Classical in
/-- The shell selection and equation (9) of repeated-smoothing (lines 329-360). Fix `η₀ > 0`; then there is
`c_{η₀} > 0` (line 342) and there are the constants of `O_{η₀}(1)` and `≪_{η₀}` (`K`, `K'`), such that for
every `B₀ ≥ 1`: if `f` is a subdensity with `βf ≤ e^a`, `q` a density, `g = f*q`, `e^v = β‖g‖₂²` with
`v > 0`, and `𝔼 g (βg) 1_{βg ≥ e^{B₀}} ≥ η₀ e^v`, then some shell `S = {e^b ≤ βg < 2e^b}`,
`b = B₀ + i log 2`, `i ≥ 0`, has `𝔼 g (βg) 1_S ≥ η_sh e^v` with `η_sh = c_{η₀}(1+|b-v|)^{-2}`, and with
`h = μ_S`, `H = β/β_S`, `D = H e^{-b}`, `w = log(256/η_sh)`, `t = a - v` all inequalities of (9) hold. -/
def Equation_9 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ c : ℝ, 0 < c ∧ ∃ K K' : ℝ, 0 < K' ∧
  ∀ B₀ : ℝ, 1 ≤ B₀ →
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
  ∀ (β a v : ℝ) (f q : G → ℝ), 0 < β → IsSubdensity f → (∀ x, β * f x ≤ Real.exp a) → IsDensity q →
    Real.exp v = β * l2sq (conv f q) → 0 < v →
    η₀ * Real.exp v ≤
      𝔼 x, conv f q x * (β * conv f q x) * (if Real.exp B₀ ≤ β * conv f q x then (1 : ℝ) else 0) →
  ∃ i : ℕ,
    c / (1 + |B₀ + i * Real.log 2 - v|) ^ 2 * Real.exp v ≤
      𝔼 x, conv f q x * (β * conv f q x) *
        (if x ∈ shell β (B₀ + i * Real.log 2) (conv f q) then (1 : ℝ) else 0) ∧
    -- `b ≤ a`
    B₀ + i * Real.log 2 ≤ a ∧
    -- `e^b ≤ H`
    Real.exp (B₀ + i * Real.log 2) ≤ β / beta (shell β (B₀ + i * Real.log 2) (conv f q)) ∧
    -- `H ≤ 4 e^{2b - v}/η_sh`
    β / beta (shell β (B₀ + i * Real.log 2) (conv f q)) ≤
      4 * Real.exp (2 * (B₀ + i * Real.log 2) - v) / (c / (1 + |B₀ + i * Real.log 2 - v|) ^ 2) ∧
    -- `h ≤ D g`
    (∀ x, mu (shell β (B₀ + i * Real.log 2) (conv f q)) x ≤
      β / beta (shell β (B₀ + i * Real.log 2) (conv f q)) * Real.exp (-(B₀ + i * Real.log 2)) *
        conv f q x) ∧
    -- `β 𝔼 g h ≥ e^b`
    Real.exp (B₀ + i * Real.log 2) ≤
      β * 𝔼 x, conv f q x * mu (shell β (B₀ + i * Real.log 2) (conv f q)) x ∧
    -- `v - w ≤ 2b - log H`
    v - Real.log (256 / (c / (1 + |B₀ + i * Real.log 2 - v|) ^ 2)) ≤
      2 * (B₀ + i * Real.log 2) - Real.log (β / beta (shell β (B₀ + i * Real.log 2) (conv f q))) ∧
    -- `2b - log H ≤ v`
    2 * (B₀ + i * Real.log 2) - Real.log (β / beta (shell β (B₀ + i * Real.log 2) (conv f q))) ≤ v ∧
    -- `v ≤ b + O_{η₀}(1)`
    v ≤ B₀ + i * Real.log 2 + K ∧
    -- `w ≪_{η₀} log(2 + min(b, t))`
    Real.log (256 / (c / (1 + |B₀ + i * Real.log 2 - v|) ^ 2)) ≤
      K' * Real.log (2 + min (B₀ + i * Real.log 2) (a - v))

end LeanProofs.E142.RepeatedSmoothing
