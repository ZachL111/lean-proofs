import LeanProofs.Common.TowerTorus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# signed-tower: the torus sets of Section 2 and the operator of Section 5 (definitions only)

Source: erdos-142 commit 1d79401, `signed-tower/manuscript.md` (13 December 2026), Sections 2 and 5.
Only definitions. Everything is transcribed from the text:

* constants (Section 2): `I = [-3/8, 5/8]`, `w = 271/400`, `g = -1/6`, `r = 27/1000`, `t = 7/1000`,
  `ℓ = -g t/(2w)`, `a₀ = 1`, `a₁ = 1 - r`, `n = 32000`;
* the cut `q_i`: the first grid point `-3/8 + j/n` with `a_i q_i ≥ 1/4 + (t - g q_i)/(2w)` (`Nat.find`);
* a state is `(z, σ)` with `z ∈ I`, `σ ∈ {0, 1, -2}` (`Flag`); `i = 1_{σ ≠ 0}`, `s = a_i z`, `U = z + σ t`;
  active iff `z > q_i`; `p` as in the display before (2); the window (2); the children (3);
* the represented angle: `Y ∈ [-1/10, 9/10)` (`rep`), `y = Y - σ ℓ`; `τ` the vector of halves;
* `S d z σ ⊆ 𝕋^d`: depth 1 the interval `(1/6, 1/2)`; depth `d ≥ 2` the recursion of (2), (3);
  (depth 0 is not used by the paper and is set to the whole torus);
* the operator `T` of (11) on pairs of functions on `I`, with `A, B, D, E` of (5);
* the witness pair `fW` (linear interpolation of the rows of `witness.txt`, data in `Data.lean`).
-/

namespace LeanProofs.E142.SignedTower

open MeasureTheory

/-- `w = 271/400`. -/
noncomputable def w : ℝ := 271 / 400
/-- `g = -1/6`. -/
noncomputable def g : ℝ := -1 / 6
/-- `r = 27/1000` (named `rr`: `r` is `r₃`). -/
noncomputable def rr : ℝ := 27 / 1000
/-- `t = 7/1000`. -/
noncomputable def t : ℝ := 7 / 1000
/-- `ℓ = -g t/(2w)`. -/
noncomputable def ell : ℝ := -g * t / (2 * w)
/-- `a₀ = 1`, `a₁ = 1 - r`. -/
noncomputable def a (i : Fin 2) : ℝ := if i = 0 then 1 else 1 - rr
/-- `n = 32000`. -/
def n : ℕ := 32000
/-- `I = [-3/8, 5/8]`. -/
def I : Set ℝ := Set.Icc (-3 / 8) (5 / 8)
/-- The grid point `-3/8 + j/n`. -/
noncomputable def gridPt (j : ℕ) : ℝ := -3 / 8 + j / n

theorem exists_cut (i : Fin 2) : ∃ j : ℕ, 1 / 4 + (t - g * gridPt j) / (2 * w) ≤ a i * gridPt j := by
  refine ⟨n, ?_⟩
  fin_cases i <;> norm_num [gridPt, n, a, t, g, w, rr]

open Classical in
/-- The index of the cut `q_i`: the first grid index `j` with `a_i x_j ≥ 1/4 + (t - g x_j)/(2w)`. -/
noncomputable def cutIdx (i : Fin 2) : ℕ := Nat.find (exists_cut i)

/-- The cut `q_i` (the paper's grid indices are 21311 and 21607: `cutIdx_eq` in `Sanity.lean`). -/
noncomputable def q (i : Fin 2) : ℝ := gridPt (cutIdx i)

/-- The flag `σ ∈ {0, 1, -2}`. -/
inductive Flag
  | zero
  | one
  | negTwo
  deriving DecidableEq

/-- The value of a flag as a real number. -/
def Flag.val : Flag → ℝ
  | .zero => 0
  | .one => 1
  | .negTwo => -2

/-- `i = 1_{σ ≠ 0}`. -/
def Flag.idx : Flag → Fin 2
  | .zero => 0
  | _ => 1

/-- `s = a_i z`. -/
noncomputable def sv (z : ℝ) (σ : Flag) : ℝ := a σ.idx * z
/-- `U = z + σ t`. -/
noncomputable def Uv (z : ℝ) (σ : Flag) : ℝ := z + σ.val * t
/-- The state is active iff `z > q_i`. -/
def active (z : ℝ) (σ : Flag) : Prop := q σ.idx < z

/-- `p = (t - g z)/(2w)` at an active state, `max(0, min(s - 1/4, -g z/(2w)))` otherwise. -/
noncomputable def p (z : ℝ) (σ : Flag) : ℝ :=
  open Classical in
  if active z σ then (t - g * z) / (2 * w) else max 0 (min (sv z σ - 1 / 4) (-g * z / (2 * w)))

/-- The first test (2) on the shifted angle `y = Y - σ ℓ`. -/
def window (z : ℝ) (σ : Flag) (y : ℝ) : Prop :=
  p z σ < y ∧ y < min (3 / 4 + p z σ) (1 / 2 + sv z σ) ∧ y ≠ 1 / 2 + p z σ

/-- The direct branch: `y < 1/2 + p`. -/
def direct (z : ℝ) (σ : Flag) (y : ℝ) : Prop := y < 1 / 2 + p z σ

open Classical in
/-- Outgoing flag on the direct branch: `σ' = ε`. -/
noncomputable def fD (z : ℝ) (σ : Flag) : Flag := if active z σ then .one else .zero

open Classical in
/-- Outgoing flag on the reflected branch: `σ' = -2ε`. -/
noncomputable def fR (z : ℝ) (σ : Flag) : Flag := if active z σ then .negTwo else .zero

/-- Outgoing real state on the direct branch: `U' = 2w(Y - 1/6) + gU`, `z' = U' - σ' t` (table (3)). -/
noncomputable def zD (z : ℝ) (σ : Flag) (Y : ℝ) : ℝ :=
  2 * w * (Y - 1 / 6) + g * Uv z σ - (fD z σ).val * t

/-- Outgoing real state on the reflected branch: `U' = -2(2w(Y - 2/3) + gU)`, `z' = U' - σ' t`. -/
noncomputable def zR (z : ℝ) (σ : Flag) (Y : ℝ) : ℝ :=
  -2 * (2 * w * (Y - 2 / 3) + g * Uv z σ) - (fR z σ).val * t

/-- The represented angle `Y ∈ [-1/10, 9/10)` of a point of `𝕋 = ℝ/ℤ`. -/
noncomputable def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 (-1 / 10) x : ℝ)

/-- `τ`, the vector of halves. -/
noncomputable def tau (d : ℕ) : Torus d := fun _ => ((1 / 2 : ℝ) : UnitAddCircle)

open Classical in
/-- The sets `S_d(z, σ) ⊆ 𝕋^d` of Section 2. Depth 1: the interval `(1/6, 1/2)` at every state.
Depth `d ≥ 2`: the first angle `Y = rep (X 0)`, `y = Y - σ ℓ`, passes (2), and the child `x'` (the tail
`x` on the direct branch, `τ - 2x` on the reflected branch) lies in `S_{d-1}(z', σ')` (table (3)). -/
noncomputable def S : (d : ℕ) → ℝ → Flag → Set (Torus d)
  | 0, _, _ => Set.univ
  | 1, _, _ => {X | rep (X 0) ∈ Set.Ioo (1 / 6) (1 / 2)}
  | d + 2, z, σ => {X |
      window z σ (rep (X 0) - σ.val * ell) ∧
      if direct z σ (rep (X 0) - σ.val * ell) then
        Fin.tail X ∈ S (d + 1) (zD z σ (rep (X 0))) (fD z σ)
      else
        tau (d + 1) - 2 • Fin.tail X ∈ S (d + 1) (zR z σ (rep (X 0))) (fR z σ)}

/-! ## The operator (11) -/

/-- `p` at an inactive state of row `i`: `max(0, min(a_i z - 1/4, -g z/(2w)))`. -/
noncomputable def pIn (i : Fin 2) (z : ℝ) : ℝ := max 0 (min (a i * z - 1 / 4) (-g * z / (2 * w)))
/-- `A = g z + 2 w p - w/3` (5). -/
noncomputable def eA (i : Fin 2) (z : ℝ) : ℝ := g * z + 2 * w * pIn i z - w / 3
/-- `B = A + w + 2 w min(0, s)` (5). -/
noncomputable def eB (i : Fin 2) (z : ℝ) : ℝ := eA i z + w + 2 * w * min 0 (a i * z)
/-- `E = -2A` (5). -/
noncomputable def eE (i : Fin 2) (z : ℝ) : ℝ := -2 * eA i z
/-- `D = E - 4 w max(0, min(1/4, s))` (5). -/
noncomputable def eD (i : Fin 2) (z : ℝ) : ℝ := eE i z - 4 * w * max 0 (min (1 / 4) (a i * z))

open Classical in
/-- The operator `T` of (11) on a pair `f = (f₀, f₁)` of functions on `I`. -/
noncomputable def T (f : Fin 2 → ℝ → ℝ) (i : Fin 2) (z : ℝ) : ℝ :=
  if z ≤ q i then
    1 / (2 * w) * (∫ u in eA i z..eB i z, f 0 u) + 1 / (4 * w) * (∫ u in eD i z..eE i z, f 0 u)
  else
    3 / (4 * w) * ∫ u in (-w / 3)..(2 * w / 3), f 1 u

/-- The constant pair `𝟏`. -/
def one2 : Fin 2 → ℝ → ℝ := fun _ _ => 1

end LeanProofs.E142.SignedTower
